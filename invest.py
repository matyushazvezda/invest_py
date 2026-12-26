#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Инвест-планировщик
==================
Локальный дашборд для любого портфеля:
  * котировки MOEX, структура активов/секторов/эмитентов, P&L и купоны;
  * матрица погашений, месячный календарь выплат, дюрация и сценарии ставок;
  * сравнение доходности с IMOEX с учётом внешних пополнений и выводов;
  * ключевая ставка ЦБ РФ — безрисковый ориентир доходности;
  * свечи MOEX: доходность позиций 3/6/12 мес, просадка, волатильность;
  * Т-Инвестиции (read-only токен): синхронизация позиций/кэша, журнал
    сделок, вводы/выводы автоматически в потоки для IMOEX;
  * скоринг эмитентов по годовой отчётности ГИР БО ФНС (не для банков);
  * generic — общий план по риск-профилю без навязанных бумаг;
  * personal — пример стратегии с лестницей и SBER/MOEX/X5;
  * сектора акций — по составу отраслевых индексов MOEX (+ ручное
    переопределение прямо в таблице позиций);
  * при запущенном сервере — автоснимки в БД (день/неделя/месяц) и
    автообновление котировок (12/24 ч); после сна ПК задачи догоняются;
  * необязательный ИИС: тип 0/1/2/3, сроки и налоговые пояснения.

Портфель, настройки и денежные потоки хранятся в портфель.json.
Снимки — в портфель.db; схема базы не меняется.

Если MOEX ISS ругается на SSL-сертификат (CERTIFICATE_VERIFY_FAILED):
проверьте часы на ПК, выполните pip install -U certifi и перезапустите;
антивирус/VPN с проверкой HTTPS — добавьте iss.moex.com в исключения.
Временный обход (небезопасно): переменная окружения INVEST_SSL_NO_VERIFY=1.

Запуск:
  python invest.py                    # сумма интерактивно + веб-дашборд
  python invest.py 10000              # сумма аргументом + веб-дашборд
  python invest.py 10000 --no-server  # только консоль и статичный HTML
"""

import base64
import datetime
import html as html_mod
import json
import os
import re
import sqlite3
import sys
import threading
import urllib.parse
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor, as_completed
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

ISS = "https://iss.moex.com/iss"
PORTFOLIO_FILE = Path(__file__).with_name("портфель.json")
DB_FILE = Path(__file__).with_name("портфель.db")
HTML_FILE = Path(__file__).with_name("дашборд.html")
SERVER_HOST = "127.0.0.1"
SERVER_PORT = 8080

# ---------------------------------------------------------------------------
# НАСТРОЙКИ СТРАТЕГИИ
# ---------------------------------------------------------------------------
CUSHION_TARGET         = 15_000
MAX_ISSUER_WEIGHT      = 0.20
MAX_OILGAS_WEIGHT      = 0.35
BOND_MAX_PRICE_PCT     = 101.0
BOND_MIN_YTM           = 14.0
STOCK_BUDGET           = 3_000
BOND_BUDGET            = 2_200
BOND_MAX_QTY           = 2
IIS_MONTHS             = {6, 12}
IIS_AMOUNT             = 5_000
CASH_FUND              = "LQDT"
DEFAULT_BROKER_FEE_PCT = 0.30   # комиссия брокера по умолчанию, %
NDFL_RATE              = 0.13   # ставка НДФЛ на купоны (13%)

BONDS = [
    {"secid": "RU000A10CDZ5", "name": "РЖД 001Р-45R",     "issuer": "РЖД"},
    {"secid": "RU000A10C8T4", "name": "СИБУР 001Р-07",    "issuer": "СИБУР"},
    {"secid": "RU000A10EF52", "name": "Сбер Sb52R",       "issuer": "Сбербанк"},
    {"secid": "RU000A10ER66", "name": "ФосАгро БО-02-06", "issuer": "ФосАгро"},
]

STOCKS = [
    {"secid": "SBER", "name": "Сбербанк",    "issuer": "Сбербанк"},
    {"secid": "MOEX", "name": "МосБиржа",    "issuer": "МосБиржа"},
    {"secid": "X5",   "name": "X5 (ритейл)", "issuer": "X5"},
]

IIS_BOND = {"secid": "SU26238RMFS4", "name": "ОФЗ 26238", "issuer": "Минфин"}

SECTORS = {
    "GAZP": "нефтегаз", "LKOH": "нефтегаз", "ROSN": "нефтегаз",
    "TATN": "нефтегаз", "TATNP": "нефтегаз", "TRNFP": "нефтегаз",
    "NVTK": "нефтегаз", "SNGSP": "нефтегаз",
    "NLMK": "металлургия", "MAGN": "металлургия", "CHMF": "металлургия",
    "SBER": "финансы", "SBERP": "финансы", "BSPB": "финансы",
    "MOEX": "финансы", "T": "финансы",
    "YDEX": "IT", "X5": "ритейл",
}
BOND_ISSUER_SECTOR = {
    "РЖД": "инфраструктура", "СИБУР": "химия", "Сбербанк": "финансы",
    "ФосАгро": "химия", "ВЭБ": "финансы", "Минфин": "гособлигации",
    "ЗАСЛОН": "промышленность", "ЕвроТранс": "логистика",
}

# Отраслевые индексы MOEX: сектор акции определяется по составу индекса,
# в который она входит (бесплатный ISS API, endpoint analytics).
SECTORAL_INDICES = {
    "MOEXOG": "нефтегаз", "MOEXMM": "металлургия", "MOEXFN": "финансы",
    "MOEXEU": "электроэнергетика", "MOEXIT": "IT", "MOEXTL": "телеком",
    "MOEXCN": "ритейл", "MOEXTN": "логистика", "MOEXCH": "химия",
    "MOEXRE": "недвижимость",
}

# Варианты для ручного переопределения сектора в дашборде.
# Фонды (LQDT, ETF) в отраслевые индексы не входят — только акции, поэтому
# автоматически они определяются как «прочее»; тип фонда задайте вручную:
# денежный рынок (LQDT и аналоги), фонд (индексные/отраслевые ETF).
SECTOR_OPTIONS = [
    "нефтегаз", "металлургия", "финансы", "IT", "ритейл", "телеком",
    "электроэнергетика", "химия", "логистика", "промышленность",
    "инфраструктура", "недвижимость", "денежный рынок", "фонд",
    "гособлигации", "корпоблигации", "прочее",
]

# Автозадачи при запущенном сервере: снимки в БД и обновление котировок
SNAPSHOT_INTERVALS = {"daily": 1, "weekly": 7, "monthly": 30}  # дни
SNAPSHOT_LABELS = {"off": "выкл", "daily": "раз в день",
                   "weekly": "раз в неделю", "monthly": "раз в месяц"}
REFRESH_CHOICES = (0, 12, 24)  # часы
REFRESH_LABELS = {0: "выкл", 12: "каждые 12 ч", 24: "раз в сутки"}

PORTFOLIO_TEMPLATE = {
    "comment": "Общий шаблон для нового пользователя. positions — ваши бумаги; "
               "qty — количество; avg_price — средняя цена покупки (опционально); "
               "account: broker или iis; cash_rub — свободные рубли; "
               "iis.type: 0 — нет/не указан, 1/2/3 — тип ИИС; "
               "plan_mode: generic — общий план, personal — пример лестницы; "
               "flows — пополнения (+) и выводы (−) для сравнения с IMOEX; "
               "sectors — ручное переопределение сектора бумаги; "
               "schedule — автоснимки (off/daily/weekly/monthly) и "
               "автообновление цен (0/12/24 ч) при запущенном сервере.",
    "cash_rub": 0,
    "broker_fee_pct": DEFAULT_BROKER_FEE_PCT,
    "iis": {"type": 0, "opened": ""},
    "plan_mode": "generic",
    "risk_profile": "balanced",
    "cushion_target": CUSHION_TARGET,
    "max_issuer_weight": 20,
    "max_sector_weight": 35,
    "flows": [],
    "sectors": {},
    "schedule": {"snapshot": "daily", "refresh_h": 0},
    "positions": [],
}

RISK_TARGETS = {
    # акции / облигации / денежный рынок и кэш
    "conservative": {"stock": 0.25, "bond": 0.55, "cash": 0.20},
    "balanced":     {"stock": 0.40, "bond": 0.40, "cash": 0.20},
    "growth":       {"stock": 0.60, "bond": 0.25, "cash": 0.15},
}

# ---------------------------------------------------------------------------
# Работа с API MOEX ISS
# ---------------------------------------------------------------------------
_SSL_CONTEXT = None
_MOEX_SSL_CONTEXT = None
_SSL_HELP = (
    "Не удалось проверить SSL-сертификат MOEX ISS. Сейчас MOEX использует "
    "цепочку НУЦ Минцифры, которой нет в стандартном наборе certifi.\n"
    "Что проверить:\n"
    "  1) Дату и время на компьютере (неверные часы ломают проверку).\n"
    "  2) Положите рядом со скриптом локальный корневой сертификат "
    "Минцифры: минцифры.pem, минцифры.cer или минцифры.crt. "
    "Устанавливать его в Windows не нужно — скрипт использует файл "
    "только для MOEX и API Т-Инвестиций.\n"
    "  3) Обновите certifi: pip install -U certifi, затем перезапустите "
    "скрипт. Это не заменяет локальный российский корень, но обновит "
    "глобальные сертификаты.\n"
    "  4) Антивирус/VPN/корпоративный прокси с проверкой HTTPS "
    "(Kaspersky, Avast и др.) — добавьте iss.moex.com в исключения "
    "или отключите перехват HTTPS для этого адреса.\n"
    "  5) Откройте https://iss.moex.com/iss/securities/SBER.json в браузере: "
    "если браузер тоже ругается на сертификат — проблема в сети/антивирусе.\n"
    "  Временный обход (небезопасно!): задайте переменную окружения "
    "INVEST_SSL_NO_VERIFY=1 перед запуском.")


def _extra_ca_files():
    """Локальный CA Минцифры для MOEX и Т-Инвестиций (не для всей системы).

    iss.moex.com и API Т-Инвестиций используют российскую цепочку
    Russian Trusted Root/Sub CA, которой нет в certifi. Файл берётся из
    INVEST_EXTRA_CA или из минцифры.pem / минцифры.cer / минцифры.crt рядом
    со скриптом. Устанавливать сертификат в Windows не нужно; .cer
    понимается и в PEM-, и в DER-формате.
    """
    files = []
    env = os.environ.get("INVEST_EXTRA_CA", "").strip()
    if env:
        files.append(env)
    try:
        base = Path(__file__).resolve().parent
    except NameError:
        base = None
    if base is not None:
        for name in ("минцифры.pem", "минцифры.cer", "минцифры.crt"):
            files.append(str(base / name))
    return [f for f in files if os.path.isfile(f)]


def _load_ca_file(ctx, path):
    """Загружает корневой сертификат в PEM или DER (обычный скачанный .cer)."""
    data = Path(path).read_bytes()
    if b"-----BEGIN CERTIFICATE-----" not in data:
        pem = (b"-----BEGIN CERTIFICATE-----\n"
               + base64.encodebytes(data)
               + b"-----END CERTIFICATE-----\n")
        ctx.load_verify_locations(cadata=pem.decode("ascii"))
    else:
        ctx.load_verify_locations(cafile=str(path))


def _default_ca_context():
    """Обычный проверяемый SSL-контекст на глобальных корнях certifi."""
    import ssl
    try:
        import certifi
        return ssl.create_default_context(cafile=certifi.where())
    except ImportError:
        return ssl.create_default_context()


def _ru_trusted_context(global_name, service_name):
    """Контекст certifi + локальный корень Минцифры для одного сервиса."""
    global_vars = globals()
    if os.environ.get("INVEST_SSL_NO_VERIFY") == "1":
        return _ssl_context()
    ctx = global_vars[global_name]
    if ctx is None:
        ctx = _default_ca_context()
        for ca in _extra_ca_files():
            try:
                _load_ca_file(ctx, ca)
                print(f"[i] Сертификат Минцифры для {service_name}: {ca}")
            except Exception as e:
                print(f"[!] Не удалось загрузить сертификат {ca}: {e}")
        global_vars[global_name] = ctx
    return ctx


def _ssl_context():
    """Обычный SSL-контекст для сайтов на глобально признанных корнях ЦБ/ФНС."""
    global _SSL_CONTEXT
    if _SSL_CONTEXT is None:
        import ssl
        if os.environ.get("INVEST_SSL_NO_VERIFY") == "1":
            ctx = ssl._create_unverified_context()
            print("[!] INVEST_SSL_NO_VERIFY=1: проверка SSL-сертификатов "
                  "ОТКЛЮЧЕНА. Используйте только как временный обход.")
        else:
            ctx = _default_ca_context()
        _SSL_CONTEXT = ctx
    return _SSL_CONTEXT


def _moex_ssl_context():
    """Отдельный контекст только для iss.moex.com с российским корнем."""
    return _ru_trusted_context("_MOEX_SSL_CONTEXT", "MOEX ISS")


_TINVEST_SSL_CONTEXT = None


def _tinvest_ssl_context():
    """Отдельный SSL-контекст только для invest-public-api.tbank.ru."""
    return _ru_trusted_context("_TINVEST_SSL_CONTEXT", "API Т-Инвестиций")


def http_get_json(url, params):
    import time
    qs = urllib.parse.urlencode(params)
    last_err = None
    for attempt in range(3):
        try:
            req = urllib.request.Request(
                f"{url}?{qs}", headers={"User-Agent": "invest-planner/1.4"})
            with urllib.request.urlopen(req, timeout=25,
                                        context=_moex_ssl_context()) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except Exception as e:
            # Ошибка сертификата не лечится повторами — выходим сразу
            # с инструкцией, а не ждём 3 попытки × таймаут.
            reason = getattr(e, "reason", e)
            if "CERTIFICATE_VERIFY_FAILED" in str(e) or "certificate verify failed" in str(reason):
                raise RuntimeError(_SSL_HELP) from e
            last_err = e
            if attempt < 2:
                time.sleep(1.5 * (attempt + 1))
    raise RuntimeError(f"MOEX ISS недоступен ({url}): {last_err}")


# Недавние сбои котировок: 90 секунд не дёргаем MOEX повторно,
# чтобы правки портфеля не тормозили при проблемах с сетью.
_QUOTE_FAILS = {}
_QUOTE_FAIL_TTL = datetime.timedelta(seconds=90)


def search_secid(query):
    data = http_get_json(f"{ISS}/securities.json",
                         {"q": query, "iss.meta": "off", "limit": 10})
    rows = data["securities"]["data"]
    if not rows:
        return None, None
    cols = data["securities"]["columns"]
    i_traded = cols.index("is_traded")
    traded = [r for r in rows if r[i_traded] == 1]
    row = (traded or rows)[0]
    return row[cols.index("secid")], row[cols.index("shortname")]


def primary_board(secid):
    data = http_get_json(f"{ISS}/securities/{secid}.json",
                         {"iss.meta": "off", "iss.only": "boards"})
    cols = data["boards"]["columns"]
    for row in data["boards"]["data"]:
        b = dict(zip(cols, row))
        if b.get("is_primary") == 1:
            return b["engine"], b["market"], b["boardid"]
    raise RuntimeError(f"не найдена основная доска для {secid}")


def get_stock_quote(secid):
    engine, market, board = primary_board(secid)
    data = http_get_json(
        f"{ISS}/engines/{engine}/markets/{market}/boards/{board}/securities/{secid}.json",
        {"iss.meta": "off", "iss.only": "securities,marketdata",
         "securities.columns": "SECID,SHORTNAME,LOTSIZE,PREVPRICE",
         "marketdata.columns": "SECID,LAST"})
    sec = dict(zip(data["securities"]["columns"], data["securities"]["data"][0]))
    md = dict(zip(data["marketdata"]["columns"], data["marketdata"]["data"][0])) \
        if data["marketdata"]["data"] else {}
    price = md.get("LAST") or sec.get("PREVPRICE")
    if not price:
        raise RuntimeError(f"нет цены для {secid}")
    return {"kind": "stock", "secid": secid, "name": sec["SHORTNAME"],
            "price": float(price), "lot": int(sec.get("LOTSIZE") or 1)}


def get_bond_quote(secid):
    try:
        _, _, board = primary_board(secid)
    except Exception:
        board = "TQOB" if secid.startswith("SU") else "TQCB"
    data = http_get_json(
        f"{ISS}/engines/stock/markets/bonds/boards/{board}/securities/{secid}.json",
        {"iss.meta": "off", "iss.only": "securities,marketdata",
         "securities.columns": ("SECID,SHORTNAME,FACEVALUE,ACCRUEDINT,COUPONVALUE,"
                                "COUPONPERCENT,NEXTCOUPON,MATDATE,LISTLEVEL,"
                                "COUPONPERIOD,PREVPRICE"),
         "marketdata.columns": "SECID,LAST,YIELD"})
    if not data["securities"]["data"]:
        raise RuntimeError(f"облигация {secid} не найдена на доске {board}")
    sec = dict(zip(data["securities"]["columns"], data["securities"]["data"][0]))
    md = dict(zip(data["marketdata"]["columns"], data["marketdata"]["data"][0])) \
        if data["marketdata"]["data"] else {}
    price_pct = md.get("LAST") or sec.get("PREVPRICE")
    if not price_pct:
        raise RuntimeError(f"нет цены для {secid}")
    face = float(sec["FACEVALUE"])
    nkd = float(sec.get("ACCRUEDINT") or 0)
    price_rub = face * float(price_pct) / 100
    period = int(sec.get("COUPONPERIOD") or 182)
    coupon = float(sec.get("COUPONVALUE") or 0)
    return {
        "kind": "bond", "secid": secid, "name": sec["SHORTNAME"],
        "price_pct": float(price_pct), "price_rub": price_rub,
        "nkd": nkd, "full_price": price_rub + nkd,
        "face": face, "coupon": coupon,
        "coupons_per_year": round(365 / period, 1),
        "coupon_yield_year": coupon * (365 / period),
        "ytm": md.get("YIELD"), "next_coupon": sec.get("NEXTCOUPON"),
        "matdate": sec.get("MATDATE"), "listlevel": sec.get("LISTLEVEL"),
        "lot": 1,
    }


def get_quote(query, cache=None):
    if cache is not None and query in cache:
        return cache[query]
    fail = _QUOTE_FAILS.get(query)
    if fail and datetime.datetime.now() - fail[0] < _QUOTE_FAIL_TTL:
        raise RuntimeError(fail[1])
    try:
        secid = query
        is_plain_ticker = query.isascii() and query.isalpha()
        # SU... — код ОФЗ на MOEX, а RU000... у Т-Инвестиций — ISIN.
        # ISIN сначала переводим в настоящий SECID через поиск MOEX:
        # например, RU000A108EH4 -> SU26248RMFS6.
        if query.startswith("RU000") or not (
                query.startswith("SU") or is_plain_ticker):
            secid, _ = search_secid(query)
            if not secid:
                raise RuntimeError(f"не найдена бумага: {query}")
        if secid.startswith(("SU", "RU000")):
            q = get_bond_quote(secid)
        else:
            q = get_stock_quote(secid)
    except Exception as e:
        _QUOTE_FAILS[query] = (datetime.datetime.now(), str(e))
        raise
    _QUOTE_FAILS.pop(query, None)
    if cache is not None:
        cache[query] = q
    return q


# ---------------------------------------------------------------------------
# Сектора из отраслевых индексов MOEX (кэш на 12 часов)
# ---------------------------------------------------------------------------
_SECTOR_MAP_CACHE = {"ts": None, "map": {}}


def _index_constituents(index):
    """SECID-ы состава отраслевого индекса на последнюю торговую дату."""
    by_secid, start = {}, 0
    while True:
        data = http_get_json(
            f"{ISS}/statistics/engines/stock/markets/index/analytics/{index}.json",
            {"iss.meta": "off", "limit": 100, "start": start,
             "analytics.columns": "secids,tradedate"})
        cols = data["analytics"]["columns"]
        rows = data["analytics"]["data"]
        cursor = (dict(zip(data["analytics.cursor"]["columns"],
                           data["analytics.cursor"]["data"][0]))
                  if data["analytics.cursor"]["data"] else {})
        for row in rows:
            r = dict(zip(cols, row))
            by_secid[r["secids"]] = r["tradedate"]
        start += len(rows)
        if not rows or start >= int(cursor.get("TOTAL", 0)):
            break
    if not by_secid:
        return set()
    last_date = max(by_secid.values())
    return {s for s, d in by_secid.items() if d == last_date}


def load_index_sectors(force=False):
    """Карта secid → сектор из составов отраслевых индексов MOEX.

    Кэшируется: успех — на 12 часов, сбой — на 30 минут (чтобы при
    недоступной сети правки портфеля не ждали повторных запросов).
    Сбой отдельного индекса не мешает остальным, при полном сбое
    возвращается старый кэш (или пустая карта → словарь SECTORS).
    """
    now = datetime.datetime.now()
    ts = _SECTOR_MAP_CACHE["ts"]
    ttl = (datetime.timedelta(hours=12) if _SECTOR_MAP_CACHE["map"]
           else datetime.timedelta(minutes=30))
    if not force and ts and now - ts < ttl:
        return _SECTOR_MAP_CACHE["map"]
    result = {}
    with ThreadPoolExecutor(max_workers=5) as pool:
        futures = {pool.submit(_index_constituents, idx): sector
                   for idx, sector in SECTORAL_INDICES.items()}
        for fut in as_completed(futures):
            sector = futures[fut]
            try:
                for secid in fut.result():
                    result.setdefault(secid, sector)
            except Exception:
                continue  # конкретный индекс недоступен — пропускаем
    if result:
        _SECTOR_MAP_CACHE["map"] = result
    _SECTOR_MAP_CACHE["ts"] = now
    return _SECTOR_MAP_CACHE["map"]


def sector_for(q, issuer, overrides=None, index_map=None):
    """Сектор бумаги. Приоритет: ручное переопределение пользователя →
    состав отраслевого индекса MOEX (акции) / справочник эмитентов
    (облигации) → статичный словарь → «прочее»."""
    overrides = overrides or {}
    index_map = index_map if index_map is not None else _SECTOR_MAP_CACHE["map"]
    secid = q["secid"]
    if secid in overrides:
        return overrides[secid]
    if q["kind"] == "bond":
        if secid.startswith("SU"):
            return "гособлигации"
        # Если отрасль заёмщика известна — показываем её. Остальные
        # негосударственные облигации больше не проваливаются в «прочее».
        return BOND_ISSUER_SECTOR.get(issuer.split()[0], "корпоблигации")
    return index_map.get(secid) or SECTORS.get(secid, "прочее")


# ---------------------------------------------------------------------------
# Портфель (параллельная загрузка котировок + P&L)
# ---------------------------------------------------------------------------
def load_portfolio():
    if not PORTFOLIO_FILE.exists():
        PORTFOLIO_FILE.write_text(
            json.dumps(PORTFOLIO_TEMPLATE, ensure_ascii=False, indent=2),
            encoding="utf-8")
        print(f"[i] Создан файл портфеля: {PORTFOLIO_FILE}\n")
    return json.loads(PORTFOLIO_FILE.read_text(encoding="utf-8"))


def save_portfolio(pf):
    PORTFOLIO_FILE.write_text(
        json.dumps(pf, ensure_ascii=False, indent=2),
        encoding="utf-8")


def profile_settings(pf):
    """Настройки пользователя; у старого портфеля сохраняется личный режим."""
    pf = pf or {}
    mode = pf.get("plan_mode", "personal")
    if mode not in ("generic", "personal"):
        mode = "personal"
    risk = pf.get("risk_profile", "balanced")
    if risk not in RISK_TARGETS:
        risk = "balanced"

    def number(key, default, lo, hi):
        try:
            value = float(pf.get(key, default))
        except (TypeError, ValueError):
            value = float(default)
        return min(hi, max(lo, value))

    return {
        "plan_mode": mode,
        "risk_profile": risk,
        "targets": RISK_TARGETS[risk],
        "cushion_target": number("cushion_target", CUSHION_TARGET, 0, 100_000_000),
        "max_issuer_weight": number("max_issuer_weight", 20, 1, 100) / 100,
        "max_sector_weight": number("max_sector_weight", 35, 1, 100) / 100,
        "flows": pf.get("flows") or [],
        "sectors": pf.get("sectors") or {},
    }


def schedule_settings(pf):
    """Расписание автозадач сервера: автоснимки и автообновление цен."""
    sch = (pf or {}).get("schedule") or {}
    snap = sch.get("snapshot", "daily")
    if snap not in ("off", "daily", "weekly", "monthly"):
        snap = "daily"
    try:
        ref = int(sch.get("refresh_h", 0))
    except (TypeError, ValueError):
        ref = 0
    if ref not in REFRESH_CHOICES:
        ref = 0
    return {"snapshot": snap, "refresh_h": ref}


def position_account_key(pos):
    return str((pos or {}).get("account") or "broker")


def account_meta_is_iis(account):
    account = account or {}
    return bool(account.get("is_iis")) or account.get("type") == "ACCOUNT_TYPE_IIS"


def position_is_iis(pos, pf=None):
    pos = pos or {}
    if pos.get("is_iis") is not None:
        return bool(pos.get("is_iis"))
    if str(pos.get("account_type") or "") == "ACCOUNT_TYPE_IIS":
        return True
    key = position_account_key(pos)
    if key == "iis":
        return True
    if key.startswith("tinvest:") and pf:
        account_id = key.split(":", 1)[1]
        for account in ((pf.get("tinvest") or {}).get("accounts") or []):
            if str(account.get("id")) == account_id:
                return bool(account.get("is_iis")) or account.get("type") == "ACCOUNT_TYPE_IIS"
    return False


def rows_for_contour(rows, contour="broker", pf=None, account_key=None):
    if account_key:
        return [r for r in rows if position_account_key(r.get("pos")) == account_key]
    if contour == "all":
        return list(rows)
    want_iis = contour == "iis"
    return [r for r in rows if position_is_iis(r.get("pos"), pf) == want_iis]


def _flow_account_key(flow, legacy_account_id=None):
    explicit = str((flow or {}).get("account_key") or "").strip()
    if explicit:
        return explicit
    if (flow or {}).get("source") == "tinvest" and legacy_account_id:
        return f"tinvest:{legacy_account_id}"
    return str((flow or {}).get("account") or "broker")


def flows_for_contour(flows, contour="broker", pf=None, account_key=None):
    cfg = (pf or {}).get("tinvest") or {}
    legacy_id = cfg.get("account_id")
    accounts = {f"tinvest:{a.get('id')}": a for a in cfg.get("accounts") or []}
    result = []
    for flow in flows or []:
        key = _flow_account_key(flow, legacy_id)
        if account_key and key != account_key:
            continue
        if not account_key and contour != "all":
            is_iis = key == "iis" or bool(flow.get("is_iis"))
            if key in accounts:
                is_iis = account_meta_is_iis(accounts[key])
            if (contour == "iis") != is_iis:
                continue
        result.append(flow)
    return result


def _primary_broker_account_id(pf):
    cfg = (pf or {}).get("tinvest") or {}
    primary = str(cfg.get("primary_account_id") or "")
    if primary:
        return primary
    legacy = str(cfg.get("account_id") or "")
    accounts = {str(a.get("id")): a for a in cfg.get("accounts") or []}
    if legacy and (legacy not in accounts or not account_meta_is_iis(accounts[legacy])):
        return legacy
    selected = cfg.get("selected_account_ids") or ([legacy] if legacy else [])
    for account_id in selected:
        if not account_meta_is_iis(accounts.get(str(account_id))):
            return str(account_id)
    return ""


def cash_components(pf):
    """Независимые денежные остатки по контурам и счетам без двойного счёта."""
    pf = pf or {}
    cfg = pf.get("tinvest") or {}
    primary = _primary_broker_account_id(pf)
    accounts = {str(a.get("id")): a for a in cfg.get("accounts") or []}
    result = {"broker": float(pf.get("cash_rub", 0) or 0)}
    if float(pf.get("cash_iis", 0) or 0):
        result["iis"] = float(pf.get("cash_iis", 0) or 0)
    for account_id, value in (cfg.get("cash_by_account") or {}).items():
        account_id = str(account_id)
        if account_id == primary and not account_meta_is_iis(accounts.get(account_id)):
            result["broker"] = float(value or 0)
        else:
            result[f"tinvest:{account_id}"] = float(value or 0)
    return result


def main_cash(pf):
    cfg = (pf or {}).get("tinvest") or {}
    accounts = {str(a.get("id")): a for a in cfg.get("accounts") or []}
    return sum(value for key, value in cash_components(pf).items()
               if key == "broker" or not (
                   key == "iis" or account_meta_is_iis(
                       accounts.get(key.split(":", 1)[1]))))


def iis_cash(pf):
    cfg = (pf or {}).get("tinvest") or {}
    accounts = {str(a.get("id")): a for a in cfg.get("accounts") or []}
    return sum(value for key, value in cash_components(pf).items()
               if key == "iis" or (key.startswith("tinvest:") and account_meta_is_iis(
                   accounts.get(key.split(":", 1)[1]))))


def account_cash(pf, account_key):
    if account_key.startswith("tinvest:"):
        account_id = account_key.split(":", 1)[1]
        cfg = (pf or {}).get("tinvest") or {}
        if account_id in (cfg.get("cash_by_account") or {}):
            return float(cfg["cash_by_account"][account_id] or 0)
        if account_id == _primary_broker_account_id(pf):
            return float((pf or {}).get("cash_rub", 0) or 0)
        return 0.0
    return cash_components(pf).get(account_key, 0.0)


def _fallback_sector(query, overrides):
    """Сектор строки без котировки: ручное переопределение → статичный
    словарь для тикеров (работает и без сети) → «прочее»."""
    if query in overrides:
        return overrides[query]
    key = query.upper()
    if query.isascii() and query.isalpha() and key in overrides:
        return overrides[key]
    if query.isascii() and query.isalpha() and key in SECTORS:
        return SECTORS[key]
    return "прочее"


def _dedupe_synced_rows(pf, rows):
    """Убирает только ручные дубли той же бумаги на синхронизированном счёте."""
    synced_groups = {}
    for row in rows:
        pos = row["pos"]
        if row.get("zero") or not row.get("q") or pos.get("source") != "tinvest":
            continue
        key = (row["q"]["secid"], position_account_key(pos))
        synced_groups.setdefault(key, []).append(row)

    removed = set()
    removed_names = []
    for (secid, account_key), synced in synced_groups.items():
        keeper = synced[0]
        donors = []
        for row in rows:
            pos = row["pos"]
            if row is keeper or row.get("zero") or not row.get("q"):
                continue
            if row["q"]["secid"] != secid or pos.get("source") == "tinvest":
                continue
            # Ручной дубль удаляется только на обычном синхронизированном
            # контуре. Ручной ИИС и позиции любых других счетов сохраняются.
            if (position_account_key(pos) == "broker"
                    and not position_is_iis(keeper["pos"], pf)):
                donors.append(row)
        for donor in donors:
            for field in ("avg_price", "avg_price_pct"):
                if (keeper["pos"].get(field) in (None, "")
                        and donor["pos"].get(field) not in (None, "")):
                    keeper["pos"][field] = donor["pos"][field]
            if keeper.get("avg_price") is None and donor.get("avg_price"):
                keeper["avg_price"] = donor["avg_price"]
                q = keeper["q"]
                qty = float(keeper["pos"].get("qty", 0))
                unit = q["price_rub"] if q["kind"] == "bond" else q["price"]
                basis = keeper["avg_price"] * qty
                keeper["cost_basis"] = basis
                keeper["pnl_rub"] = (unit - keeper["avg_price"]) * qty
                keeper["pnl_pct"] = (keeper["pnl_rub"] / basis * 100) if basis else None
            removed.add(donor["idx"])
            removed_names.append(str(donor["pos"].get("query")))

    if not removed:
        return rows
    pf["positions"] = [p for idx, p in enumerate(pf["positions"])
                       if idx not in removed]
    save_portfolio(pf)
    print(f"[i] Удалены дубли позиций после синхронизации: "
          f"{', '.join(removed_names)}")
    return [r for r in rows if r["idx"] not in removed]


def value_portfolio(pf, cache=None):
    """Параллельно загружает котировки и считает портфель и P&L.

    Если передан cache с уже загруженными котировками, догружает только
    недостающие бумаги — правки количества/цен не дёргают MOEX заново.
    """
    queries = {CASH_FUND}
    for pos in pf["positions"]:
        if float(pos.get("qty", 0)) > 0:
            queries.add(pos["query"])

    cache = dict(cache) if cache else {}
    overrides = pf.get("sectors") or {}
    index_sectors = load_index_sectors()
    errors = {}
    missing = [q for q in queries if q not in cache]
    if missing:
        with ThreadPoolExecutor(max_workers=8) as pool:
            future_map = {pool.submit(get_quote, q): q for q in missing}
            for fut in as_completed(future_map):
                q_str = future_map[fut]
                try:
                    cache[q_str] = fut.result()
                except Exception as e:
                    errors[q_str] = str(e)

    rows = []
    for idx, pos in enumerate(pf["positions"]):
        qty = float(pos.get("qty", 0))
        q_str = pos["query"]
        avg_raw = pos.get("avg_price")
        avg_price = float(avg_raw) if avg_raw not in (None, "") else None

        if qty <= 0:
            rows.append({"idx": idx, "pos": pos, "q": cache.get(q_str),
                         "value": 0.0, "issuer": pos.get("note", q_str),
                         "sector": _fallback_sector(q_str, overrides),
                         "zero": True,
                         "avg_price": avg_price, "pnl_rub": None,
                         "pnl_pct": None, "cost_basis": None})
            continue

        if q_str in cache:
            q = cache[q_str]
            unit = q["full_price"] if q["kind"] == "bond" else q["price"]
            value = unit * qty
            issuer = pos.get("note") or q["name"]
            sector = sector_for(q, issuer, overrides, index_sectors)
            if q["kind"] == "bond" and q["secid"].startswith("SU"):
                issuer = "Минфин"
                sector = overrides.get(q["secid"], "гособлигации")

            pnl_rub = pnl_pct = cost_basis = None
            if q["kind"] == "bond" and avg_price is None:
                avg_pct = pos.get("avg_price_pct")
                try:
                    avg_pct = float(avg_pct)
                except (TypeError, ValueError):
                    avg_pct = 0.0
                if avg_pct > 0:
                    avg_price = q["face"] * avg_pct / 100.0
            if avg_price is not None and avg_price > 0:
                unit_clean = q["price_rub"] if q["kind"] == "bond" else q["price"]
                cost_basis = avg_price * qty
                pnl_rub = (unit_clean - avg_price) * qty
                pnl_pct = pnl_rub / cost_basis * 100

            rows.append({"idx": idx, "pos": pos, "q": q, "value": value,
                         "issuer": issuer, "sector": sector, "zero": False,
                         "avg_price": avg_price, "pnl_rub": pnl_rub,
                         "pnl_pct": pnl_pct, "cost_basis": cost_basis})
        else:
            rows.append({"idx": idx, "pos": pos, "q": None, "value": 0.0,
                         "issuer": pos.get("note") or q_str,
                         "sector": _fallback_sector(q_str, overrides),
                         "error": errors.get(q_str, "ошибка"),
                         "zero": False, "avg_price": avg_price,
                         "pnl_rub": None, "pnl_pct": None, "cost_basis": None})
    rows = _dedupe_synced_rows(pf, rows)
    return rows, cache


# ---------------------------------------------------------------------------
# Отчёт и план (с настраиваемой комиссией брокера)
# ---------------------------------------------------------------------------
def fmt(x):
    return f"{x:,.0f}".replace(",", " ")


def parse_user_date(value):
    """Принимает ДД-ММ-ГГГГ и старый ISO из JSON, хранит даты в ISO."""
    if isinstance(value, datetime.datetime):
        return value.date()
    if isinstance(value, datetime.date):
        return value
    text = str(value or "").strip()
    for pattern in ("%d-%m-%Y", "%Y-%m-%d", "%d.%m.%Y"):
        try:
            return datetime.datetime.strptime(text, pattern).date()
        except ValueError:
            continue
    raise ValueError("Дата должна быть в формате ДД-ММ-ГГГГ")


def date_ru(value):
    """Единый видимый формат даты: ДД-ММ-ГГГГ."""
    if value in (None, ""):
        return "—"
    if isinstance(value, datetime.datetime):
        return value.strftime("%d-%m-%Y")
    if isinstance(value, datetime.date):
        return value.strftime("%d-%m-%Y")
    text = str(value).strip()
    try:
        if len(text) > 10:
            return datetime.datetime.fromisoformat(
                text.replace("Z", "+00:00")).strftime("%d-%m-%Y")
        return parse_user_date(text).strftime("%d-%m-%Y")
    except (ValueError, TypeError):
        return text


def datetime_ru(value, seconds=False):
    """ДД-ММ-ГГГГ ЧЧ:ММ[:СС] для меток времени в интерфейсе."""
    if value in (None, ""):
        return "—"
    try:
        dt = value if isinstance(value, datetime.datetime) else \
            datetime.datetime.fromisoformat(str(value).replace("Z", "+00:00"))
        return dt.strftime("%d-%m-%Y %H:%M:%S" if seconds else "%d-%m-%Y %H:%M")
    except (ValueError, TypeError):
        return str(value)


def with_fee(cost, fee_rate):
    return cost * (1.0 + fee_rate)


def print_report(rows, cash, pf=None):
    profile = profile_settings(pf)
    active_rows = [r for r in rows if not r.get("zero")]
    total = sum(r["value"] for r in active_rows) + cash
    if total <= 0:
        print("[!] Портфель пуст или котировки недоступны.\n")
        return 0, {}, {}
    by_class, by_issuer, by_sector = {}, {}, {}
    for r in active_rows:
        if r["q"]:
            cls = {"stock": "Акции/фонды", "bond": "Облигации"}[r["q"]["kind"]]
            if r["q"]["secid"] == CASH_FUND:
                cls = "Денежный рынок (LQDT)"
            if r["q"]["kind"] == "bond" and r["q"]["secid"].startswith("SU"):
                cls = "ОФЗ"
        else:
            cls = "Без котировки"
        by_class[cls] = by_class.get(cls, 0) + r["value"]
        by_issuer[r["issuer"]] = by_issuer.get(r["issuer"], 0) + r["value"]
        by_sector[r["sector"]] = by_sector.get(r["sector"], 0) + r["value"]

    print("=" * 62)
    print("ПОРТФЕЛЬ НА СЕЙЧАС")
    print("=" * 62)
    for r in active_rows:
        pos, q = r["pos"], r["q"]
        if q:
            extra = (f" | {q['full_price']:.2f} ₽ ({q['price_pct']:.2f}% + НКД {q['nkd']:.2f})"
                     if q["kind"] == "bond" else f" | {q['price']:.2f} ₽")
            pnl = ""
            if r["pnl_rub"] is not None:
                s = "+" if r["pnl_rub"] >= 0 else ""
                pnl = f" | P&L {s}{fmt(r['pnl_rub'])} ₽ ({s}{r['pnl_pct']:.1f}%)"
            print(f"  {pos.get('note', pos['query']):<22} {pos['qty']:>5} шт "
                  f"= {fmt(r['value']):>9} ₽{extra}{pnl}")
        else:
            print(f"  {pos.get('note', pos['query']):<22} {pos['qty']:>5} шт "
                  f"  [нет котировки: {r.get('error', '')}]")
    print(f"  {'Свободные деньги':<22} {'':>7} = {fmt(cash):>9} ₽")
    print("-" * 62)
    print(f"  ИТОГО: {fmt(total)} ₽\n")

    print("Структура по классам:")
    for k, v in sorted(by_class.items(), key=lambda x: -x[1]):
        print(f"  {k:<22} {fmt(v):>9} ₽  ({v / total:.1%})")
    print("\nПо секторам:")
    for k, v in sorted(by_sector.items(), key=lambda x: -x[1]):
        print(f"  {k:<22} {fmt(v):>9} ₽  ({v / total:.1%})")

    print("\nКонтроль лимитов:")
    for issuer, v in sorted(by_issuer.items(), key=lambda x: -x[1]):
        w = v / total
        if issuer == "Минфин":
            if w > 0.08:
                print(f"  эмитент {issuer:<18} {w:>6.1%}  (лимит не применяется)")
            continue
        flag = "  <-- ПРЕВЫШЕНИЕ!" if w > profile["max_issuer_weight"] else ""
        if w > 0.08 or flag:
            print(f"  эмитент {issuer:<18} {w:>6.1%}{flag}")
    oil = by_sector.get("нефтегаз", 0) / total
    print(f"  нефтегаз суммарно        {oil:>6.1%}"
          + (f"  <-- выше лимита {profile['max_sector_weight']:.0%}, не докупать!"
             if oil > profile["max_sector_weight"] else ""))
    print()
    return total, by_issuer, by_sector


def allocation_snapshot(rows, cash):
    """Текущие классы активов, сектора и эмитенты по рыночной стоимости."""
    active = [r for r in rows if not r.get("zero")]
    values = {"stock": 0.0, "bond": 0.0, "cash": float(cash)}
    by_sector, by_issuer = {}, {}
    for r in active:
        q = r["q"]
        if not q:
            continue
        if q["secid"] == CASH_FUND:
            cls = "cash"
        elif q["kind"] == "bond":
            cls = "bond"
        else:
            cls = "stock"
        values[cls] += r["value"]
        by_sector[r["sector"]] = by_sector.get(r["sector"], 0) + r["value"]
        by_issuer[r["issuer"]] = by_issuer.get(r["issuer"], 0) + r["value"]
    total = sum(values.values())
    return values, total, by_sector, by_issuer


def allocation_advice(rows, cash, profile, iis_cfg=None):
    """Базовые правила без привязки к чужому списку бумаг."""
    values, total, by_sector, by_issuer = allocation_snapshot(rows, cash)
    if total <= 0:
        return ["Добавьте свои позиции и кэш — после этого появятся рекомендации "
                "по структуре портфеля."]

    advice = []
    names = {"stock": "акции", "bond": "облигации", "cash": "денежный рынок и кэш"}
    targets = profile["targets"]
    actual = {k: v / total for k, v in values.items()}
    for cls in ("stock", "bond", "cash"):
        if actual[cls] > targets[cls] + 0.10:
            advice.append(f"{names[cls].capitalize()}: {actual[cls]:.0%} при ориентире "
                          f"{targets[cls]:.0%} — не увеличивать долю новыми деньгами.")
    underweight = min(("stock", "bond", "cash"),
                      key=lambda k: actual[k] - targets[k])
    advice.append(f"Приоритет пополнения: {names[underweight]} "
                  f"(сейчас {actual[underweight]:.0%}, ориентир {targets[underweight]:.0%}).")

    cushion_deficit = profile["cushion_target"] - values["cash"]
    if cushion_deficit > 0:
        advice.append(f"До резерва не хватает {fmt(cushion_deficit)} ₽: сначала пополнять "
                      "денежный рынок/кэш, не рискованные активы.")

    for sector, value in sorted(by_sector.items(), key=lambda x: -x[1]):
        weight = value / total
        if weight > profile["max_sector_weight"]:
            advice.append(f"Сектор «{sector}»: {weight:.0%} выше лимита "
                          f"{profile['max_sector_weight']:.0%} — разбавлять другими секторами.")
    for issuer, value in sorted(by_issuer.items(), key=lambda x: -x[1]):
        weight = value / total
        if issuer != "Минфин" and weight > profile["max_issuer_weight"]:
            advice.append(f"Эмитент «{issuer}»: {weight:.0%} выше лимита "
                          f"{profile['max_issuer_weight']:.0%} — не докупать.")

    try:
        iis_type = int((iis_cfg or {}).get("type", 0))
    except (TypeError, ValueError):
        iis_type = 0
    if iis_type == 0:
        advice.append("ИИС не указан: план строится без налоговых льгот. Если счёт есть, "
                      "укажите тип и дату открытия в карточке ИИС.")
    return advice[:7]


def build_generic_plan(amount, rows, cash, profile, iis_cfg=None):
    """Общий план распределения без рекомендации конкретных бумаг."""
    values, total, by_sector, by_issuer = allocation_snapshot(rows, cash)
    remaining = float(amount)
    planned = dict(values)
    plan = [("Профиль", "Общий ориентир для сохранения и роста капитала, "
                         "а не индивидуальная рекомендация конкретных бумаг", 0)]

    for sector, value in sorted(by_sector.items(), key=lambda x: -x[1]):
        if total and value / total > profile["max_sector_weight"]:
            plan.append(("Лимиты", f"Сектор «{sector}» выше лимита — новыми деньгами "
                                   "не пополнять", 0))
    for issuer, value in sorted(by_issuer.items(), key=lambda x: -x[1]):
        if total and issuer != "Минфин" and value / total > profile["max_issuer_weight"]:
            plan.append(("Лимиты", f"Эмитент «{issuer}» выше лимита — не докупать", 0))

    deficit = max(0.0, profile["cushion_target"] - planned["cash"])
    if deficit > 0 and remaining > 0:
        take = min(remaining, deficit)
        plan.append(("Подушка", f"Резерв: {fmt(take)} ₽ в фонд денежного рынка "
                                "или оставить кэшем", take))
        planned["cash"] += take
        remaining -= take

    names = {"stock": "Акции", "bond": "Облигации", "cash": "Подушка"}
    texts = {
        "stock": "ликвидные акции или широкий фонд; конкретный выбор — самостоятельно",
        "bond": "качественные облигации/ОФЗ с подходящим сроком и доходностью",
        "cash": "денежный рынок или кэш",
    }
    total_after = total + amount
    targets = profile["targets"]
    # Сначала самый недобранный класс, затем остальные. Целевые суммы считаем
    # от стоимости портфеля после пополнения.
    order = sorted(("stock", "bond", "cash"),
                   key=lambda k: targets[k] * total_after - planned[k], reverse=True)
    for cls in order:
        need = max(0.0, targets[cls] * total_after - planned[cls])
        take = min(remaining, need)
        if take >= 1:
            plan.append((names[cls], f"Ориентир {targets[cls]:.0%}: {texts[cls]}", take))
            planned[cls] += take
            remaining -= take

    # Если отклонений нет, распределяем остаток пропорционально профилю.
    if remaining >= 1:
        for cls in ("bond", "stock", "cash"):
            take = remaining * targets[cls]
            if take >= 1:
                plan.append((names[cls], f"Пропорциональное пополнение: {texts[cls]}", take))
        remaining = 0.0
    if not any(cost > 0 for _, _, cost in plan):
        plan.append(("Остаток", "Суммы пока недостаточно для покупки — накопить кэшем", 0))
    return plan


def build_plan(amount, today, rows, cache, cash, fee_pct=DEFAULT_BROKER_FEE_PCT, pf=None):
    profile = profile_settings(pf)
    if profile["plan_mode"] == "generic":
        return build_generic_plan(amount, rows, cash, profile, (pf or {}).get("iis"))
    cushion_target = profile["cushion_target"]
    max_issuer_weight = profile["max_issuer_weight"]
    fee_rate = max(0.0, float(fee_pct)) / 100.0
    active_rows = [r for r in rows if not r.get("zero")]
    total = sum(r["value"] for r in active_rows) + cash + amount
    by_issuer = {}
    for r in active_rows:
        by_issuer[r["issuer"]] = by_issuer.get(r["issuer"], 0) + r["value"]

    liquid = cash + sum(r["value"] for r in active_rows
                        if r["q"] and r["q"]["secid"] == CASH_FUND)
    lqdt = get_quote(CASH_FUND, cache)
    fee_note = f" (с комиссией {fee_pct:g}%)" if fee_rate > 0 else ""

    plan, remaining = [], float(amount)

    # --- шаг 0: месяц ИИС ---
    try:
        iis_type = int(((pf or {}).get("iis") or {}).get("type", 0))
    except (TypeError, ValueError):
        iis_type = 0
    iis_label = {1: "ИИС-1", 2: "ИИС-2", 3: "ИИС-3"}.get(iis_type, "ИИС")
    if today.month in IIS_MONTHS:
        q = get_quote(IIS_BOND["secid"], cache)
        take = min(IIS_AMOUNT, remaining)
        qty = int(take // with_fee(q["full_price"], fee_rate))
        if qty >= 1:
            cost = with_fee(qty * q["full_price"], fee_rate)
            plan.append((iis_label, f"взнос {fmt(take)} ₽, купить {qty} шт "
                                  f"{IIS_BOND['name']} по {q['price_pct']:.2f}% "
                                  f"(~{fmt(q['full_price'])} ₽ с НКД){fee_note}", cost))
            remaining -= cost
        else:
            plan.append((iis_label, f"взнос {fmt(take)} ₽ (на ОФЗ не хватает — "
                                  f"пусть лежит на ИИС до следующего раза)", take))
            remaining -= take

    # --- шаг 1: подушка в LQDT ---
    deficit = max(0, cushion_target - liquid)
    if deficit > 0:
        take = min(remaining * 0.5, deficit)
        qty = int(take // with_fee(lqdt["price"], fee_rate))
        if qty >= 1:
            cost = with_fee(qty * lqdt["price"], fee_rate)
            plan.append(("Подушка", f"LQDT × {qty} (~{lqdt['price']:.2f} ₽) — "
                                    f"до цели {fmt(cushion_target)} ₽ "
                                    f"не хватает {fmt(deficit)} ₽", cost))
            remaining -= cost
    else:
        plan.append(("Подушка", f"цель {fmt(cushion_target)} ₽ закрыта", 0))

    # --- шаг 2: облигация месяца из лестницы ---
    n = len(BONDS)
    picked = None
    for i in range(n):
        cand = BONDS[(today.month + i) % n]
        if by_issuer.get(cand["issuer"], 0) / max(total, 1) > max_issuer_weight:
            continue
        try:
            q = get_quote(cand["secid"], cache)
        except Exception as e:
            plan.append(("Лестница", f"{cand['name']}: нет котировки ({e})", 0))
            continue
        if q["price_pct"] > BOND_MAX_PRICE_PCT:
            plan.append(("Лестница", f"{cand['name']}: {q['price_pct']:.2f}% — "
                                     f"дороже 101%, пропускаем", 0))
            continue
        if q["ytm"] is not None and q["ytm"] < BOND_MIN_YTM:
            plan.append(("Лестница", f"{cand['name']}: YTM {q['ytm']:.1f}% < "
                                     f"{BOND_MIN_YTM}%, пропускаем", 0))
            continue
        picked = (cand, q)
        break
    if picked:
        cand, q = picked
        budget = min(BOND_BUDGET, remaining)
        qty = min(BOND_MAX_QTY, int(budget // with_fee(q["full_price"], fee_rate)))
        if qty >= 1:
            cost = with_fee(qty * q["full_price"], fee_rate)
            ytm = f"{q['ytm']:.1f}%" if q["ytm"] else "н/д"
            plan.append(("Лестница",
                         f"{cand['name']} × {qty} по {q['price_pct']:.2f}% "
                         f"(~{fmt(q['full_price'])} ₽ с НКД), YTM {ytm}, "
                         f"купон {q['coupon']:.2f} ₽ ~{q['coupons_per_year']:.0f} р/год, "
                         f"погашение {q['matdate']}", cost))
            remaining -= cost
        else:
            plan.append(("Лестница", f"{cand['name']}: не хватает бюджета "
                                     f"({fmt(with_fee(q['full_price'], fee_rate))} ₽ с комиссией)", 0))
    else:
        plan.append(("Лестница", "подходящих облигаций нет — остаток в LQDT", 0))

    # --- шаг 3: акция месяца ---
    picked = None
    for i in range(len(STOCKS)):
        cand = STOCKS[(today.month + i) % len(STOCKS)]
        if by_issuer.get(cand["issuer"], 0) / max(total, 1) > max_issuer_weight:
            continue
        try:
            q = get_quote(cand["secid"], cache)
        except Exception as e:
            plan.append(("Акции", f"{cand['name']}: нет котировки ({e})", 0))
            continue
        picked = (cand, q)
        break
    if picked:
        cand, q = picked
        budget = min(STOCK_BUDGET, remaining)
        lot_cost = with_fee(q["price"] * q["lot"], fee_rate)
        qty = int(budget // lot_cost) * q["lot"]
        if qty >= q["lot"]:
            cost = with_fee(qty * q["price"], fee_rate)
            plan.append(("Акции", f"{cand['name']} ({q['secid']}) × {qty} "
                                  f"по {q['price']:.2f} ₽{fee_note}", cost))
            remaining -= cost
        else:
            plan.append(("Акции", f"{cand['name']}: лот стоит {fmt(lot_cost)} ₽, "
                                  f"не хватает — остаток копим в LQDT", 0))

    # --- шаг 4: остаток ---
    if remaining > 0:
        qty = int(remaining // with_fee(lqdt["price"], fee_rate))
        if qty >= 1:
            cost = with_fee(qty * lqdt["price"], fee_rate)
            plan.append(("Остаток", f"LQDT × {qty} — парковка до следующего месяца", cost))
            remaining -= cost
        plan.append(("Остаток", f"неизрасходовано {fmt(max(0, remaining))} ₽ (сдача)", 0))
    return plan


# ---------------------------------------------------------------------------
# База данных SQLite (совместима с существующей портфель.db)
# ---------------------------------------------------------------------------
def init_db():
    conn = sqlite3.connect(DB_FILE)
    conn.executescript("""
        CREATE TABLE IF NOT EXISTS runs(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            ts TEXT, amount REAL, total REAL, cash REAL);
        CREATE TABLE IF NOT EXISTS run_items(
            run_id INTEGER, secid TEXT, name TEXT, qty REAL,
            price REAL, value REAL, kind TEXT, account TEXT);
        CREATE TABLE IF NOT EXISTS run_plans(
            run_id INTEGER, step TEXT, text TEXT, cost REAL);
    """)
    return conn


SNAPSHOT_CASH_SECID = "__CASH_RUB__"


def save_run(amount, total, cash, rows, plan, cash_by_account=None):
    conn = init_db()
    cur = conn.cursor()
    cur.execute("INSERT INTO runs(ts, amount, total, cash) VALUES(?,?,?,?)",
                (datetime.datetime.now().isoformat(timespec="seconds"),
                 amount, total, cash))
    run_id = cur.lastrowid
    for r in rows:
        if r.get("zero"):
            continue
        q, pos = r["q"], r["pos"]
        cur.execute(
            "INSERT INTO run_items VALUES(?,?,?,?,?,?,?,?)",
            (run_id, q["secid"] if q else pos["query"],
             pos.get("note", pos["query"]), pos.get("qty", 0),
             (q["full_price"] if q and q["kind"] == "bond"
              else (q["price"] if q else None)),
             r["value"], (q["kind"] if q else "unknown"),
             position_account_key(pos)))
    for account_key, value in (cash_by_account or {}).items():
        value = float(value or 0)
        if not value:
            continue
        cur.execute(
            "INSERT INTO run_items VALUES(?,?,?,?,?,?,?,?)",
            (run_id, SNAPSHOT_CASH_SECID, "Свободные деньги", 1,
             value, value, "cash", account_key))
    for step, text, cost in plan:
        cur.execute("INSERT INTO run_plans VALUES(?,?,?,?)",
                    (run_id, step, text, cost))
    conn.commit()
    conn.close()
    return run_id


def load_history():
    conn = init_db()
    rows = conn.execute(
        "SELECT ts, total FROM runs ORDER BY ts").fetchall()
    conn.close()
    return rows


def load_contour_history(contour="broker", pf=None, account_key=None):
    """Единая серия контура по позициям снимков, без скачка на старом ИИС.

    В старых снимках runs.cash относится к основному счёту. В новых кэш
    каждого счёта хранится отдельной строкой run_items в прежней схеме.
    """
    conn = init_db()
    runs = conn.execute("SELECT id, ts, total, cash FROM runs ORDER BY ts").fetchall()
    cfg = (pf or {}).get("tinvest") or {}
    account_meta = {f"tinvest:{a.get('id')}": a for a in cfg.get("accounts") or []}
    result = []
    cash_start = None
    for run_id, ts, run_total, run_cash in runs:
        items = conn.execute(
            "SELECT secid, value, kind, account FROM run_items WHERE run_id=?",
            (run_id,)).fetchall()
        has_cash_rows = any(kind == "cash" or secid == SNAPSHOT_CASH_SECID
                            for secid, _, kind, _ in items)
        if has_cash_rows and cash_start is None:
            cash_start = ts
        totals = {"broker": 0.0, "iis": 0.0}
        for secid, value, kind, account in items:
            is_cash = kind == "cash" or secid == SNAPSHOT_CASH_SECID
            account = account or "broker"
            is_iis = account == "iis" or account_meta_is_iis(account_meta.get(account))
            bucket = "iis" if is_iis else "broker"
            if not is_cash:
                totals[bucket] += float(value or 0)
        if account_key:
            total = sum(float(value or 0) for secid, value, kind, account in items
                        if (account or "broker") == account_key
                        and kind != "cash" and secid != SNAPSHOT_CASH_SECID)
            if has_cash_rows:
                total += sum(float(value or 0) for secid, value, kind, account in items
                             if (account or "broker") == account_key
                             and (kind == "cash" or secid == SNAPSHOT_CASH_SECID))
        elif contour == "all":
            if has_cash_rows:
                total = sum(float(value or 0) for _, value, _, _ in items)
            else:
                total = float(run_total or 0)
        else:
            total = totals[contour]
            if contour == "broker":
                total += (sum(float(value or 0) for secid, value, kind, account in items
                              if (kind == "cash" or secid == SNAPSHOT_CASH_SECID)
                              and not ((account or "broker") == "iis"
                                       or account_meta_is_iis(
                                           account_meta.get(account or "broker"))))
                          if has_cash_rows else float(run_cash or 0))
            elif has_cash_rows:
                total += sum(float(value or 0) for secid, value, kind, account in items
                             if (kind == "cash" or secid == SNAPSHOT_CASH_SECID)
                             and ((account or "broker") == "iis"
                                  or account_meta_is_iis(
                                      account_meta.get(account or "broker"))))
        result.append((ts, total))
    conn.close()
    load_contour_history.cash_start = cash_start
    return result


def load_snapshots():
    """Снимки для управления историей: id, время, стоимость, кэш."""
    conn = init_db()
    rows = conn.execute(
        "SELECT id, ts, total, cash FROM runs ORDER BY ts DESC").fetchall()
    conn.close()
    return rows


def delete_run(run_id):
    """Удаляет один ошибочный снимок и его позиции/план. Схема не меняется."""
    conn = init_db()
    cur = conn.cursor()
    exists = cur.execute("SELECT 1 FROM runs WHERE id=?", (run_id,)).fetchone()
    if exists:
        cur.execute("DELETE FROM run_plans WHERE run_id=?", (run_id,))
        cur.execute("DELETE FROM run_items WHERE run_id=?", (run_id,))
        cur.execute("DELETE FROM runs WHERE id=?", (run_id,))
        conn.commit()
    conn.close()
    return bool(exists)


def load_run_details():
    """Снимки с составом позиций: [(ts, total, {secid: qty}), ...]."""
    conn = init_db()
    runs = conn.execute("SELECT id, ts, total FROM runs ORDER BY ts").fetchall()
    details = []
    for run_id, ts, total in runs:
        items = conn.execute(
            "SELECT secid, qty FROM run_items WHERE run_id=? AND kind != 'cash'",
            (run_id,)).fetchall()
        details.append((ts, total, {secid: float(qty) for secid, qty in items}))
    conn.close()
    return details


def composition_warnings(history, flows):
    """Интервалы между снимками, где состав портфеля изменился, а записи
    о пополнении/выводе нет. Modified Dietz считает любой прирост стоимости
    без внешнего потока прибылью — покупки на новые деньги в этом случае
    «намешиваются» в доходность. Возвращает до 3 последних предупреждений."""
    details = load_run_details()
    if len(details) < 2:
        return []
    flow_dates = set()
    for f in flows or []:
        try:
            flow_dates.add(datetime.date.fromisoformat(str(f.get("date", ""))).isoformat())
        except (TypeError, ValueError):
            continue
    warnings = []
    for (ts_prev, _, prev_items), (ts_next, _, next_items) in zip(details, details[1:]):
        try:
            d_prev = datetime.datetime.fromisoformat(ts_prev).date()
            d_next = datetime.datetime.fromisoformat(ts_next).date()
        except (TypeError, ValueError):
            continue
        new_pos = [s for s in next_items if s not in prev_items and next_items[s] > 0]
        qty_changed = [s for s in next_items if s in prev_items
                       and abs(next_items[s] - prev_items[s]) > 1e-9]
        removed = [s for s in prev_items if s not in next_items]
        if not (new_pos or qty_changed or removed):
            continue
        has_flow = any(d_prev < datetime.date.fromisoformat(d) <= d_next
                       for d in flow_dates)
        if has_flow:
            continue
        parts = []
        if new_pos:
            parts.append("появились: " + ", ".join(new_pos[:5]))
        if qty_changed:
            parts.append("изменилось кол-во: " + ", ".join(qty_changed[:5]))
        if removed:
            parts.append("продано/удалено: " + ", ".join(removed[:5]))
        warnings.append(f"{d_prev:%d-%m-%Y} → {d_next:%d-%m-%Y}: " + "; ".join(parts))
    return warnings[-3:]


# ---------------------------------------------------------------------------
# Бенчмарк IMOEX и денежные потоки (данные потоков — только в портфель.json)
# ---------------------------------------------------------------------------
_IMOEX_CACHE = {}
_KEY_RATE_CACHE = {"ts": None, "value": None}


def load_key_rate(force=False):
    """Ключевая ставка ЦБ РФ с официальной таблицы cbr.ru, кэш на 12 часов.
    При сбое возвращается прежнее значение (или None) — дашборд не ломается."""
    now = datetime.datetime.now()
    cached = _KEY_RATE_CACHE
    if not force and cached["ts"] and now - cached["ts"] < datetime.timedelta(hours=12):
        return cached["value"]
    try:
        import re
        req = urllib.request.Request(
            "https://www.cbr.ru/hd_base/KeyRate/",
            headers={"User-Agent": "invest-planner/1.4"})
        with urllib.request.urlopen(req, timeout=20, context=_ssl_context()) as resp:
            page = resp.read().decode("utf-8", "replace")
        rows = re.findall(r"<td>(\d{2}\.\d{2}\.\d{4})</td>\s*<td>(\d+[,.]\d+)</td>", page)
        if rows:
            date_s, rate_s = rows[0]  # первая строка — последнее действующее значение
            cached["value"] = {
                "rate": float(rate_s.replace(",", ".")),
                "date": datetime.datetime.strptime(date_s, "%d.%m.%Y").date().isoformat()}
    except Exception:
        pass
    cached["ts"] = now
    return cached["value"]


def load_imoex(history, force=False):
    """История закрытий IMOEX; успешный кэш живёт 6 часов.

    Полное обновление (кнопка или расписание) повторно запрашивает данные,
    чтобы после закрытия торгов не оставаться на вчерашнем значении.
    """
    points = [(ts, total) for ts, total in history if total and total > 0]
    if len(points) < 2:
        return {}, None
    try:
        first = datetime.datetime.fromisoformat(points[0][0]).date()
        last = datetime.datetime.fromisoformat(points[-1][0]).date()
    except (TypeError, ValueError):
        return {}, "Некорректные даты снимков"
    key = (first, last)
    cached = _IMOEX_CACHE.get(key)
    if cached is not None and not force:
        result, error, ts = cached
        age = datetime.datetime.now() - ts
        # Сбой повторяем через 5 минут, успешный ответ — через 6 часов.
        if age < (datetime.timedelta(minutes=5) if error
                  else datetime.timedelta(hours=6)):
            return result, error

    result = {}
    start = 0
    try:
        while True:
            data = http_get_json(
                f"{ISS}/history/engines/stock/markets/index/boards/SNDX/"
                "securities/IMOEX.json",
                {"from": (first - datetime.timedelta(days=14)).isoformat(),
                 "till": last.isoformat(), "start": start, "iss.meta": "off",
                 "history.columns": "TRADEDATE,CLOSE"})
            batch = data["history"]["data"]
            for tradedate, close in batch:
                if close is not None:
                    result[tradedate] = float(close)
            if len(batch) < 100:
                break
            start += len(batch)
        _IMOEX_CACHE[key] = (result, None, datetime.datetime.now())
        return result, None
    except Exception as exc:
        error = f"IMOEX недоступен: {exc}"
        _IMOEX_CACHE[key] = ({}, error, datetime.datetime.now())
        return {}, error


def benchmark_performance(history, flows, imoex):
    """Цепная доходность Modified Dietz между снимками и IMOEX за те же даты."""
    import bisect
    points = []
    for ts, total in history:
        try:
            dt = datetime.datetime.fromisoformat(ts)
        except (TypeError, ValueError):
            continue
        if total and total > 0:
            points.append((dt, float(total)))
    points.sort(key=lambda x: x[0])
    if len(points) < 2:
        return {"ok": False, "reason": "Нужны минимум два снимка портфеля на разные даты."}

    parsed_flows = []
    for flow in flows or []:
        try:
            day = datetime.date.fromisoformat(str(flow.get("date", "")))
            amount = float(flow.get("amount", 0))
            parsed_flows.append((datetime.datetime.combine(day, datetime.time(12, 0)), amount))
        except (TypeError, ValueError):
            continue

    index_dates = sorted(imoex)
    index_values = [imoex[d] for d in index_dates]

    def index_point(dt):
        day = dt.date().isoformat()
        pos = bisect.bisect_right(index_dates, day) - 1
        return (index_dates[pos], index_values[pos]) if pos >= 0 else None

    labels = [points[0][0].strftime("%d-%m-%Y")]
    portfolio_series = [0.0]
    imoex_series = [0.0]
    portfolio_factor = imoex_factor = 1.0
    imoex_start_date = imoex_end_date = None
    used = skipped = 0

    for (start_dt, start_value), (end_dt, end_value) in zip(points, points[1:]):
        seconds = (end_dt - start_dt).total_seconds()
        point0 = index_point(start_dt)
        point1 = index_point(end_dt)
        if seconds <= 0 or not point0 or not point1:
            skipped += 1
            continue
        p0, p1 = point0[1], point1[1]
        if not p0 or not p1:
            skipped += 1
            continue
        if imoex_start_date is None:
            imoex_start_date = point0[0]
        imoex_end_date = point1[0]
        interval_flows = [(dt, amount) for dt, amount in parsed_flows
                          if start_dt < dt <= end_dt]
        net_flow = sum(amount for _, amount in interval_flows)
        weighted_flow = sum(
            amount * ((end_dt - dt).total_seconds() / seconds)
            for dt, amount in interval_flows)
        denominator = start_value + weighted_flow
        if denominator <= 0:
            skipped += 1
            continue
        # Пополнение не является доходом, вывод не является убытком.
        portfolio_return = (end_value - start_value - net_flow) / denominator
        index_return = p1 / p0 - 1
        portfolio_factor *= 1 + portfolio_return
        imoex_factor *= 1 + index_return
        portfolio_series.append((portfolio_factor - 1) * 100)
        imoex_series.append((imoex_factor - 1) * 100)
        labels.append(end_dt.strftime("%d-%m-%Y"))
        used += 1

    if not used:
        return {"ok": False, "reason": "Не удалось сопоставить снимки с торговыми днями IMOEX."}
    days = max((points[-1][0] - points[0][0]).days, 1)
    return {
        "ok": True, "labels": labels, "portfolio": portfolio_series,
        "imoex": imoex_series, "portfolio_total": (portfolio_factor - 1) * 100,
        "imoex_total": (imoex_factor - 1) * 100,
        "difference": (portfolio_factor - imoex_factor) * 100,
        "days": days, "intervals": used, "skipped": skipped,
        "flows_count": len(parsed_flows),
        "imoex_start_date": imoex_start_date, "imoex_end_date": imoex_end_date,
    }


def weighted_bond_ytm(rows):
    """Средняя YTM по полной стоимости облигаций и доля известных данных."""
    bond_value = known_value = weighted = 0.0
    for row in rows:
        q = row.get("q")
        if row.get("zero") or not q or q.get("kind") != "bond":
            continue
        value = float(row.get("value") or 0)
        bond_value += value
        try:
            ytm = float(q.get("ytm"))
        except (TypeError, ValueError):
            continue
        if value > 0:
            known_value += value
            weighted += ytm * value
    return {
        "ytm": weighted / known_value if known_value else None,
        "coverage": known_value / bond_value if bond_value else 0.0,
        "bond_value": bond_value,
        "known_value": known_value,
    }


def modified_dietz_for_history(history, flows, days=365, today=None):
    """Доходность контура через тот же Modified Dietz, без сравнения с индексом."""
    today = today or datetime.date.today()
    parsed = []
    for ts, value in history or []:
        try:
            dt = datetime.datetime.fromisoformat(ts)
        except (TypeError, ValueError):
            continue
        parsed.append((dt, value))
    parsed.sort(key=lambda item: item[0])
    cutoff = datetime.datetime.combine(today - datetime.timedelta(days=days),
                                       datetime.time.max)
    older = [item for item in parsed if item[0] <= cutoff]
    newer = [item for item in parsed if item[0] > cutoff]
    selected = ([older[-1]] if older else []) + newer
    if len(selected) < 2:
        selected = parsed
    if len(selected) < 2:
        return {"ok": False, "reason": "Нужны минимум два снимка счёта."}
    constant_index = {dt.date().isoformat(): 100.0 for dt, _ in selected}
    result = benchmark_performance(
        [(dt.isoformat(), value) for dt, value in selected], flows, constant_index)
    if result.get("ok"):
        start_day = datetime.datetime.fromisoformat(selected[0][0]).date() \
            if isinstance(selected[0][0], str) else selected[0][0].date()
        result["period_days"] = max((today - start_day).days, 1)
        result["full_period"] = result["period_days"] >= days
    return result


# ---------------------------------------------------------------------------
# HTML-дашборд
# ---------------------------------------------------------------------------
PALETTE = ["#5b8def", "#34d399", "#fbbf24", "#f472b6",
           "#a78bfa", "#38bdf8", "#fb923c", "#94a3b8"]

CSS = """
:root{color-scheme:dark}
*{box-sizing:border-box;margin:0;padding:0}
body{background:#0d1117;color:#e6edf3;font-family:-apple-system,'Segoe UI',
Roboto,'Helvetica Neue',Arial,sans-serif;padding:24px;line-height:1.45}
.wrap{max-width:1160px;margin:0 auto}
.topbar{display:flex;justify-content:space-between;align-items:flex-start;gap:16px;flex-wrap:wrap}
h1{font-size:22px;font-weight:700}
.sub{color:#8b949e;font-size:13px;margin-top:4px}
.controls{display:flex;gap:8px;align-items:center;flex-wrap:wrap}
button,select,input{background:#161b22;color:#e6edf3;border:1px solid #30363d;
border-radius:8px;padding:7px 12px;font-size:13px;font-family:inherit}
button{cursor:pointer;font-weight:600;transition:background .15s,border-color .15s}
button:hover{background:#21262d;border-color:#5b8def}
button.primary{background:#1f6feb;border-color:#1f6feb;color:#fff}
button.primary:hover{background:#388bfd}
button.danger{background:transparent;border-color:#30363d;color:#f85149;padding:4px 8px}
button.danger:hover{background:#3b181b;border-color:#f85149}
button:disabled{opacity:.5;cursor:wait}
.grid{display:grid;grid-template-columns:minmax(0,1fr);gap:16px;margin-top:20px}
.g5{grid-template-columns:repeat(5,minmax(0,1fr))}
@media(max-width:1250px){.g5{grid-template-columns:repeat(3,minmax(0,1fr))}
.g5>.card:last-child{grid-column:span 2}}
@media(max-width:860px){.g5{grid-template-columns:repeat(2,minmax(0,1fr))}
.g5>.card:last-child{grid-column:span 2}}
@media(max-width:560px){.g5{grid-template-columns:1fr}
.g5>.card:last-child{grid-column:auto}}
.g2{grid-template-columns:repeat(auto-fit,minmax(320px,1fr))}
.card{background:#161b22;border:1px solid #21262d;border-radius:14px;padding:18px;overflow-x:auto;min-width:0}
.card h2{font-size:14px;color:#8b949e;font-weight:600;text-transform:uppercase;
letter-spacing:.06em;margin-bottom:12px;display:flex;justify-content:space-between;align-items:center}
.big{font-size:30px;font-weight:800}
.muted{color:#8b949e;font-size:13px}
.up{color:#34d399}
.down{color:#f85149}
.delta{font-size:13px;font-weight:600;margin-top:4px}
table{width:100%;border-collapse:collapse;font-size:14px}
th{color:#8b949e;text-align:left;font-weight:600;font-size:12px;
text-transform:uppercase;letter-spacing:.05em;padding:8px 10px;
border-bottom:1px solid #21262d;white-space:nowrap}
td{padding:8px 10px;border-bottom:1px solid #1c2129;vertical-align:middle}
tr:last-child td{border-bottom:none}
.num{text-align:right;font-variant-numeric:tabular-nums;white-space:nowrap}
.badge{display:inline-block;font-size:11px;padding:2px 8px;border-radius:999px;
background:#21262d;color:#8b949e;margin-left:6px}
.badge.iis{background:#3b2f16;color:#fbbf24}
.bar{height:10px;border-radius:6px;background:#21262d;overflow:hidden;margin-top:6px}
.bar>i{display:block;height:100%;border-radius:6px}
.legend{display:flex;flex-direction:column;gap:8px;font-size:13px}
.legend .row{display:flex;align-items:center;gap:8px}
.dot{width:10px;height:10px;border-radius:3px;flex:none}
.chart-wrap{position:relative;min-height:80px}
.chart-wrap svg{display:block;cursor:crosshair;touch-action:none}
.chart-tooltip{position:absolute;z-index:5;pointer-events:none;display:none;
background:#0d1117f2;border:1px solid #484f58;border-radius:9px;padding:8px 10px;
font-size:12px;line-height:1.5;box-shadow:0 6px 18px #0008;white-space:nowrap}
.chart-summary{display:flex;gap:14px;flex-wrap:wrap;color:#8b949e;font-size:12px;
margin:0 0 6px}
.donut-seg{transition:stroke-width .15s,opacity .15s;cursor:pointer}
.donut-seg:hover{stroke-width:20;opacity:.88}
.plan{display:flex;flex-direction:column;gap:10px}
.step{display:flex;gap:12px;align-items:flex-start;background:#1c2129;
border:1px solid #21262d;border-radius:10px;padding:12px 14px}
.tag{flex:none;font-size:11px;font-weight:700;padding:3px 9px;border-radius:999px;
text-transform:uppercase;letter-spacing:.05em;margin-top:2px}
.cost{margin-left:auto;font-weight:700;white-space:nowrap;
font-variant-numeric:tabular-nums}
.warn{background:#2d1f16;border:1px solid #6b4a1f;border-radius:10px;
padding:10px 14px;font-size:13px;margin-top:8px}
.diag{margin-top:8px;border-top:1px solid #21262d;padding-top:7px;
color:#8b949e;font-size:12px}
.diag summary{cursor:pointer;list-style-position:inside}
.toast{position:fixed;bottom:20px;right:20px;background:#1f6feb;color:#fff;
padding:10px 16px;border-radius:10px;font-size:13px;font-weight:600;
box-shadow:0 8px 24px rgba(0,0,0,.4);display:none;z-index:99}
.inline-form{display:flex;gap:8px;flex-wrap:wrap;margin-top:14px;padding-top:14px;
border-top:1px solid #21262d;align-items:center}
.qty-input{width:72px;text-align:right;padding:4px 8px}
.sector-select{max-width:140px;padding:3px 4px;font-size:12px}
.avg-input{width:86px;text-align:right;padding:4px 8px}
.amount-input{width:120px;text-align:right;font-size:16px;font-weight:700;padding:5px 8px}
.coupon-stats{display:flex;gap:24px;flex-wrap:wrap;margin-bottom:14px;padding-bottom:12px;
border-bottom:1px solid #21262d}
ul.rem{list-style:none;display:flex;flex-direction:column;gap:8px;font-size:14px}
ul.rem li:before{content:"• ";color:#5b8def;font-weight:700}
.footer{color:#6e7681;font-size:12px;margin-top:24px;text-align:center}
.bond-planning{margin-top:28px;overflow:clip;min-width:0}
.bond-section-head{max-width:800px;padding:0 2px}
.bond-section-head h2{font-size:21px;line-height:1.25;letter-spacing:-.01em}
.bond-section-head p{color:#8b949e;font-size:14px;line-height:1.6;margin-top:7px}
.bond-section-head b{color:#c9d1d9;font-weight:600}
.bond-card{margin-top:16px}
.analysis-metrics{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:20px;
margin-bottom:16px}
.analysis-metric{border-top:1px solid #30363d;padding-top:11px;min-width:0}
.analysis-value{font-size:23px;font-weight:750;line-height:1.25;margin:4px 0;
font-variant-numeric:tabular-nums;overflow-wrap:anywhere}
.maturity-row+.maturity-row{margin-top:17px}
.maturity-label{display:flex;justify-content:space-between;align-items:baseline;gap:12px;
font-size:14px}
.maturity-row>.muted{font-size:12px;margin-top:5px}
.info-note{background:#111a2b;border:1px solid #1a2540;border-radius:10px;
padding:11px 14px;font-size:13px;line-height:1.55;margin-top:14px}
.help-details{margin-top:13px;border-top:1px solid #21262d;padding-top:8px}
.help-details>summary,.month-details>summary{cursor:pointer;list-style-position:inside;
color:#8b949e;font-size:13px;padding:4px 0}
.help-details>summary:hover,.month-details>summary:hover{color:#e6edf3}
.help-details[open]>summary{color:#c9d1d9;margin-bottom:7px}
.help-copy{max-width:78ch;color:#c9d1d9;font-size:14px;line-height:1.65;padding:3px 0 5px}
.help-copy p+p{margin-top:10px}
.table-scroll{max-width:100%;overflow-x:auto;margin-top:14px;scrollbar-width:thin}
.scroll-hint{display:none;margin-top:12px;font-size:12px}
.cashflow-table{min-width:650px}
.scenario-table{min-width:550px}
.month-details{min-width:150px}
.month-details>summary{color:#5b8def;padding:0}
.event-list{list-style:none;min-width:430px;margin:9px 0 10px;font-size:13px}
.event-list li{display:flex;justify-content:space-between;align-items:flex-start;gap:18px;
padding:7px 0;border-top:1px solid #21262d}
.event-list li>span{min-width:0}
.event-list li>b{flex:none}
button:focus-visible,select:focus-visible,input:focus-visible,summary:focus-visible{
outline:2px solid #5b8def;outline-offset:3px}
@media(max-width:700px){.analysis-metrics{grid-template-columns:1fr;gap:0}
.analysis-metric{padding:10px 0}.analysis-metric:first-child{border-top:none;padding-top:0}
.analysis-value{font-size:21px}.bond-card{padding:16px}.maturity-label{align-items:flex-start;
flex-wrap:wrap}.bond-section-head h2{font-size:20px}.event-list li{gap:12px}
.scroll-hint{display:block}}
@media(prefers-reduced-motion:reduce){*{scroll-behavior:auto!important;transition:none!important}}

/* Меню-разделы и мультисчетовый контур */
html{background:#0d1117;scroll-behavior:smooth}
body{padding:0;min-width:320px}
[hidden]{display:none!important}
a{color:#8db4ff;text-decoration:none}
a:focus-visible{outline:2px solid #5b8def;outline-offset:3px}
.skip-link{position:fixed;left:16px;top:-70px;z-index:120;padding:10px 14px;background:#1f6feb;color:#fff;border-radius:8px}
.skip-link:focus{top:12px}
.section-nav{position:fixed;inset:0 auto 0 0;z-index:50;width:232px;padding:24px 14px;
background:#10151c;border-right:1px solid #21262d;display:flex;flex-direction:column}
.brand{padding:0 10px 24px;display:flex;flex-direction:column}
.brand strong{font-size:18px}.brand span{color:#8b949e;font-size:12px;margin-top:3px}
.nav-links{display:flex;flex-direction:column;gap:5px;min-width:0}
.nav-links a{display:flex;align-items:center;min-height:44px;padding:10px 12px;border:1px solid transparent;
border-radius:10px;color:#9aa7b5;font-size:13px;font-weight:600;white-space:nowrap}
.nav-links a:hover{background:#171e28;color:#e6edf3}
.nav-links a.active{background:#1a2940;border-color:#294365;color:#edf4ff}
.nav-note{margin-top:auto;padding:12px 10px;color:#6e7681;font-size:11px;line-height:1.6}
.wrap{max-width:none;margin-left:232px;padding:24px;min-width:0}
.topbar,.page,.footer{max-width:1240px;margin-left:auto;margin-right:auto}
.topbar{align-items:center;min-height:68px;border-bottom:1px solid #21262d;padding-bottom:16px}
.page{padding-top:22px;min-width:0}
.page-intro{display:flex;justify-content:space-between;align-items:flex-start;gap:16px;margin-bottom:16px}
.page-intro h2{font-size:23px;line-height:1.25;letter-spacing:-.02em}
.page-intro p{margin-top:5px}.page-intro label{display:flex;gap:8px;align-items:center;white-space:nowrap}
.grid.g3{grid-template-columns:repeat(3,minmax(0,1fr))}
.grid.g4{grid-template-columns:repeat(4,minmax(0,1fr))}
.g2{grid-template-columns:repeat(2,minmax(0,1fr))}
.page>.card,.page>.grid,.page>.bond-planning,.page>.info-note,.page>.settings-block{margin-top:16px}
.card{overflow:hidden;min-width:0}
.card p{line-height:1.55}.card .muted{line-height:1.55}
.hero-card{padding:28px;border:1px solid #273648;border-radius:16px;background:radial-gradient(circle at 92% 0%,#1c325052,transparent 46%),linear-gradient(120deg,#151e29,#141a23)}
.hero-value{font-size:42px;font-weight:780;letter-spacing:-.04em;margin:7px 0;font-variant-numeric:tabular-nums}
.account-card{display:block;color:#e6edf3;border-top:2px solid #5b8def}
.account-card.iis-accent{border-top-color:#fbbf24}.account-card:hover{border-color:#8db4ff}
.account-card .muted{margin-top:8px}.metric .big{font-size:25px;margin:7px 0}.metric h2{margin-bottom:7px}
.allocation{display:flex;gap:20px;align-items:center;flex-wrap:wrap}
.positions-main{min-width:1050px}.iis-table{min-width:900px}
.table-scroll{margin-top:12px;max-width:100%;overflow-x:auto}
.iis-summary{margin-top:12px}.accent{border-color:#665326}
.analytics-grid{align-items:stretch}.analytic-card h2{min-height:34px}.analytic-card .muted{margin-top:10px}
.subtabs{display:flex;gap:5px;max-width:100%;padding:4px;border:1px solid #30363d;border-radius:11px;
background:#111720;overflow-x:auto;scrollbar-width:thin}
.subtabs button{flex:none;border:0;background:transparent;color:#8b949e;white-space:nowrap}
.subtabs button.active{background:#25364d;color:#e6edf3}
.iis-panel>.card,.iis-panel>.grid{margin-top:14px}.iis-tabs{margin-bottom:12px}
.cashflow-chart{display:grid;grid-template-columns:repeat(12,minmax(0,1fr));gap:7px;margin-top:18px;min-width:0}
.cashflow-bar{min-width:0;text-align:center}.cashflow-bar>div{height:130px;display:flex;align-items:flex-end;
border-bottom:1px solid #30363d;background:repeating-linear-gradient(to bottom,transparent 0,transparent 42px,#21262d33 43px)}
.cashflow-bar i{display:block;width:100%;min-height:0;background:linear-gradient(to top,#326fca,#6b97f0);border-radius:4px 4px 0 0}
.cashflow-bar span{display:block;color:#8b949e;font-size:10px;margin-top:6px}.cashflow-bar b{display:block;color:#c9d1d9;font-size:9px;margin-top:3px;overflow-wrap:anywhere}
.settings-block>summary{cursor:pointer;list-style-position:inside}.settings-block>.card{margin-top:14px}
.inline-form input{min-width:0}.inline-form #addQuery,.inline-form #addNote{flex:1;min-width:140px}
.broker-accounts{border:1px solid #30363d;border-radius:10px;margin-top:12px;padding:10px 12px;display:grid;gap:8px}
.broker-accounts legend{color:#8b949e;font-size:12px;padding:0 5px}.broker-account{display:flex;gap:9px;align-items:flex-start;cursor:pointer}
.broker-account input{margin-top:4px;flex:none}.broker-account span{display:flex;flex-direction:column;gap:2px}
.broker-account small{color:#8b949e;font-size:11px}.sync-payments{display:flex;gap:8px;align-items:center;margin-top:11px;color:#c9d1d9;font-size:12px}
#amountInput{max-width:160px;margin:8px 0}#cashInput{width:110px}#feeInput{width:85px}

@media(max-width:1180px){.grid.g4{grid-template-columns:repeat(2,minmax(0,1fr))}
.grid.g3{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media(max-width:900px){.section-nav{position:sticky;top:0;width:100%;padding:7px 10px;border-right:0;
border-bottom:1px solid #30363d}.brand,.nav-note{display:none}.nav-links{flex-direction:row;overflow-x:auto;
scrollbar-width:thin;padding:1px}.nav-links a{min-height:36px;padding:7px 10px;font-size:12px;flex:none}
.wrap{margin-left:0;padding:18px}.topbar{min-height:60px}.g2{grid-template-columns:minmax(0,1fr)}}
@media(max-width:700px){.grid.g3,.grid.g4{grid-template-columns:minmax(0,1fr)}.wrap{padding:13px}
.topbar{align-items:flex-start;gap:10px}.topbar h1{font-size:19px}.topbar .sub{font-size:11px}.controls{justify-content:flex-end}
.controls button{font-size:11px;padding:7px 9px}.controls select{max-width:105px;font-size:11px}.page{padding-top:17px}
.page-intro{flex-wrap:wrap;gap:10px}.page-intro h2{font-size:21px}.page-intro label{white-space:normal}
.card{padding:15px}.hero-card{padding:21px}.hero-value{font-size:33px}.cashflow-chart{gap:4px}
.cashflow-bar>div{height:110px}.cashflow-bar b{font-size:8px}.cashflow-bar span{font-size:9px}
.inline-form{align-items:stretch}.inline-form input,.inline-form select{max-width:100%}.analysis-value{font-size:22px}}
@media(max-width:420px){.topbar{flex-wrap:wrap}.controls{width:100%;justify-content:flex-start}.controls select{max-width:none}
.hero-value{font-size:30px}.account-card .big{font-size:25px}.iis-tabs button{font-size:11px;padding:7px 9px}}
"""

TAG_COLORS = {"Подушка": "#34d399", "Лестница": "#5b8def", "Акции": "#a78bfa",
              "Облигации": "#5b8def", "Профиль": "#94a3b8", "Лимиты": "#f85149",
              "ИИС": "#fbbf24", "ИИС-1": "#fbbf24", "ИИС-2": "#fbbf24",
              "ИИС-3": "#fbbf24", "Остаток": "#94a3b8"}


def donut_svg(items, size=180):
    total = sum(v for _, v in items) or 1
    parts, off = [], 0.0
    for i, (label, val) in enumerate(items):
        pct = val / total * 100
        if pct <= 0:
            continue
        parts.append(
            f'<circle class="donut-seg" r="45" cx="60" cy="60" fill="none" pathLength="100" '
            f'stroke="{PALETTE[i % len(PALETTE)]}" stroke-width="16" '
            f'stroke-dasharray="{pct:.3f} 100" stroke-dashoffset="{-off:.3f}" '
            f'transform="rotate(-90 60 60)">'
            f'<title>{html_mod.escape(label)} — {fmt(val)} ₽ ({pct:.1f}%)</title></circle>')
        off += pct
    return (f'<svg viewBox="0 0 120 120" width="{size}" height="{size}">'
            f'<circle r="45" cx="60" cy="60" fill="none" stroke="#21262d" '
            f'stroke-width="16"/>{"".join(parts)}</svg>')


def line_svg(points, width=640, height=170):
    if len(points) < 2:
        return ('<p class="muted">График истории появится после второго '
                'снимка в базе.</p>')
    vals = [v for _, v in points]
    lo, hi = min(vals), max(vals)
    span = (hi - lo) or 1
    pad = 40
    n = len(points)

    def xy(i, v):
        x = pad + i * (width - 2 * pad) / max(n - 1, 1)
        y = height - pad + 12 - (v - lo) / span * (height - 2 * pad)
        return x, y

    grid = []
    for k in range(4):
        v = lo + span * k / 3
        y = height - pad + 12 - (v - lo) / span * (height - 2 * pad)
        grid.append(
            f'<line x1="{pad}" x2="{width - 8}" y1="{y:.1f}" y2="{y:.1f}" '
            f'stroke="#21262d" stroke-dasharray="3 4"/>'
            f'<text x="2" y="{y + 3:.1f}" fill="#6e7681" font-size="9">'
            f'{v / 1000:,.0f}k</text>')

    data = []
    for i, (label, v) in enumerate(points):
        x, y = xy(i, v)
        delta = v - vals[i - 1] if i else 0.0
        delta_pct = delta / vals[i - 1] * 100 if i and vals[i - 1] else None
        data.append({"x": round(x, 2), "y": round(y, 2), "label": label,
                     "value": round(v, 2), "delta": round(delta, 2),
                     "deltaPct": delta_pct})
    pts = " ".join(f"{p['x']:.1f},{p['y']:.1f}" for p in data)
    dots = "".join(
        f'<circle cx="{p["x"]:.1f}" cy="{p["y"]:.1f}" r="3.4" fill="#5b8def"/>'
        for p in data)
    total_delta = vals[-1] - vals[0]
    total_pct = total_delta / vals[0] * 100 if vals[0] else 0.0
    def short_label(label):
        if len(label) >= 10 and label[4] == "-" and label[7] == "-":
            return f"{label[8:10]}.{label[5:7]}"
        return label
    first_label = short_label(points[0][0])
    last_label = short_label(points[-1][0])
    chart_json = html_mod.escape(json.dumps(data, ensure_ascii=False), quote=True)
    return (
        f'<div class="chart-wrap interactive-chart" data-kind="history" '
        f'data-chart="{chart_json}" data-width="{width}" data-height="{height}">'
        f'<div class="chart-summary"><span>За период: <b>{total_delta:+,.0f} ₽ '
        f'({total_pct:+.1f}%)</b></span><span>Мин: {fmt(lo)} ₽</span>'
        f'<span>Макс: {fmt(hi)} ₽</span><span>Наведите курсор на график</span></div>'
        f'<svg viewBox="0 0 {width} {height}" width="100%" '
        f'style="max-width:{width}px">{"".join(grid)}'
        f'<polyline points="{pts}" fill="none" stroke="#5b8def" '
        f'stroke-width="2.4" stroke-linejoin="round"/>{dots}'
        f'<line class="chart-hover-line" x1="0" x2="0" y1="8" y2="{height - 18}" '
        f'stroke="#8b949e" stroke-dasharray="3 3" style="display:none"/>'
        f'<circle class="chart-hover-dot" cx="0" cy="0" r="5" fill="none" '
        f'stroke="#e6edf3" stroke-width="2" style="display:none"/>'
        f'<text x="{pad}" y="{height - 2}" fill="#6e7681" font-size="10">'
        f'{html_mod.escape(first_label)}</text>'
        f'<text x="{width - 8}" y="{height - 2}" fill="#6e7681" '
        f'font-size="10" text-anchor="end">{html_mod.escape(last_label)}</text></svg>'
        f'<div class="chart-tooltip"></div></div>')


def benchmark_svg(result, width=760, height=220):
    """Два графика доходности с общей интерактивной точкой по дате."""
    p_vals = result["portfolio"]
    b_vals = result["imoex"]
    vals = p_vals + b_vals + [0.0]
    lo, hi = min(vals), max(vals)
    if hi - lo < 1:
        hi, lo = hi + 0.5, lo - 0.5
    span = hi - lo
    pad = 48
    n = len(p_vals)

    def xy(i, value):
        x = pad + i * (width - 2 * pad) / max(n - 1, 1)
        y = height - pad - (value - lo) / span * (height - 2 * pad)
        return x, y

    grid = []
    for k in range(5):
        value = lo + span * k / 4
        y = xy(0, value)[1]
        grid.append(
            f'<line x1="{pad}" x2="{width - 8}" y1="{y:.1f}" y2="{y:.1f}" '
            f'stroke="#21262d" stroke-dasharray="3 4"/>'
            f'<text x="2" y="{y + 3:.1f}" fill="#6e7681" font-size="9">'
            f'{value:+.1f}%</text>')

    def line(values, color):
        pts = " ".join(f"{xy(i, v)[0]:.1f},{xy(i, v)[1]:.1f}"
                       for i, v in enumerate(values))
        x, y = xy(len(values) - 1, values[-1])
        return (f'<polyline points="{pts}" fill="none" stroke="{color}" '
                f'stroke-width="2.5" stroke-linejoin="round"/>'
                f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4" fill="{color}"/>')

    data = []
    for i, label in enumerate(result["labels"]):
        x, yp = xy(i, p_vals[i])
        _, yb = xy(i, b_vals[i])
        data.append({"x": round(x, 2), "yp": round(yp, 2), "yb": round(yb, 2),
                     "label": label, "p": round(p_vals[i], 4),
                     "b": round(b_vals[i], 4)})
    chart_json = html_mod.escape(json.dumps(data, ensure_ascii=False), quote=True)
    return (
        f'<div class="chart-wrap interactive-chart" data-kind="benchmark" '
        f'data-chart="{chart_json}" data-width="{width}" data-height="{height}">'
        f'<div class="chart-summary"><span>Наведите курсор: дата, портфель, '
        f'IMOEX и разница появятся в подсказке</span></div>'
        f'<svg viewBox="0 0 {width} {height}" width="100%" '
        f'style="max-width:{width}px">{"".join(grid)}'
        f'{line(p_vals, "#5b8def")}{line(b_vals, "#fbbf24")}'
        f'<line class="chart-hover-line" x1="0" x2="0" y1="8" y2="{height - 18}" '
        f'stroke="#8b949e" stroke-dasharray="3 3" style="display:none"/>'
        f'<circle class="chart-hover-p" cx="0" cy="0" r="5" fill="#161b22" '
        f'stroke="#5b8def" stroke-width="2.5" style="display:none"/>'
        f'<circle class="chart-hover-b" cx="0" cy="0" r="5" fill="#161b22" '
        f'stroke="#fbbf24" stroke-width="2.5" style="display:none"/>'
        f'<text x="{pad}" y="{height - 5}" fill="#6e7681" font-size="10">'
        f'{html_mod.escape(str(result["labels"][0]))}</text>'
        f'<text x="{width - 8}" y="{height - 5}" fill="#6e7681" font-size="10" '
        f'text-anchor="end">{html_mod.escape(str(result["labels"][-1]))}</text></svg>'
        f'<div class="chart-tooltip"></div></div>')


def build_benchmark_section(history, profile, imoex, imoex_error=None, key_rate=None):
    result = benchmark_performance(history, profile["flows"], imoex)
    if result.get("ok"):
        p = result["portfolio_total"]
        b = result["imoex_total"]
        diff = result["difference"]
        p_cls = "up" if p >= 0 else "down"
        b_cls = "up" if b >= 0 else "down"
        d_cls = "up" if diff >= 0 else "down"
        chart = benchmark_svg(result)
        key_rate_metric = ""
        if key_rate:
            annual = key_rate["rate"]
            if result["days"] < 30:
                # За несколько дней сотые доли процента только создают
                # ложную точность и путают пользователя.
                key_rate_metric = (
                    f'<div><div class="muted">Ключевая ставка ЦБ</div>'
                    f'<div style="font-size:24px;font-weight:700;color:#fbbf24">'
                    f'{annual:.2f}% годовых</div>'
                    f'<div class="muted">За {result["days"]} дн. ориентир не считаем: '
                    f'период слишком короткий для выводов</div></div>')
            else:
                # Эквивалент годовой ставки за срок с учётом сложного процента.
                kr_period = ((1 + annual / 100) ** (result["days"] / 365) - 1) * 100
                key_rate_metric = (
                    f'<div><div class="muted">Ориентир вклада за {result["days"]} дн.</div>'
                    f'<div style="font-size:24px;font-weight:700;color:#fbbf24">≈ {kr_period:+.2f}%</div>'
                    f'<div class="muted">Если бы ставка {annual:.2f}% годовых сохранялась '
                    f'весь период. Это ориентир, а не фактический доход</div></div>')
        imoex_dates = ""
        if result.get("imoex_start_date") and result.get("imoex_end_date"):
            def short_date(value):
                return date_ru(value)
            imoex_dates = (f'<div class="muted">закрытия {short_date(result["imoex_start_date"])}'
                           f' → {short_date(result["imoex_end_date"])}</div>')
        metrics = (
            '<div class="coupon-stats">'
            f'<div><div class="muted">Портфель за {result["days"]} дн.</div>'
            f'<div class="{p_cls}" style="font-size:24px;font-weight:700">{p:+.2f}%</div></div>'
            f'<div><div class="muted">IMOEX за тот же период</div>'
            f'<div class="{b_cls}" style="font-size:24px;font-weight:700">{b:+.2f}%</div>'
            f'{imoex_dates}</div>'
            f'<div><div class="muted">Разница</div>'
            f'<div class="{d_cls}" style="font-size:24px;font-weight:700">{diff:+.2f} п.п.</div></div>'
            + key_rate_metric +
            '</div>'
            '<div class="legend" style="margin-bottom:10px">'
            '<div class="row"><span class="dot" style="background:#5b8def"></span>Портфель</div>'
            '<div class="row"><span class="dot" style="background:#fbbf24"></span>IMOEX</div></div>')
        method_note = (f'Расчёт Modified Dietz по {result["intervals"]} интервалам между снимками. '
                       'IMOEX — ценовой индекс, без дивидендов. Пополнения и выводы '
                       'исключены из прибыли; покупки внутри портфеля указывать не нужно. '
                       'На коротких интервалах снимки могут опираться на одни и те же '
                       'биржевые закрытия, поэтому результат зашумлён — выводы делайте '
                       'по истории от нескольких недель.')
    else:
        chart = ""
        metrics = f'<div class="warn">{html_mod.escape(result.get("reason", "Нет данных"))}</div>'
        method_note = ("Сохраняйте снимки регулярно. Для честного сравнения укажите пополнения "
                       "и выводы ниже; сделки внутри портфеля записывать не нужно.")
    # Полезная, но второстепенная диагностика — не занимает основной график.
    comp_warn = composition_warnings(history, profile["flows"])
    if comp_warn:
        metrics += ('<details class="diag"><summary>Диагностика расчёта: '
                    f'изменения состава ({len(comp_warn)})</summary>'
                    '<div class="muted" style="margin-top:6px">Между снимками менялся '
                    'состав без пополнения/вывода; такие изменения входят в доходность. '
                    'Если это перевод бумаг или синхронизация, доходность на участке '
                    'может быть искажена.</div><div style="margin-top:5px">'
                    + "<br>".join(html_mod.escape(w) for w in comp_warn)
                    + "</div></details>")
    if imoex_error:
        metrics += f'<div class="warn">{html_mod.escape(imoex_error)}</div>'

    flows = profile["flows"]
    flow_rows = []
    for idx in range(max(0, len(flows) - 8), len(flows)):
        flow = flows[idx]
        try:
            amount = float(flow.get("amount", 0))
        except (TypeError, ValueError):
            amount = 0.0
        cls = "up" if amount >= 0 else "down"
        sign = "+" if amount >= 0 else "−"
        note = html_mod.escape(str(flow.get("note") or ""))
        flow_rows.append(
            f'<tr><td>{html_mod.escape(date_ru(flow.get("date", "")))}</td>'
            f'<td class="num {cls}">{sign}{fmt(abs(amount))} ₽</td><td class="muted">{note}</td>'
            f'<td class="num server-only"><button class="danger" '
            f'onclick="deleteFlow({flow.get("_pf_index", idx)})">✕</button></td></tr>')
    flows_table = ""
    if flow_rows:
        flows_table = ('<table><tr><th>Дата</th><th class="num">Сумма</th><th>Комментарий</th>'
                       '<th class="server-only"></th></tr>' + "".join(flow_rows) + '</table>')

    today_s = date_ru(datetime.date.today())
    return (
        '<div class="card"><h2>Портфель vs IMOEX</h2>'
        + metrics + chart
        + f'<div class="muted" style="margin-top:8px">{method_note}</div>'
        + '<form class="inline-form server-only" onsubmit="addFlow(event)">'
        + f'<input id="flowDate" type="text" value="{today_s}" required '
          'placeholder="ДД-ММ-ГГГГ" pattern="[0-9]{2}-[0-9]{2}-[0-9]{4}" '
          'title="ДД-ММ-ГГГГ" style="width:112px">'
        + '<input id="flowAmount" type="number" step="any" required '
          'placeholder="+ пополнение / − вывод" style="width:190px">'
        + '<input id="flowNote" placeholder="Комментарий" style="flex:1;min-width:120px">'
        + '<button type="submit">+ Добавить поток</button></form>'
        + flows_table + '</div>')


def build_profile_card(profile, schedule=None, last_snapshot=None,
                       last_refresh=None):
    mode = profile["plan_mode"]
    risk = profile["risk_profile"]
    mode_options = "".join(
        f'<option value="{value}"{" selected" if value == mode else ""}>{label}</option>'
        for value, label in (("generic", "Общий план без конкретных бумаг"),
                             ("personal", "Пример: лестница + SBER/MOEX/X5")))
    risk_options = "".join(
        f'<option value="{value}"{" selected" if value == risk else ""}>{label}</option>'
        for value, label in (("conservative", "Консервативный"),
                             ("balanced", "Сбалансированный"),
                             ("growth", "Рост")))
    t = profile["targets"]

    schedule = schedule or {"snapshot": "daily", "refresh_h": 0}
    snap_options = "".join(
        f'<option value="{v}"{" selected" if v == schedule["snapshot"] else ""}>'
        f'Снимки: {lbl}</option>'
        for v, lbl in SNAPSHOT_LABELS.items())
    ref_options = "".join(
        f'<option value="{v}"{" selected" if v == schedule["refresh_h"] else ""}>'
        f'Цены: {lbl}</option>'
        for v, lbl in REFRESH_LABELS.items())
    snap_status = datetime_ru(last_snapshot) if last_snapshot else "—"
    ref_status = datetime_ru(last_refresh) if last_refresh else "—"

    return (
        '<div class="card"><h2>Профиль и стратегия</h2>'
        f'<div class="muted">Ориентир: акции {t["stock"]:.0%} · облигации {t["bond"]:.0%} · '
        f'денежный рынок/кэш {t["cash"]:.0%}. Это модельные пропорции, не обещание доходности.</div>'
        '<div class="inline-form server-only">'
        f'<select id="planMode" title="Тип плана">{mode_options}</select>'
        f'<select id="riskProfile" title="Риск-профиль">{risk_options}</select>'
        f'<input id="cushionTarget" class="qty-input" type="number" min="0" '
        f'value="{profile["cushion_target"]:.0f}" title="Цель резерва, ₽">'
        f'<input id="maxIssuer" class="qty-input" type="number" min="1" max="100" '
        f'value="{profile["max_issuer_weight"] * 100:.0f}" title="Лимит эмитента, %">'
        f'<input id="maxSector" class="qty-input" type="number" min="1" max="100" '
        f'value="{profile["max_sector_weight"] * 100:.0f}" title="Лимит сектора, %">'
        '<button onclick="saveProfile()">Сохранить</button></div>'
        '<div class="muted" style="margin-top:6px">Поля слева направо: тип плана · '
        'риск-профиль · <b>цель резерва, ₽</b> · <b>лимит эмитента, %</b> · '
        '<b>лимит сектора, %</b> → «Сохранить».</div>'
        '<details style="margin-top:8px"><summary style="cursor:pointer;color:#8b949e">'
        'Как пользоваться карточкой</summary>'
        '<ul class="rem" style="margin-top:6px">'
        '<li><b>Тип плана.</b> «Общий» — советы по классам активов без названий бумаг '
        '(докупить облигаций / не добавлять нефтегаз); «Пример: лестница» — конкретные '
        'бумаги: лестница облигаций и ротация SBER/MOEX/X5.</li>'
        '<li><b>Риск-профиль</b> — целевая структура портфеля (акции/облигации/кэш): '
        'консервативный 25/55/20, сбалансированный 40/40/20, рост 60/25/15. '
        'План направляет новые деньги в классы, которых не хватает до цели.</li>'
        '<li><b>Цель резерва, ₽</b> — сколько держать в подушке (LQDT + свободный кэш). '
        'Пока подушка меньше цели, новые деньги идут в неё первыми.</li>'
        '<li><b>Лимит эмитента, %</b> — максимальная доля одной компании/заёмщика '
        'в портфеле (Минфин/ОФЗ не лимитируются). Превышение → совет не докупать.</li>'
        '<li><b>Лимит сектора, %</b> — то же для отрасли (например, нефтегаз).</li>'
        '<li>После изменений нажмите «Сохранить» — план и рекомендации пересчитаются.</li>'
        '</ul></details>'
        '<div class="server-only" style="margin-top:12px;border-top:1px solid #30363d;'
        'padding-top:10px"><b style="font-size:13px">Автоматика</b> '
        '<span class="muted">(работает, пока запущен скрипт; после сна/гибернации ПК '
        'просроченная задача выполнится при пробуждении)</span>'
        '<div class="inline-form" style="margin-top:6px">'
        f'<select id="snapSelect" title="Автоснимок портфеля в БД">{snap_options}</select>'
        f'<select id="refSelect" title="Автообновление котировок">{ref_options}</select>'
        '<button onclick="saveSchedule()">Сохранить</button></div>'
        f'<div class="muted" style="margin-top:6px">Последний снимок: {snap_status} · '
        f'цены обновлены: {ref_status}. Снимки нужны для истории и сравнения с IMOEX.</div>'
        '</div></div>')


def build_reminders(rows, today, iis_cfg=None):
    rem = []
    if any("ЕвроТранс" in (r["pos"].get("note") or "") and not r.get("zero")
           for r in rows):
        rem.append("ЕвроТранс в портфеле: продажа до конца года фиксирует "
                   "убыток для сальдирования налогов" +
                   (" — самое время." if today.month == 12
                    else " (вернуться к этому в декабре)."))
    try:
        iis_type = int((iis_cfg or {}).get("type", 0))
    except (TypeError, ValueError):
        iis_type = 0
    if today.month in IIS_MONTHS and iis_type:
        label = {1: "ИИС-1", 2: "ИИС-2", 3: "ИИС-3"}.get(iis_type, "ИИС")
        rem.append(f"Запланированный месяц взноса на {label}. Условия вычета "
                   "и минимальный срок проверьте в карточке ИИС.")
    rem.append("Купоны и дивиденды не тратить: добавлять к следующей покупке.")
    rem.append("Заявки — лимитные, цены перед сделкой сверить в терминале.")
    rem.append("Это калькулятор дисциплины, а не индивидуальная "
               "инвестрекомендация.")
    return rem


CLIENT_JS = """
const isServer = location.protocol.startsWith('http');
let autoTimer = null;
let busy = false;
let activeSection = 'overview';
const sectionTitles = {
  overview: 'Обзор', portfolio: 'Основной портфель', iis: 'ИИС',
  goals: 'План и цели', payments: 'Выплаты и лестница', history: 'История и настройки'
};

function showSection(id, updateHash=true, scroll=true) {
  const sectionId = sectionTitles[id] ? id : 'overview';
  activeSection = sectionId;
  document.querySelectorAll('.page').forEach(page => { page.hidden = page.id !== `page-${sectionId}`; });
  document.querySelectorAll('[data-section]').forEach(link => {
    const active = link.dataset.section === sectionId;
    link.classList.toggle('active', active);
    if (active) link.setAttribute('aria-current', 'page');
    else link.removeAttribute('aria-current');
  });
  const title = document.getElementById('sectionTitle');
  if (title) title.textContent = sectionTitles[sectionId];
  document.title = `${sectionTitles[sectionId]} — Инвест-дашборд`;
  localStorage.setItem('invest_section', sectionId);
  if (updateHash && location.hash !== `#${sectionId}`) history.replaceState(null, '', `#${sectionId}`);
  if (scroll) window.scrollTo(0, 0);
}

function selectIISGroup(key, store=true) {
  const panels = Array.from(document.querySelectorAll('[data-iis-panel]'));
  if (!panels.length) return;
  const valid = panels.some(panel => panel.dataset.iisPanel === key) ? key : 'all';
  panels.forEach(panel => { panel.hidden = panel.dataset.iisPanel !== valid; });
  document.querySelectorAll('[data-iis-group]').forEach(button => {
    button.classList.toggle('active', button.dataset.iisGroup === valid);
  });
  if (store) localStorage.setItem('invest_iis_group', valid);
}

function saveIISPeriod(value) {
  apiCall('/api/portfolio', {action: 'iis_period', days: parseInt(value, 10)});
}

function toast(msg, isErr=false) {
  const el = document.getElementById('toast');
  el.textContent = msg;
  el.style.background = isErr ? '#da3633' : '#1f6feb';
  el.style.display = 'block';
  setTimeout(() => { el.style.display = 'none'; }, 3000);
}

async function syncDom() {
  const res = await fetch('/?_=' + Date.now());
  const text = await res.text();
  const doc = new DOMParser().parseFromString(text, 'text/html');
  const nextApp = doc.getElementById('app');
  if (nextApp) {
    document.getElementById('app').innerHTML = nextApp.innerHTML;
    initInteractiveCharts();
    showSection(activeSection, false, false);
    selectIISGroup(localStorage.getItem('invest_iis_group') || 'all', false);
    const sel = document.getElementById('autoSelect');
    if (sel) sel.value = localStorage.getItem('invest_autorefresh') || '0';
  }
}

async function apiCall(url, payload={}, silent=false) {
  if (!isServer) {
    toast('Запустите скрипт без --no-server для интерактивного режима', true);
    return;
  }
  if (busy) return;
  busy = true;
  try {
    const res = await fetch(url, {
      method: 'POST',
      headers: {'Content-Type': 'application/json'},
      body: JSON.stringify(payload)
    });
    const data = await res.json();
    if (!res.ok) throw new Error(data.error || 'Ошибка сервера');
    if (data.reload) await syncDom();
    if (data.message && !silent) toast(data.message);
  } catch (e) {
    toast(e.message, true);
  } finally {
    busy = false;
  }
}

function refreshQuotes(btn) {
  if (btn) { btn.disabled = true; btn.textContent = 'Обновление...'; }
  apiCall('/api/refresh');
}

function saveSnapshot(btn) {
  if (btn) btn.disabled = true;
  apiCall('/api/snapshot');
}

function deleteSnapshot(id) {
  if (!confirm('Удалить этот снимок из истории? Текущий портфель не изменится.')) return;
  apiCall('/api/portfolio', {action: 'snapshot_delete', run_id: id});
}

function updateAmount() {
  const val = parseFloat(document.getElementById('amountInput').value);
  if (isNaN(val) || val < 0) return toast('Некорректная сумма', true);
  apiCall('/api/amount', {amount: val});
}

function updateCash() {
  const val = parseFloat(document.getElementById('cashInput').value);
  if (isNaN(val) || val < 0) return toast('Некорректная сумма', true);
  apiCall('/api/portfolio', {action: 'cash', cash_rub: val});
}

function updateCashVal(inputEl) {
  const val = parseFloat(inputEl.value);
  if (isNaN(val) || val < 0) return toast('Некорректная сумма', true);
  apiCall('/api/portfolio', {action: 'cash', cash_rub: val});
}

function updateFee() {
  const val = parseFloat(document.getElementById('feeInput').value);
  if (isNaN(val) || val < 0 || val > 10) return toast('Комиссия должна быть от 0 до 10%', true);
  apiCall('/api/portfolio', {action: 'fee', broker_fee_pct: val});
}

function updateQty(idx, inputEl) {
  const qty = parseFloat(inputEl.value);
  if (isNaN(qty) || qty < 0) return toast('Некорректное количество', true);
  apiCall('/api/portfolio', {action: 'update', idx, qty});
}

function updateAvgPrice(idx, inputEl) {
  const raw = inputEl.value.trim();
  const avg = raw === '' ? null : parseFloat(raw);
  if (avg !== null && (isNaN(avg) || avg < 0)) return toast('Некорректная средняя цена', true);
  apiCall('/api/portfolio', {action: 'update_avg', idx, avg_price: avg});
}

function deletePos(idx, btn) {
  const name = (btn && btn.dataset && btn.dataset.name) || '';
  if (!confirm(`Удалить позицию «${name}» из портфеля?`)) return;
  apiCall('/api/portfolio', {action: 'delete', idx});
}

function saveIIS() {
  const t = parseInt(document.getElementById('iisType').value, 10);
  const d = document.getElementById('iisOpened').value;
  if (t !== 0 && !d) return toast('Укажите дату открытия ИИС', true);
  apiCall('/api/portfolio', {action: 'iis', iis_type: t, opened: d});
}

function saveProfile() {
  const payload = {
    action: 'profile',
    plan_mode: document.getElementById('planMode').value,
    risk_profile: document.getElementById('riskProfile').value,
    cushion_target: parseFloat(document.getElementById('cushionTarget').value),
    max_issuer_weight: parseFloat(document.getElementById('maxIssuer').value),
    max_sector_weight: parseFloat(document.getElementById('maxSector').value)
  };
  apiCall('/api/portfolio', payload);
}

function saveSchedule() {
  apiCall('/api/portfolio', {
    action: 'schedule',
    snapshot: document.getElementById('snapSelect').value,
    refresh_h: parseInt(document.getElementById('refSelect').value, 10)
  });
}

function updateSector(idx, sel) {
  apiCall('/api/portfolio', {action: 'sector', idx, sector: sel.value});
}

function saveTinvest() {
  const token = document.getElementById('tinvestToken').value.trim();
  if (!token) return toast('Вставьте read-only токен', true);
  apiCall('/api/portfolio', {action: 'tinvest_save', token});
}

function selectedTinvestAccounts() {
  return Array.from(document.querySelectorAll('input[name="tinvestAccount"]:checked'))
    .map(input => input.value);
}

function refreshTinvestAccounts() {
  apiCall('/api/portfolio', {action: 'tinvest_accounts'});
}

function saveTinvestAccounts() {
  const accountIds = selectedTinvestAccounts();
  if (!accountIds.length) return toast('Отметьте хотя бы один счёт', true);
  const payments = document.getElementById('syncPayments');
  apiCall('/api/portfolio', {action: 'tinvest_select', account_ids: accountIds,
    sync_payments: payments ? payments.checked : true});
}

function syncTinvest(btn) {
  if (btn) { btn.disabled = true; btn.textContent = 'Синхронизация...'; }
  const payments = document.getElementById('syncPayments');
  apiCall('/api/portfolio', {action: 'tinvest_sync', account_ids: selectedTinvestAccounts(),
    sync_payments: payments ? payments.checked : true});
}

function refreshPayments() {
  apiCall('/api/portfolio', {action: 'tinvest_payments'});
}

function loadOps() {
  const days = parseInt(document.getElementById('opsDays').value, 10);
  apiCall('/api/portfolio', {action: 'tinvest_ops', days});
}

function addDeal(e) {
  e.preventDefault();
  const amount = parseFloat(document.getElementById('dealAmount').value);
  if (isNaN(amount)) return toast('Укажите сумму сделки', true);
  apiCall('/api/portfolio', {
    action: 'deal_add',
    date: document.getElementById('dealDate').value,
    label: document.getElementById('dealType').value,
    name: document.getElementById('dealName').value.trim(),
    qty: parseFloat(document.getElementById('dealQty').value) || 0,
    amount
  });
}

function addFlow(e) {
  e.preventDefault();
  const date = document.getElementById('flowDate').value;
  const amount = parseFloat(document.getElementById('flowAmount').value);
  const note = document.getElementById('flowNote').value.trim();
  if (!date || isNaN(amount) || amount === 0) {
    return toast('Укажите дату и ненулевую сумму: + пополнение, − вывод', true);
  }
  apiCall('/api/portfolio', {action: 'flow_add', date, amount, note});
}

function deleteFlow(idx) {
  if (!confirm('Удалить запись о денежном потоке?')) return;
  apiCall('/api/portfolio', {action: 'flow_delete', idx});
}

function addPos(e) {
  e.preventDefault();
  const query = document.getElementById('addQuery').value.trim();
  const qty = parseFloat(document.getElementById('addQty').value);
  const avgRaw = document.getElementById('addAvgPrice').value.trim();
  const avg_price = avgRaw === '' ? null : parseFloat(avgRaw);
  const account = document.getElementById('addAccount').value;
  const note = document.getElementById('addNote').value.trim();
  if (!query || isNaN(qty) || qty < 0) {
    return toast('Укажите тикер/ISIN и количество', true);
  }
  if (avg_price !== null && (isNaN(avg_price) || avg_price < 0)) {
    return toast('Некорректная средняя цена', true);
  }
  apiCall('/api/portfolio', {action: 'add', query, qty, avg_price, account, note});
}

function chartMoney(v) {
  return new Intl.NumberFormat('ru-RU', {maximumFractionDigits: 0}).format(v) + ' ₽';
}
function chartSigned(v, suffix='') {
  const sign = v > 0 ? '+' : '';
  return sign + new Intl.NumberFormat('ru-RU', {maximumFractionDigits: 2}).format(v) + suffix;
}
function chartDate(label) {
  const s = String(label);
  const m = s.match(/^([0-9]{4})-([0-9]{2})-([0-9]{2})[T ]([0-9]{2}:[0-9]{2})/);
  if (m) return `${m[3]}-${m[2]}-${m[1]} ${m[4]}`;
  if (s.length >= 10) {
    const d = s.match(/^([0-9]{4})-([0-9]{2})-([0-9]{2})/);
    if (d) return `${d[3]}-${d[2]}-${d[1]}`;
  }
  return s;
}

function initInteractiveCharts() {
  document.querySelectorAll('.interactive-chart').forEach(wrap => {
    if (wrap.dataset.ready) return;
    wrap.dataset.ready = '1';
    const svg = wrap.querySelector('svg');
    const tooltip = wrap.querySelector('.chart-tooltip');
    let data;
    try { data = JSON.parse(wrap.dataset.chart); } catch (e) { return; }
    if (!svg || !tooltip || !data || !data.length) return;
    const width = parseFloat(wrap.dataset.width);
    const height = parseFloat(wrap.dataset.height);
    const line = wrap.querySelector('.chart-hover-line');
    const dot = wrap.querySelector('.chart-hover-dot');
    const dotP = wrap.querySelector('.chart-hover-p');
    const dotB = wrap.querySelector('.chart-hover-b');

    function show(ev) {
      const rect = svg.getBoundingClientRect();
      if (!rect.width) return;
      const x = (ev.clientX - rect.left) / rect.width * width;
      let best = 0;
      for (let i = 1; i < data.length; i++) {
        if (Math.abs(data[i].x - x) < Math.abs(data[best].x - x)) best = i;
      }
      const p = data[best];
      const px = p.x / width * rect.width;
      const py = (p.y !== undefined ? p.y : Math.min(p.yp, p.yb)) / height * rect.height;
      line.setAttribute('x1', p.x); line.setAttribute('x2', p.x);
      line.style.display = '';
      if (wrap.dataset.kind === 'history') {
        dot.setAttribute('cx', p.x); dot.setAttribute('cy', p.y);
        dot.style.display = '';
        let html = `<b>${chartDate(p.label)}</b><br>Стоимость: <b>${chartMoney(p.value)}</b>`;
        if (best > 0) {
          const pct = p.deltaPct === null ? '' : ` (${chartSigned(p.deltaPct, '%')})`;
          html += `<br>К прошлому снимку: ${chartSigned(p.delta, ' ₽')}${pct}`;
        }
        tooltip.innerHTML = html;
      } else {
        dotP.setAttribute('cx', p.x); dotP.setAttribute('cy', p.yp);
        dotB.setAttribute('cx', p.x); dotB.setAttribute('cy', p.yb);
        dotP.style.display = ''; dotB.style.display = '';
        tooltip.innerHTML = `<b>${chartDate(p.label)}</b><br>` +
          `<span style="color:#5b8def">Портфель: ${chartSigned(p.p, '%')}</span><br>` +
          `<span style="color:#fbbf24">IMOEX: ${chartSigned(p.b, '%')}</span><br>` +
          `Разница: ${chartSigned(p.p - p.b, ' п.п.')}`;
      }
      tooltip.style.display = 'block';
      const tw = tooltip.offsetWidth, th = tooltip.offsetHeight;
      tooltip.style.left = Math.max(4, Math.min(px + 12, rect.width - tw - 4)) + 'px';
      tooltip.style.top = Math.max(4, Math.min(py - th - 10, rect.height - th - 4)) + 'px';
    }
    function hide() {
      tooltip.style.display = 'none';
      line.style.display = 'none';
      if (dot) dot.style.display = 'none';
      if (dotP) dotP.style.display = 'none';
      if (dotB) dotB.style.display = 'none';
    }
    svg.addEventListener('pointermove', show);
    svg.addEventListener('pointerdown', show);
    svg.addEventListener('pointerleave', hide);
  });
}

function setAutoRefresh(sec) {
  localStorage.setItem('invest_autorefresh', sec);
  if (autoTimer) clearInterval(autoTimer);
  autoTimer = null;
  if (sec > 0 && isServer) {
    autoTimer = setInterval(() => {
      const tag = document.activeElement ? document.activeElement.tagName : '';
      if (tag === 'INPUT' || tag === 'SELECT') return;
      apiCall('/api/refresh', {}, true);
    }, sec * 1000);
  }
}

window.addEventListener('hashchange', () => showSection(location.hash.slice(1), false, true));
window.addEventListener('DOMContentLoaded', () => {
  initInteractiveCharts();
  const hashSection = location.hash.slice(1);
  const initialSection = sectionTitles[hashSection] ? hashSection :
    (localStorage.getItem('invest_section') || 'overview');
  showSection(initialSection, true, false);
  selectIISGroup(localStorage.getItem('invest_iis_group') || 'all', false);
  const sel = document.getElementById('autoSelect');
  if (isServer) {
    document.querySelectorAll('.offline-only').forEach(el => el.style.display = 'none');
  }
  if (!isServer) {
    document.querySelectorAll('.server-only').forEach(el => el.style.display = 'none');
    return;
  }
  const saved = parseInt(localStorage.getItem('invest_autorefresh') || '0', 10);
  if (sel) {
    sel.value = String(saved);
    setAutoRefresh(saved);
  }
});
"""


def build_coupons_section(active_rows, iis_type=1):
    """Прогноз купонного дохода раздельно по счетам.

    Брокерский счёт: НДФЛ 13% удерживается сразу с каждой выплаты.
    На любом ИИС показано зачисление без текущего удержания; итоговый налог
    при закрытии зависит от выбранной льготы и соблюдения условий счёта.
    """
    iis_tax_note = {
        1: "без текущего удержания; налог при закрытии рассчитает брокер",
        2: "без текущего удержания; льгота действует при соблюдении условий",
        3: "без текущего удержания; налог зависит от льгот и срока счёта",
    }.get(iis_type, "без текущего удержания")

    annual_br = annual_iis = 0.0
    upcoming = []
    for r in active_rows:
        q = r["q"]
        if not q or q["kind"] != "bond":
            continue
        qty = float(r["pos"].get("qty", 0))
        is_iis = position_is_iis(r["pos"])
        if is_iis:
            annual_iis += q.get("coupon_yield_year", 0) * qty
        else:
            annual_br += q.get("coupon_yield_year", 0) * qty
        nc = q.get("next_coupon")
        cp = q.get("coupon", 0)
        if nc and nc != "0000-00-00" and cp > 0:
            gross = cp * qty
            net = gross if is_iis else gross * (1.0 - NDFL_RATE)
            upcoming.append({
                "date": nc,
                "name": r["pos"].get("note") or q["name"],
                "account": position_account_key(r["pos"]), "is_iis": is_iis,
                "qty": qty,
                "gross": gross,
                "net": net,
            })
    upcoming.sort(key=lambda x: x["date"])

    if not upcoming and annual_br <= 0 and annual_iis <= 0:
        return '<p class="muted">В портфеле нет облигаций с известным купоном.</p>'

    annual_br_net = annual_br * (1.0 - NDFL_RATE)
    rows_html = ""
    for u in upcoming[:10]:
        acc = '<span class="badge iis">ИИС</span>' if u["is_iis"] else ""
        tax_lbl = "полностью" if u["is_iis"] else "−13%"
        dt = date_ru(u["date"])
        rows_html += (
            f'<tr><td>{dt}</td>'
            f'<td>{html_mod.escape(u["name"])}{acc}</td>'
            f'<td class="num muted">{u["qty"]:g} шт</td>'
            f'<td class="num"><b>+{fmt(u["net"])} ₽</b> '
            f'<span class="muted">({fmt(u["gross"])})</span></td>'
            f'<td class="num muted">{tax_lbl}</td></tr>'
        )

    return (
        f'<div class="coupon-stats">'
        f'<div><div class="muted">Брокерский счёт, в год (чистыми)</div>'
        f'<div style="font-size:20px;font-weight:700;color:#34d399">≈ {fmt(annual_br_net)} ₽</div>'
        f'<div class="muted">до налога: ≈ {fmt(annual_br)} ₽ · НДФЛ 13% сразу</div></div>'
        f'<div><div class="muted">ИИС, в год (зачисляется)</div>'
        f'<div style="font-size:20px;font-weight:700;color:#fbbf24">≈ {fmt(annual_iis)} ₽</div>'
        f'<div class="muted">{iis_tax_note}</div></div>'
        f'<div><div class="muted">Брокерский, в месяц (чистыми)</div>'
        f'<div style="font-size:20px;font-weight:700;color:#34d399">≈ {fmt(annual_br_net / 12)} ₽</div>'
        f'<div class="muted">после удержания НДФЛ 13%</div></div>'
        f'<div><div class="muted">ИИС, в месяц</div>'
        f'<div style="font-size:20px;font-weight:700;color:#fbbf24">≈ {fmt(annual_iis / 12)} ₽</div>'
        f'<div class="muted">полностью · итого оба счёта: '
        f'≈ {fmt((annual_br_net + annual_iis) / 12)} ₽/мес</div></div>'
        f'</div>'
        f'<table><tr><th>Дата</th><th>Облигация</th><th class="num">Кол-во</th>'
        f'<th class="num">Выплата (к зачисл. / грязн.)</th><th class="num">Налог</th></tr>'
        f'{rows_html}</table>'
    )


def build_dividends_card(active_rows, dividends, dividends_error=None):
    """Общий пассивный доход и официально объявленные дивиденды.

    Купоны — прогноз на год по текущему купону. Дивиденды — только известные
    будущие события API, поэтому не экстраполируем их на весь год.
    """
    annual_br = annual_iis = 0.0
    for row in active_rows:
        q = row.get("q")
        if not q or q.get("kind") != "bond":
            continue
        qty = float(row["pos"].get("qty", 0))
        annual = float(q.get("coupon_yield_year", 0)) * qty
        if position_is_iis(row["pos"]):
            annual_iis += annual
        else:
            annual_br += annual
    coupon_credit = annual_br * (1.0 - NDFL_RATE) + annual_iis
    dividend_total = sum(float(d.get("total") or 0) for d in (dividends or []))
    # Складываем те же округлённые значения, которые видит пользователь,
    # чтобы 6 176 + 1 747 не выглядело как 7 922 из-за скрытых копеек.
    combined = float(round(coupon_credit) + round(dividend_total))

    stats = (
        '<div class="coupon-stats">'
        f'<div><div class="muted">Купоны, годовой прогноз</div>'
        f'<div style="font-size:20px;font-weight:700;color:#34d399">≈ {fmt(coupon_credit)} ₽</div>'
        '<div class="muted">брокерский после НДФЛ + зачисление на ИИС</div></div>'
        f'<div><div class="muted">Объявленные дивиденды, до НДФЛ</div>'
        f'<div style="font-size:20px;font-weight:700;color:#5b8def">{fmt(dividend_total)} ₽</div>'
        '<div class="muted">на текущее количество акций, по dividendNet API</div></div>'
        f'<div><div class="muted">Купоны + объявленные дивиденды</div>'
        f'<div style="font-size:20px;font-weight:700;color:#fbbf24">≈ {fmt(combined)} ₽</div>'
        '<div class="muted">купоны к зачислению + дивиденды до НДФЛ; '
        'не годовой прогноз дивидендов</div></div>'
        '</div>')

    def date_label(value):
        return date_ru(value)

    def money2(value):
        return f'{value:,.2f}'.replace(',', ' ').replace('.', ',')

    body = ""
    for item in (dividends or [])[:30]:
        acc = ' <span class="badge iis">ИИС</span>' if (item.get("is_iis") or item["account"] == "iis") else ""
        yield_cell = (f'{item["yield_current"]:.2f}%'
                      if item.get("yield_current") is not None else "—")
        currency = "₽" if item["currency"] == "rub" else item["currency"].upper()
        payment = date_label(item.get("payment_date"))
        record = date_label(item["record_date"])
        record_cell = record if payment == "—" else f'{record}<div class="muted">выплата {payment}</div>'
        body += (
            f'<tr><td><b>{date_label(item.get("last_buy_date"))}</b></td>'
            f'<td>{record_cell}</td>'
            f'<td>{html_mod.escape(str(item["name"]))}{acc}'
            f'<div class="muted">{html_mod.escape(str(item["secid"]))}</div></td>'
            f'<td class="num muted">{item["qty"]:g} шт</td>'
            f'<td class="num">{money2(item["amount"])} {currency}</td>'
            f'<td class="num">{yield_cell}</td>'
            f'<td class="num"><b>{fmt(item["total"])} ₽</b></td></tr>')
    if body:
        table = ('<table><tr><th>Купить не позднее</th><th>Реестр / выплата</th>'
                 '<th>Акция</th><th class="num">У вас</th>'
                 '<th class="num">На акцию, до НДФЛ</th><th class="num">Доходность к цене</th>'
                 '<th class="num">Вам, до НДФЛ</th></tr>' + body + '</table>')
    else:
        table = ('<p class="muted">По текущим акциям нет объявленных будущих выплат '
                 'в ответе API. Это не означает, что дивидендов не будет: '
                 'ещё не объявленные события сюда не попадают.</p>')
    error_html = (f'<div class="muted" style="margin-top:8px">Календарь: '
                  f'{html_mod.escape(dividends_error)}</div>') if dividends_error else ""
    note = ('<div class="muted" style="margin-top:8px">Доходность = объявленный дивиденд '
            'на акцию ÷ текущая цена MOEX. Суммы показаны до НДФЛ; фактическое зачисление '
            'зависит от налога. Последний день покупки передан Т-Инвестициями с учётом '
            'расчётного цикла. Сумма не является '
            'рекомендацией покупать акцию ради дивиденда: после отсечки возможен дивидендный гэп.</div>')
    return stats + table + error_html + note


# ---------------------------------------------------------------------------
# Облигационная аналитика: расписания MOEX, лестница, потоки и дюрация
# ---------------------------------------------------------------------------
_BOND_SCHEDULE_CACHE = {}  # secid -> (время, данные, ошибка)


def _fetch_full_bondization(secid):
    """Полный график bondization: у MOEX страница по умолчанию ограничена 20 строками."""
    limit = 100

    def blocks(payload):
        return [(name, block) for name, block in payload.items()
                if isinstance(block, dict) and isinstance(block.get("data"), list)]

    data = http_get_json(
        f"{ISS}/securities/{secid}/bondization.json",
        {"iss.meta": "off", "limit": limit, "start": 0})
    start = limit
    # Догружаем страницы, пока хотя бы один блок расписания (купоны,
    # амортизации или оферты) может быть обрезан по лимиту MOEX.
    need_page = any(len(block["data"]) == limit for _, block in blocks(data))
    while start <= 2000 and need_page:
        page = http_get_json(
            f"{ISS}/securities/{secid}/bondization.json",
            {"iss.meta": "off", "limit": limit, "start": start})
        page_blocks = blocks(page)
        if not any(block["data"] for _, block in page_blocks):
            break
        page_rows = {name: block for name, block in page_blocks}
        for name, block in blocks(data):
            rows = (page_rows.get(name) or {}).get("data") or []
            if rows:
                block["data"].extend(rows)
        need_page = any(len(block["data"]) == limit for _, block in page_blocks)
        if need_page:
            start += limit
    return data


def load_bond_schedule(secid, force=False):
    """Официальное полное расписание купонов/амортизаций MOEX; кэш на 24 часа."""
    now = datetime.datetime.now()
    cached = _BOND_SCHEDULE_CACHE.get(secid)
    if cached and not force:
        ts, data, error = cached
        ttl = datetime.timedelta(minutes=5) if error else datetime.timedelta(hours=24)
        if now - ts < ttl:
            if error:
                raise RuntimeError(error)
            return data
    try:
        data = _fetch_full_bondization(secid)
        _BOND_SCHEDULE_CACHE[secid] = (now, data, None)
        return data
    except Exception as exc:
        error = str(exc)[:180]
        _BOND_SCHEDULE_CACHE[secid] = (now, None, error)
        raise


def load_bond_schedules(rows, force=False):
    """Загружает только недостающие/просроченные расписания облигаций."""
    secids = sorted({r["q"]["secid"] for r in rows
                     if not r.get("zero") and r.get("q")
                     and r["q"].get("kind") == "bond"})
    schedules, errors = {}, {}

    def fetch(secid):
        try:
            return secid, load_bond_schedule(secid, force=force), None
        except Exception as exc:
            return secid, None, str(exc)[:180]

    if secids:
        with ThreadPoolExecutor(max_workers=4) as pool:
            fetched = list(pool.map(fetch, secids))
    else:
        fetched = []
    for secid, data, error in fetched:
        if data is not None:
            schedules[secid] = data
        if error:
            errors[secid] = error
    return schedules, errors


def _schedule_value(item):
    """Сумма на одну облигацию из bondization: предпочтительно рублёвая."""
    for key in ("value_rub", "value"):
        value = item.get(key)
        if value is not None:
            return float(value)
    return None


def bond_events(q, schedule, today):
    """Единый список будущих купонов и возвратов номинала на одну бумагу."""
    events = []
    complete = True
    currency_ok = True
    if not schedule:
        return events, False, True
    coupons = schedule.get("coupons") or {}
    coupon_cols = coupons.get("columns") or []
    for raw in coupons.get("data") or []:
        item = dict(zip(coupon_cols, raw))
        date_s = item.get("coupondate")
        if not date_s or date_s < today.isoformat():
            continue
        unit = str(item.get("faceunit") or "RUB").upper()
        if unit not in ("RUB", "SUR"):
            currency_ok = False
        value = _schedule_value(item)
        if value is None:
            complete = False
            continue
        # Строка купона с нулевым будущим значением означает, что ставка ещё
        # не определена (обычно у флоатера). Даже если текущий купон равен нулю,
        # такой выпуск нельзя ошибочно считать бескупонным для дюрации.
        if value == 0:
            complete = False
            continue
        if value > 0:
            events.append({"date": date_s, "kind": "coupon",
                           "amount": value, "currency": unit})
    amortizations = schedule.get("amortizations") or {}
    amort_cols = amortizations.get("columns") or []
    for raw in amortizations.get("data") or []:
        item = dict(zip(amort_cols, raw))
        date_s = item.get("amortdate")
        if not date_s or date_s < today.isoformat():
            continue
        unit = str(item.get("faceunit") or "RUB").upper()
        if unit not in ("RUB", "SUR"):
            currency_ok = False
        value = _schedule_value(item)
        if value is None:
            complete = False
            continue
        if value > 0:
            events.append({"date": date_s, "kind": "principal",
                           "amount": value, "currency": unit})
    # У части выпусков амортизационной таблицы нет — используем дату погашения.
    if (not any(e["kind"] == "principal" for e in events)
            and q.get("matdate") and q["matdate"] >= today.isoformat()
            and float(q.get("face") or 0) > 0):
        events.append({"date": q["matdate"], "kind": "principal",
                       "amount": float(q["face"]), "currency": "RUB"})
    if float(q.get("coupon") or 0) > 0 and not any(
            e["kind"] == "coupon" for e in events):
        complete = False
    events.sort(key=lambda e: (e["date"], e["kind"]))
    return events, complete, currency_ok


def _month_sequence(today, count=12):
    """Двенадцать календарных месяцев, начиная с текущего."""
    months = []
    year, month = today.year, today.month
    for _ in range(count):
        months.append((year, month))
        month += 1
        if month == 13:
            year, month = year + 1, 1
    return months


def _month_end(year, month):
    if month == 12:
        return datetime.date(year, 12, 31)
    return datetime.date(year, month + 1, 1) - datetime.timedelta(days=1)


def _income_tax_factor(row):
    """Зачисление на брокерский после НДФЛ; на ИИС — без текущего удержания."""
    return 1.0 if position_is_iis(row["pos"]) else 1.0 - NDFL_RATE


def _present_value(flows, annual_yield, today):
    return sum(amount / (1.0 + annual_yield) ** ((date - today).days / 365.25)
               for date, amount in flows)


def _solve_effective_yield(flows, price, today):
    """Годовая эффективная ставка, при которой PV равен текущей полной цене."""
    if not flows or price <= 0:
        return None
    lo, hi = -0.95, 1.0
    try:
        pv_lo, pv_hi = _present_value(flows, lo, today), _present_value(flows, hi, today)
    except (OverflowError, ZeroDivisionError):
        return None
    for _ in range(8):
        if pv_hi <= price:
            break
        hi *= 2
        pv_hi = _present_value(flows, hi, today)
    if pv_lo < price or pv_hi > price:
        return None
    for _ in range(90):
        mid = (lo + hi) / 2
        pv_mid = _present_value(flows, mid, today)
        if pv_mid > price:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def _duration_for_position(row, events, today):
    """Модифицированная дюрация и точное переоценивание при сдвиге доходности."""
    q = row["q"]
    price = float(row["value"])
    by_date = {}
    for event in events:
        if event["currency"] not in ("RUB", "SUR"):
            continue
        date = parse_user_date(event["date"])
        by_date[date] = by_date.get(date, 0.0) + event["amount"] * float(row["pos"]["qty"])
    flows = sorted(by_date.items())
    if not flows or not any(e["kind"] == "principal" for e in events):
        return None
    annual_yield = _solve_effective_yield(flows, price, today)
    if annual_yield is None or annual_yield <= -1:
        return None
    weighted_time = 0.0
    for date, amount in flows:
        years = (date - today).days / 365.25
        weighted_time += years * amount / (1.0 + annual_yield) ** years
    macaulay = weighted_time / price
    modified = macaulay / (1.0 + annual_yield)
    scenarios = {}
    for shift in (-0.01, 0.01, 0.02):
        shocked_yield = max(-0.95, annual_yield + shift)
        scenarios[shift] = _present_value(flows, shocked_yield, today) - price
    return {"secid": q["secid"], "name": row["pos"].get("note") or q["name"],
            "value": price, "yield": annual_yield, "macaulay": macaulay,
            "modified": modified, "scenarios": scenarios}


def build_bond_analysis(active_rows, schedules, schedule_errors, dividends, today):
    """Чистый расчёт для трёх карточек; HTML и состояние сервера не нужны."""
    positions = []
    for row in active_rows:
        q = row.get("q")
        if row.get("zero") or not q or q.get("kind") != "bond":
            continue
        schedule = (schedules or {}).get(q["secid"])
        events, complete, currency_ok = bond_events(q, schedule, today)
        positions.append({"row": row, "events": events, "complete": complete,
                          "currency_ok": currency_ok,
                          "has_schedule": bool(schedule)})

    # 1. Возвраты номинала по срокам. Это не рыночная стоимость позиции.
    bucket_defs = [("До 1 года", 0, 365), ("1–3 года", 366, 1095),
                   ("3–5 лет", 1096, 1826), ("Более 5 лет", 1827, 10 ** 9)]
    buckets = [{"label": label, "amount": 0.0, "count": 0}
               for label, _, _ in bucket_defs]
    bucket_positions = [set() for _ in bucket_defs]
    maturities = []
    weighted_days = 0.0
    for pos in positions:
        row = pos["row"]
        qty = float(row["pos"]["qty"])
        principal = [e for e in pos["events"] if e["kind"] == "principal"
                     and e["currency"] in ("RUB", "SUR")]
        position_principal = 0.0
        for event in principal:
            days = (parse_user_date(event["date"]) - today).days
            amount = event["amount"] * qty
            position_principal += amount
            weighted_days += amount * days
            for idx, (_, lo, hi) in enumerate(bucket_defs):
                if lo <= days <= hi:
                    buckets[idx]["amount"] += amount
                    bucket_positions[idx].add(row["idx"])
                    break
        final_date = max((e["date"] for e in principal), default=None)
        if final_date:
            days = (parse_user_date(final_date) - today).days
            maturities.append({"name": row["pos"].get("note") or row["q"]["name"],
                               "secid": row["q"]["secid"], "date": final_date,
                               "days": days, "amount": position_principal,
                               "account": position_account_key(row["pos"]),
                               "is_iis": position_is_iis(row["pos"])})
    for idx, ids in enumerate(bucket_positions):
        buckets[idx]["count"] = len(ids)
    maturities.sort(key=lambda x: x["date"])
    total_principal = sum(b["amount"] for b in buckets)
    average_years = (weighted_days / total_principal / 365.25
                     if total_principal > 0 else None)

    # 2. Помесячный календарь на 12 календарных месяцев.
    months = []
    month_map = {}
    month_names = ["Январь", "Февраль", "Март", "Апрель", "Май", "Июнь",
                   "Июль", "Август", "Сентябрь", "Октябрь", "Ноябрь", "Декабрь"]
    for year, month in _month_sequence(today, 12):
        key = f"{year:04d}-{month:02d}"
        item = {"key": key, "label": f"{month_names[month - 1]} {year}",
                "coupon": 0.0, "principal": 0.0, "dividend": 0.0,
                "total": 0.0, "events": []}
        months.append(item)
        month_map[key] = item
    horizon_end = _month_end(int(months[-1]["key"][:4]),
                             int(months[-1]["key"][5:]))
    for pos in positions:
        row = pos["row"]
        qty = float(row["pos"]["qty"])
        tax_factor = _income_tax_factor(row)
        name = row["pos"].get("note") or row["q"]["name"]
        for event in pos["events"]:
            if event["currency"] not in ("RUB", "SUR") or event["date"] > horizon_end.isoformat():
                continue
            key = event["date"][:7]
            if key not in month_map:
                continue
            field = "coupon" if event["kind"] == "coupon" else "principal"
            amount = event["amount"] * qty * (tax_factor if field == "coupon" else 1.0)
            month_map[key][field] += amount
            month_map[key]["events"].append({
                "date": event["date"], "name": name,
                "kind": "Купон" if field == "coupon" else "Погашение",
                "amount": amount, "estimated": False})
    for dividend in dividends or []:
        date_s = dividend.get("payment_date") or dividend.get("record_date")
        if not date_s or date_s < today.isoformat() or date_s > horizon_end.isoformat():
            continue
        key = date_s[:7]
        if key not in month_map or dividend.get("currency", "rub") != "rub":
            continue
        pseudo_row = {"pos": {"account": dividend.get("account", "broker"),
                              "is_iis": dividend.get("is_iis")}}
        amount = float(dividend.get("total") or 0) * _income_tax_factor(pseudo_row)
        month_map[key]["dividend"] += amount
        month_map[key]["events"].append({
            "date": date_s, "name": dividend["name"], "kind": "Дивиденд",
            "amount": amount, "estimated": not bool(dividend.get("payment_date"))})
    for month in months:
        month["total"] = month["coupon"] + month["principal"] + month["dividend"]
        month["events"].sort(key=lambda e: (e["date"], e["kind"], e["name"]))

    # 3. Дюрация только по полностью известным рублёвым потокам.
    duration_items, skipped = [], []
    for pos in positions:
        row = pos["row"]
        name = row["pos"].get("note") or row["q"]["name"]
        if not pos["has_schedule"]:
            skipped.append((name, "нет расписания MOEX"))
            continue
        if not pos["currency_ok"]:
            skipped.append((name, "валютный выпуск"))
            continue
        if not pos["complete"]:
            skipped.append((name, "будущие купоны ещё не определены"))
            continue
        item = _duration_for_position(row, pos["events"], today)
        if item:
            duration_items.append(item)
        else:
            skipped.append((name, "недостаточно денежных потоков"))
    covered = sum(item["value"] for item in duration_items)
    bond_value = sum(float(pos["row"]["value"]) for pos in positions)
    weighted_duration = (sum(item["modified"] * item["value"] for item in duration_items) / covered
                         if covered > 0 else None)
    scenarios = []
    for shift in (-0.01, 0.01, 0.02):
        scenarios.append({"shift": shift,
                          "delta": sum(item["scenarios"][shift] for item in duration_items)})
    return {"positions": positions, "buckets": buckets, "maturities": maturities,
            "total_principal": total_principal, "average_years": average_years,
            "months": months, "duration_items": duration_items,
            "duration_skipped": skipped, "covered": covered,
            "bond_value": bond_value, "weighted_duration": weighted_duration,
            "scenarios": scenarios, "schedule_errors": schedule_errors or {}}


def iis_cashflow_metrics(analysis):
    """Купоны и возврат тела раздельно; погашения не входят в средний доход."""
    months = analysis.get("months") or []
    coupon_total = sum(float(m.get("coupon") or 0) for m in months)
    principal_total = sum(float(m.get("principal") or 0) for m in months)
    return {"months": months, "coupon_total": coupon_total,
            "principal_total": principal_total, "monthly_coupon": coupon_total / 12}


def _bond_data_notes(analysis):
    """Компактная диагностика: что именно не попало в расчёты."""
    notes = []
    for secid, error in (analysis.get("schedule_errors") or {}).items():
        notes.append(f"{secid}: {error}")
    for name, reason in analysis.get("duration_skipped") or []:
        if reason == "нет расписания MOEX" and any(
                str(secid) in str(name) for secid in (analysis.get("schedule_errors") or {})):
            continue
        notes.append(f"{name}: {reason}")
    if not notes:
        return ""
    items = "".join(f"<li>{html_mod.escape(note)}</li>" for note in notes[:12])
    return (f'<details class="diag"><summary>Ограничения данных ({len(notes)})</summary>'
            f'<ul class="rem" style="margin-top:8px">{items}</ul></details>')


def _analysis_metric(label, value, note=""):
    return (f'<div class="analysis-metric"><div class="muted">{label}</div>'
            f'<div class="analysis-value">{value}</div>'
            + (f'<div class="muted">{note}</div>' if note else "") + '</div>')


def build_maturity_card(analysis):
    buckets = analysis["buckets"]
    maturities = analysis["maturities"]
    total = analysis["total_principal"]
    upcoming = []
    for pos in analysis["positions"]:
        row = pos["row"]
        for event in pos["events"]:
            if event["kind"] == "principal" and event["currency"] in ("RUB", "SUR"):
                upcoming.append((event["date"], event["amount"] * float(row["pos"]["qty"]),
                                 row["pos"].get("note") or row["q"]["name"]))
    upcoming.sort()
    nearest = upcoming[0] if upcoming else None
    avg = analysis["average_years"]
    next_3y = sum(b["amount"] for b in buckets[:2])
    metrics = '<div class="analysis-metrics">'
    metrics += _analysis_metric(
        "Ближайший возврат номинала",
        date_ru(nearest[0]) if nearest else "—",
        f'{fmt(nearest[1])} ₽ · {html_mod.escape(nearest[2])}' if nearest else "нет данных")
    metrics += _analysis_metric("За ближайшие 3 года", f"{fmt(next_3y)} ₽",
                                "по расписанию погашений")
    metrics += _analysis_metric("Средний срок по номиналу",
                                f"{avg:.1f} года" if avg is not None else "—",
                                "взвешено будущими погашениями")
    metrics += '</div>'

    if total > 0:
        bars = []
        colors = ["#34d399", "#5b8def", "#fbbf24", "#f472b6"]
        for idx, bucket in enumerate(buckets):
            share = bucket["amount"] / total
            bars.append(
                f'<div class="maturity-row"><div class="maturity-label">'
                f'<span>{bucket["label"]}</span><span class="num">'
                f'{fmt(bucket["amount"])} ₽ · {share:.0%}</span></div>'
                f'<div class="bar"><i style="width:{share * 100:.1f}%;'
                f'background:{colors[idx]}"></i></div>'
                f'<div class="muted">Позиций с погашением: {bucket["count"]}</div></div>')
        bars_html = "".join(bars)
    else:
        bars_html = ('<p class="muted">MOEX не вернул будущие погашения по текущим '
                     'облигациям. Проверьте ограничения данных ниже.</p>')

    if nearest and next_3y <= 0:
        gap = ('<div class="warn"><b>Есть ликвидная «дыра»:</b> в ближайшие три года '
               'погашений нет. Если деньги понадобятся раньше, придётся продавать '
               'бумаги по рыночной цене. Это повод проверить сроки, а не срочно продавать.</div>')
    elif nearest:
        gap = (f'<div class="info-note">До {date_ru(nearest[0])} запланирован возврат '
               f'{fmt(nearest[1])} ₽. При удержании до этой даты вы получаете номинал '
               f'по расписанию; промежуточная цена продажи на эту выплату не влияет.</div>')
    else:
        gap = ""

    detail_rows = ""
    for item in maturities:
        acc = ' <span class="badge iis">ИИС</span>' if (item.get("is_iis") or item["account"] == "iis") else ""
        detail_rows += (f'<tr><td>{html_mod.escape(item["name"])}{acc}'
                        f'<div class="muted">{html_mod.escape(item["secid"])}</div></td>'
                        f'<td>{date_ru(item["date"])}</td>'
                        f'<td class="num">{item["days"] / 365.25:.1f}</td>'
                        f'<td class="num">{fmt(item["amount"])} ₽</td></tr>')
    details = ""
    if detail_rows:
        details = ('<details class="help-details"><summary>Погашения по каждой позиции</summary>'
                   '<div class="muted" style="margin:8px 0">При частичной амортизации '
                   'показаны общий оставшийся номинал и финальная дата.</div>'
                   '<table><tr><th>Облигация</th><th>Финальная дата</th>'
                   '<th class="num">Лет</th><th class="num">Номинал</th></tr>'
                   f'{detail_rows}</table></details>')
    help_html = ('<details class="help-details"><summary>Как читать матрицу</summary>'
                 '<div class="help-copy"><p><b>Суммы здесь — будущий возврат номинала, '
                 'а не текущая рыночная стоимость.</b> Именно эти деньги должны прийти '
                 'при исполнении обязательств эмитентом.</p>'
                 '<p>Если в нужном вам периоде стоит ноль, это ликвидная «дыра»: '
                 'деньги придётся брать из купонов, подушки или продажи бумаг. '
                 'Длинный участок «Более 5 лет» не плох сам по себе — важно, чтобы '
                 'его размер соответствовал вашему горизонту.</p>'
                 '<p>Решение: сначала сопоставьте погашения с будущими расходами, '
                 'затем новыми покупками заполняйте подходящие сроки. Продажа длинной '
                 'облигации только из-за красного участка не требуется.</p></div></details>')
    return (f'<div class="card bond-card" id="maturity"><h2>1. Матрица сроков погашения</h2>'
            f'{metrics}{bars_html}{gap}{details}{help_html}{_bond_data_notes(analysis)}</div>')


def build_cashflow_card(analysis, dividends_error=None):
    months = analysis["months"]
    coupon_total = sum(m["coupon"] for m in months)
    principal_total = sum(m["principal"] for m in months)
    dividend_total = sum(m["dividend"] for m in months)
    grand_total = coupon_total + principal_total + dividend_total
    nonzero = [m for m in months if m["total"] > 0]
    empty_count = len(months) - len(nonzero)
    first = nonzero[0] if nonzero else None
    metrics = '<div class="analysis-metrics">'
    metrics += _analysis_metric("Всего за 12 месяцев", f"{fmt(grand_total)} ₽",
                                "купоны + погашения + объявленные дивиденды")
    metrics += _analysis_metric("Из них возврат номинала", f"{fmt(principal_total)} ₽",
                                "это возврат капитала, не доход")
    metrics += _analysis_metric("Месяцев без поступлений", str(empty_count),
                                "проверьте, хватит ли подушки")
    metrics += '</div>'
    if first:
        intro = (f'<div class="info-note">Ближайший месяц с поступлениями — '
                 f'<b>{html_mod.escape(first["label"])}</b>: ожидается '
                 f'{fmt(first["total"])} ₽. Суммы купонов и дивидендов — оценка '
                 f'к зачислению после текущего налогового удержания.</div>')
    else:
        intro = ('<div class="warn">В ближайшие 12 месяцев известных поступлений '
                 'нет. Это не обязательно ошибка: часть купонов или дивидендов '
                 'может быть ещё не определена.</div>')

    body = ""
    for month in months:
        if month["events"]:
            events_html = "".join(
                f'<li><span>{date_ru(event["date"])} · {html_mod.escape(event["kind"])} · '
                f'{html_mod.escape(event["name"])}'
                + (' · месяц по дате реестра' if event["estimated"] else "")
                + f'</span><b class="num">{fmt(event["amount"])} ₽</b></li>'
                for event in month["events"])
            month_label = (f'<details class="month-details"><summary>{month["label"]} '
                           f'<span class="badge">{len(month["events"])}</span></summary>'
                           f'<ul class="event-list">{events_html}</ul></details>')
        else:
            month_label = month["label"]
        cells = []
        for value in (month["coupon"], month["principal"], month["dividend"], month["total"]):
            cells.append(f'<td class="num">{fmt(value)} ₽</td>' if value > 0
                         else '<td class="num muted">—</td>')
        body += f'<tr><td>{month_label}</td>{"".join(cells)}</tr>'
    table = ('<div class="muted scroll-hint">На телефоне проведите по таблице влево — '
             'справа есть ещё колонки.</div>'
             '<div class="table-scroll"><table class="cashflow-table"><tr><th>Месяц</th>'
             '<th class="num">Купоны</th><th class="num">Погашения</th>'
             '<th class="num">Дивиденды</th><th class="num">Всего</th></tr>'
             f'{body}</table></div>')
    dividend_note = ""
    if dividends_error:
        dividend_note = (f'<div class="muted" style="margin-top:8px">Дивиденды: '
                         f'{html_mod.escape(dividends_error)} В таблицу попали только '
                         f'доступные события.</div>')
    help_html = ('<details class="help-details"><summary>Как пользоваться календарём</summary>'
                 '<div class="help-copy"><p>Нажмите на месяц с числом событий — '
                 'раскроются бумаги и суммы. <b>Погашение возвращает ваш номинал</b>, '
                 'поэтому не считайте всю эту сумму прибылью.</p>'
                 '<p>Для брокерского счёта купоны и дивиденды уменьшены на 13% НДФЛ. '
                 'Для ИИС показано зачисление без текущего удержания; налог при закрытии '
                 'здесь не резервируется и зависит от льгот. Дивиденды включены только если уже '
                 'объявлены; если даты выплаты нет, месяц определён по дате реестра.</p>'
                 '<p>Практическое действие: месяцы без поступлений должны покрываться '
                 'подушкой. Поступившие купоны и номинал можно направить в следующую '
                 'ступень лестницы.</p></div></details>')
    return (f'<div class="card bond-card" id="cashflow"><h2>2. Денежный календарь на 12 месяцев</h2>'
            f'{metrics}{intro}{table}{dividend_note}{help_html}</div>')


def build_duration_card(analysis, total_portfolio):
    """Дюрация и сценарии параллельного сдвига доходностей, а не прогноз ставки."""
    items = analysis["duration_items"]
    covered = analysis["covered"]
    bond_value = analysis["bond_value"]
    weighted = analysis["weighted_duration"]
    coverage = covered / bond_value if bond_value > 0 else 0.0
    scenarios = {item["shift"]: item["delta"] for item in analysis["scenarios"]}

    def signed_money(value):
        return f'{value:+.0f}'.replace(',', ' ').replace('-', '−') + ' ₽'

    metrics = '<div class="analysis-metrics">'
    metrics += _analysis_metric(
        "Средняя модифицированная дюрация",
        f"{weighted:.2f} года" if weighted is not None else "—",
        f"расчёт покрывает {coverage:.0%} стоимости облигаций")
    plus_one = scenarios.get(0.01)
    metrics += _analysis_metric(
        "Сценарий: доходности +1 п.п.",
        signed_money(plus_one) if plus_one is not None and items else "—",
        "изменение цены только рассчитанных облигаций")
    impact = plus_one / total_portfolio * 100 if plus_one is not None and total_portfolio > 0 else None
    metrics += _analysis_metric(
        "Влияние на весь портфель",
        f"{impact:+.2f}%".replace('-', '−') if impact is not None and items else "—",
        "акции, фонды и кэш в сценарии не меняются")
    metrics += '</div>'

    if items:
        intro = ('<div class="info-note">Чем выше дюрация, тем сильнее цена облигации '
                 'реагирует на изменение рыночной доходности. Это <b>не прогноз ключевой '
                 'ставки</b>: ниже показано «что, если доходности всех рассчитанных бумаг '
                 'изменятся одновременно».</div>')
        scenario_rows = ""
        labels = {-0.01: "Доходности −1 п.п.", 0.01: "Доходности +1 п.п.",
                  0.02: "Доходности +2 п.п."}
        for shift in (-0.01, 0.01, 0.02):
            delta = scenarios.get(shift, 0.0)
            cls = "up" if delta >= 0 else "down"
            bond_pct = delta / covered * 100 if covered > 0 else 0.0
            portfolio_pct = delta / total_portfolio * 100 if total_portfolio > 0 else 0.0
            scenario_rows += (
                f'<tr><td>{labels[shift]}</td>'
                f'<td class="num {cls}"><b>{signed_money(delta)}</b></td>'
                f'<td class="num">{bond_pct:+.2f}%</td>'
                f'<td class="num">{portfolio_pct:+.2f}%</td></tr>')
        scenario_table = (
            '<div class="muted scroll-hint">На телефоне проведите по таблице влево — '
            'справа есть ещё колонки.</div>'
            '<div class="table-scroll"><table class="scenario-table"><tr><th>Сценарий</th>'
            '<th class="num">Цена облигаций</th><th class="num">К покрытой части</th>'
            '<th class="num">Ко всему портфелю</th></tr>'
            f'{scenario_rows}</table></div>')
        detail_rows = ""
        for item in sorted(items, key=lambda x: -x["value"]):
            detail_rows += (
                f'<tr><td>{html_mod.escape(str(item["name"]))}'
                f'<div class="muted">{html_mod.escape(item["secid"])}</div></td>'
                f'<td class="num">{fmt(item["value"])} ₽</td>'
                f'<td class="num">{item["yield"] * 100:.2f}%</td>'
                f'<td class="num">{item["macaulay"]:.2f}</td>'
                f'<td class="num"><b>{item["modified"]:.2f}</b></td></tr>')
        details = (
            '<details class="help-details"><summary>Дюрация по каждой облигации</summary>'
            '<div class="table-scroll"><table><tr><th>Облигация</th>'
            '<th class="num">Полная стоимость</th><th class="num">Эфф. доходность</th>'
            '<th class="num">Дюрация Маколея</th><th class="num">Модифицированная</th></tr>'
            f'{detail_rows}</table></div></details>')
    else:
        intro = ('<div class="info-note">Пока нет облигаций с полным известным рублёвым '
                 'расписанием. Известные купоны и погашения всё равно остаются в первых '
                 'двух карточках, но дюрация не выдумывается по неполным данным.</div>')
        scenario_table = ""
        details = ""

    skipped = ""
    if analysis["duration_skipped"]:
        skipped_items = "".join(
            f'<li>{html_mod.escape(str(name))}: {html_mod.escape(str(reason))}</li>'
            for name, reason in analysis["duration_skipped"])
        skipped = (f'<details class="diag"><summary>Почему часть бумаг не рассчитана '
                   f'({len(analysis["duration_skipped"])})</summary>'
                   f'<ul class="rem" style="margin-top:8px">{skipped_items}</ul></details>')
    help_html = (
        '<details class="help-details"><summary>Как пользоваться дюрацией и сценариями</summary>'
        '<div class="help-copy"><p><b>Дюрация Маколея</b> — средневзвешенный срок '
        'получения купонов и номинала с учётом дисконтирования. <b>Модифицированная '
        'дюрация</b> — мера чувствительности цены: ориентировочно при +1 п.п. к '
        'доходности цена меняется на величину дюрации в процентах с противоположным знаком. '
        'В таблице сценариев используется более точная повторная переоценка потоков.</p>'
        '<p>Расчёт берёт текущую полную цену с НКД, подбирает эффективную годовую '
        'доходность и дисконтирует фактические даты выплат. Сценарий предполагает '
        'одинаковый сдвиг доходностей и неизменные остальные активы. Реальные цены также '
        'зависят от ликвидности, кредитного риска и разных сдвигов по срокам. Если '
        'ближайший купон виден в общей таблице купонов, но бумага исключена из дюрации, '
        'значит известна только эта выплата, а полный график будущих купонов ещё не '
        'зафиксирован (типичная ситуация у флоатеров).</p>'
        '<p>Практическое действие: если потеря при +2 п.п. для вас неприемлема, не '
        'продавайте всё автоматически — сначала проверьте, какие длинные бумаги дают '
        'основной вклад, и направляйте новые деньги в более короткие ступени. При '
        'удержании до погашения расписание выплат важнее промежуточной переоценки, '
        'но кредитный риск эмитента никуда не исчезает.</p></div></details>')
    return (f'<div class="card bond-card" id="duration"><h2>3. Дюрация и чувствительность к ставке</h2>'
            f'{metrics}{intro}{scenario_table}{details}{skipped}{help_html}</div>')


def build_bond_planning_section(active_rows, schedules, schedule_errors, dividends,
                                dividends_error, today, total_portfolio):
    """Три связанных взгляда на лестницу с единым расчётным набором данных."""
    analysis = build_bond_analysis(active_rows, schedules or {}, schedule_errors or {},
                                   dividends or [], today)
    intro = (
        '<div class="bond-section-head"><h2 id="bond-ladder-title">Облигационная лестница</h2>'
        '<p>Три ответа о ваших облигациях: <b>когда вернётся номинал</b>, '
        '<b>какие деньги придут по месяцам</b> и <b>насколько изменится цена при '
        'изменении рыночных доходностей</b>. Раскрывайте подробности только там, '
        'где хотите принять решение.</p></div>')
    if not analysis["positions"]:
        return (f'<section class="bond-planning" id="bond-ladder" '
                f'aria-labelledby="bond-ladder-title">{intro}'
                '<div class="card bond-card"><p class="muted">В портфеле пока нет '
                'облигаций с котировкой. После их добавления здесь появятся сроки '
                'погашений, календарь выплат и сценарии чувствительности.</p></div></section>')
    return (f'<section class="bond-planning" id="bond-ladder" '
            f'aria-labelledby="bond-ladder-title">{intro}'
            f'{build_maturity_card(analysis)}'
            f'{build_cashflow_card(analysis, dividends_error)}'
            f'{build_duration_card(analysis, total_portfolio)}</section>')


# ---------------------------------------------------------------------------
# ИИС: тип, дата открытия, срок заморозки и последствия досрочного закрытия
# ---------------------------------------------------------------------------
def iis_info(iis_cfg, today):
    """Считает минимальный срок ИИС и собирает правила по типу счёта."""
    cfg = iis_cfg or {}
    try:
        itype = int(cfg.get("type", 0))
    except (TypeError, ValueError):
        itype = 0
    if itype not in (0, 1, 2, 3):
        itype = 0
    opened_s = str(cfg.get("opened") or "").strip()
    try:
        opened = datetime.date.fromisoformat(opened_s)
    except ValueError:
        opened = None

    if itype == 0:
        term_years = 0
    elif itype in (1, 2):
        term_years = 3
    else:
        # ИИС-3: открытые в 2024–2026 → 5 лет; далее +1 год ежегодно, максимум 10
        term_years = 5 if opened is None or opened.year <= 2026 \
            else min(10, 5 + (opened.year - 2026))

    unlock = None
    if opened:
        try:
            unlock = opened.replace(year=opened.year + term_years)
        except ValueError:  # 29 февраля
            unlock = opened.replace(year=opened.year + term_years, day=28)
    days_left = (unlock - today).days if unlock else None

    if itype == 0:
        name = "не указан"
        pluses = ["Портфель можно вести только на обычном брокерском счёте."]
        minuses = ["Налоговые льготы ИИС не учитываются, пока вы не укажете счёт."]
        early = ""
    elif itype == 1:
        name = "ИИС-1 (тип А)"
        pluses = [
            "вычет 13% на взносы — до 52 000 ₽/год (со взносов до 400 000 ₽, нужен уплаченный НДФЛ)",
            "купоны и дивиденды приходят без удержаний; НДФЛ 13% — только при закрытии, со всего дохода",
            "условия вычета и минимальный срок зависят от даты и правил вашего счёта",
        ]
        minuses = [
            "выводить деньги нельзя — только закрыть счёт целиком",
            "новый ИИС-1 после закрытия не открыть (с 2024 года — только ИИС-3)",
        ]
        early = ("Досрочное закрытие (меньше 3 лет с открытия): все полученные вычеты на взносы "
                 "придётся вернуть и доплатить пени, доход облагается НДФЛ.")
    elif itype == 2:
        name = "ИИС-2 (тип Б)"
        pluses = [
            "весь доход по счёту освобождается от НДФЛ при закрытии после 3 лет",
            "купоны и дивиденды приходят без удержаний",
        ]
        minuses = [
            "вычета на взносы нет",
            "выводить деньги нельзя — только закрыть счёт целиком",
        ]
        early = ("Досрочное закрытие (меньше 3 лет): освобождение дохода теряется, "
                 "со всего дохода удержат НДФЛ 13%.")
    else:
        name = "ИИС-3"
        pluses = [
            "два вычета сразу: на взносы (до 52 000 ₽/год со 400 000 ₽) и на доход при закрытии (до 30 млн ₽)",
            "можно держать до трёх счетов ИИС-3 одновременно",
        ]
        minuses = [
            "выводить деньги нельзя — только закрыть счёт целиком",
            "только бумаги российского рынка",
        ]
        early = (f"Минимальный срок — {term_years} лет (2024–2026 → 5 лет, далее +1 год ежегодно, до 10). "
                 "Досрочное закрытие: вычеты на взносы возвращаются с пенями, вычет на доход теряется — "
                 "НДФЛ как на обычном брокерском счёте.")

    return {"type": itype, "name": name, "opened": opened, "opened_s": opened_s,
            "term_years": term_years, "unlock": unlock, "days_left": days_left,
            "pluses": pluses, "minuses": minuses, "early": early}


def build_iis_card(iis_cfg, today, iis_value):
    """Карточка дашборда: тип и дата ИИС, срок заморозки, что можно/нельзя."""
    info = iis_info(iis_cfg, today)
    itype = info["type"]
    opts = "".join(
        f'<option value="{v}"{" selected" if v == itype else ""}>{lbl}</option>'
        for v, lbl in ((0, "Нет ИИС / не указан"), (1, "ИИС-1 (тип А)"),
                       (2, "ИИС-2 (тип Б)"), (3, "ИИС-3")))
    form = (
        f'<div class="inline-form server-only" style="margin-top:0;padding-top:0;border-top:none">'
        f'<span class="muted">Тип:</span><select id="iisType">{opts}</select>'
        f'<span class="muted">Открыт:</span>'
        f'<input id="iisOpened" type="text" value="{date_ru(info["opened"]) if info["opened"] else ""}" '
        'placeholder="ДД-ММ-ГГГГ" pattern="[0-9]{2}-[0-9]{2}-[0-9]{4}" '
        'title="ДД-ММ-ГГГГ" style="width:112px">'
        f'<button onclick="saveIIS()">Сохранить</button></div>')

    if itype == 0:
        status = ('<div class="muted" style="margin-top:10px">ИИС не указан. '
                  'Это не мешает вести портфель: рекомендации и сравнение с IMOEX '
                  'работают и для обычного брокерского счёта.</div>')
        bar = ""
    elif info["opened"] is None:
        status = ('<div class="warn">Укажите тип и дату открытия ИИС — '
                  'посчитаю, насколько заморожены деньги, и что будет при закрытии.</div>')
        bar = ""
    else:
        total_days = max((info["unlock"] - info["opened"]).days, 1)
        passed = (today - info["opened"]).days
        pct = min(100, max(0, passed / total_days * 100))
        unlock_s = date_ru(info["unlock"])
        if info["days_left"] <= 0:
            tax_note = ("При закрытии налог рассчитывается брокером по правилам ИИС-1."
                        if itype == 1 else "Налог при закрытии зависит от льготы и соблюдения условий.")
            status = (
                f'<div style="font-size:14px;margin-top:10px">✅ Минимальный срок '
                f'({info["term_years"]} г.) истёк {unlock_s}. Деньги '
                f'(<b>{fmt(iis_value)} ₽</b>) больше не заморожены: счёт можно закрыть '
                f'без потери льгот. {tax_note}</div>')
        else:
            left = info["days_left"]
            status = (
                f'<div style="font-size:14px;margin-top:10px">🔒 На ИИС заморожено '
                f'<b>{fmt(iis_value)} ₽</b> до <b>{unlock_s}</b> '
                f'(осталось ≈ {left // 365} г. {left % 365 // 30} мес.). '
                f'Вывести раньше можно, только закрыв счёт — см. последствия ниже.</div>')
        bar = (f'<div class="bar"><i style="width:{pct:.0f}%;background:#fbbf24"></i></div>'
               f'<div class="muted" style="margin-top:4px">пройдено {pct:.0f}% минимального '
               f'срока ({info["term_years"]} г.)</div>')

    early_html = ""
    if itype and (info["opened"] is None or info["days_left"] is None or info["days_left"] > 0):
        early_html = f'<div class="warn">⚠ {html_mod.escape(info["early"])}</div>'

    pluses = "".join(f"<li>{html_mod.escape(x)}</li>" for x in info["pluses"])
    minuses = "".join(f"<li>{html_mod.escape(x)}</li>" for x in info["minuses"])
    return (
        f'<div class="card"><h2>Ваш ИИС — {html_mod.escape(info["name"])}</h2>'
        f'{form}{status}{bar}'
        f'<div style="display:flex;gap:24px;flex-wrap:wrap;margin-top:12px">'
        f'<div style="flex:1;min-width:240px"><div class="muted">Что даёт счёт</div>'
        f'<ul class="rem">{pluses}</ul></div>'
        f'<div style="flex:1;min-width:240px"><div class="muted">Ограничения</div>'
        f'<ul class="rem">{minuses}</ul></div></div>'
        f'{early_html}</div>')


def build_delta_html(total, history, just_saved=False):
    if not history:
        return ""
    ref = history[-2] if (just_saved and len(history) >= 2) else history[-1]
    if just_saved and len(history) < 2:
        return '<div class="muted" style="margin-top:4px">Первый снимок в базе</div>'
    ref_ts, ref_total = ref
    if not ref_total:
        return ""
    diff = total - ref_total
    pct = diff / ref_total * 100
    cls = "up" if diff >= 0 else "down"
    sign = "+" if diff >= 0 else ""
    date_lbl = date_ru(ref_ts)
    return (f'<div class="delta {cls}">{sign}{fmt(diff)} ₽ ({sign}{pct:.2f}%) '
            f'<span class="muted">к снимку от {date_lbl}</span></div>')


def _iis_account_groups(rows, pf):
    active = [r for r in rows if not r.get("zero") and position_is_iis(r["pos"], pf)]
    groups = [{"key": "all", "label": "Все ИИС", "account_key": None,
               "rows": active, "cash": iis_cash(pf), "meta": {}}]
    cfg = (pf or {}).get("tinvest") or {}
    selected = set(_selected_account_ids(cfg))
    meta_by_key = {}
    for account in cfg.get("accounts") or []:
        key = f"tinvest:{account.get('id')}"
        if account.get("id") in selected and account_meta_is_iis(account):
            meta_by_key[key] = account
    for row in active:
        key = position_account_key(row["pos"])
        if key.startswith("tinvest:") and key not in meta_by_key:
            meta_by_key[key] = {
                "name": row["pos"].get("account_name") or key,
                "openedDate": "", "is_iis": True}
    for key, meta in meta_by_key.items():
        account_rows = [r for r in active if position_account_key(r["pos"]) == key]
        groups.append({"key": key, "label": meta.get("name") or key,
                       "account_key": key, "rows": account_rows,
                       "cash": account_cash(pf, key), "meta": meta})
    manual_rows = [r for r in active if position_account_key(r["pos"]) == "iis"]
    if manual_rows or account_cash(pf, "iis"):
        groups.append({"key": "manual", "label": "Ручной учёт ИИС",
                       "account_key": "iis", "rows": manual_rows,
                       "cash": account_cash(pf, "iis"), "meta": {}})
    return groups


def _payments_by_position(rows, payments):
    result = {row["idx"]: 0.0 for row in rows}
    matched = 0.0
    for payment in payments:
        amount = float(payment.get("amount") or 0)
        found = False
        for row in rows:
            pos = row["pos"]
            uid_match = payment.get("instrumentUid") and \
                payment.get("instrumentUid") == pos.get("tinvest_uid")
            figi_match = payment.get("figi") and \
                payment.get("figi") == pos.get("tinvest_figi")
            if uid_match or figi_match:
                result[row["idx"]] += amount
                matched += amount
                found = True
                break
        if not found:
            continue
    return result, matched, sum(float(p.get("amount") or 0) for p in payments) - matched


def build_iis_account_panel(group, pf, today, bond_schedules, bond_schedule_errors,
                            dividends, period_days):
    rows = group["rows"]
    key = group["account_key"]
    flows = flows_for_contour((pf or {}).get("flows") or [], "iis", pf,
                              account_key=key)
    cutoff = today - datetime.timedelta(days=period_days) if period_days else None
    period_flows = [f for f in flows if not cutoff or str(f.get("date", ""))[:10] >= cutoff.isoformat()]
    contributed = sum(float(f.get("amount") or 0) for f in period_flows)
    account_keys = [g["account_key"] for g in _iis_account_groups(rows, pf)
                    if g["account_key"] and g["account_key"] != "iis"]
    payments = tinvest_cached_payments(pf, account_keys)
    if key:
        payments = [p for p in payments if p.get("account_key") == key]
    payments = [p for p in payments if not cutoff or str(p.get("date", ""))[:10] >= cutoff.isoformat()]
    received, matched_payments, unmatched_payments = _payments_by_position(rows, payments)

    paper_value = sum(float(r["value"]) for r in rows)
    total = paper_value + group["cash"]
    summary = (
        '<div class="grid g4 iis-summary">'
        f'<div class="card metric"><h2>Бумаги на ИИС</h2><div class="big">{fmt(paper_value)} ₽</div>'
        '<p class="muted">Полная рыночная стоимость с НКД.</p></div>'
        f'<div class="card metric"><h2>Свободные деньги</h2><div class="big">{fmt(group["cash"])} ₽</div>'
        '<p class="muted">Только деньги этого контура.</p></div>'
        f'<div class="card metric accent"><h2>Итого с кэшем</h2><div class="big">{fmt(total)} ₽</div>'
        '<p class="muted">Бумаги и деньги без других счетов.</p></div>'
        f'<div class="card metric"><h2>Внесено за период</h2><div class="big">{fmt(contributed)} ₽</div>'
        '<p class="muted">Пополнения минус выводы; это не прибыль.</p></div></div>')

    body = []
    clean_total = nkd_total = pnl_total = basis_total = 0.0
    for row in sorted(rows, key=lambda item: -item["value"]):
        pos, q = row["pos"], row.get("q")
        if not q:
            continue
        qty = float(pos.get("qty") or 0)
        clean = (float(q.get("price_rub") or 0) if q.get("kind") == "bond"
                 else float(q.get("price") or 0)) * qty
        nkd = float(q.get("nkd") or 0) * qty if q.get("kind") == "bond" else 0.0
        payment = received.get(row["idx"], 0.0)
        pnl = row.get("pnl_rub")
        result = (pnl or 0.0) + payment if pnl is not None or payment else None
        pct = result / row["cost_basis"] * 100 if result is not None and row.get("cost_basis") else None
        clean_total += clean
        nkd_total += nkd
        if pnl is not None:
            pnl_total += pnl
            basis_total += float(row.get("cost_basis") or 0)
        name = html_mod.escape(str(pos.get("note") or q.get("name") or pos.get("query")))
        pnl_html = "—" if pnl is None else f'{pnl:+,.0f} ₽'.replace(',', ' ')
        result_html = "—" if result is None else f'{result:+,.0f} ₽'.replace(',', ' ')
        if pct is not None:
            result_html += f'<span class="muted">{pct:+.1f}%</span>'
        body.append(
            f'<tr><td><strong>{name}</strong><span class="muted">{html_mod.escape(str(pos.get("query")))}</span></td>'
            f'<td class="num">{qty:g}</td><td class="num">{fmt(clean)} ₽</td>'
            f'<td class="num">{fmt(nkd) if nkd else "—"}</td>'
            f'<td class="num">{pnl_html}</td><td class="num">{fmt(payment) if payment else "—"}</td>'
            f'<td class="num">{result_html}</td></tr>')
    if body:
        total_result = pnl_total + matched_payments
        total_pct = total_result / basis_total * 100 if basis_total else None
        table = (
            '<p class="muted">Изменение цены — по чистой стоимости без НКД. НКД виден отдельно. '
            'Общий результат = переоценка + исполненные купоны и дивиденды за выбранный период.</p>'
            '<div class="muted scroll-hint">Таблицу можно прокрутить по горизонтали →</div>'
            '<div class="table-scroll"><table class="iis-table"><thead><tr><th>Бумага</th>'
            '<th class="num">Кол-во</th><th class="num">Чистая стоимость</th><th class="num">НКД</th>'
            '<th class="num">Изменение цены</th><th class="num">Купоны / дивиденды</th>'
            '<th class="num">Общий результат</th></tr></thead><tbody>' + "".join(body) +
            f'</tbody></table></div><div class="coupon-stats"><div><div class="muted">Итог по открытым позициям</div>'
            f'<div class="analysis-value">{total_result:+,.0f} ₽'.replace(',', ' ')
            + (f'<span class="muted"> · {total_pct:+.1f}%</span>' if total_pct is not None else "")
            + '</div></div></div>'
            '<details class="help-details"><summary>Как читать результат</summary><div class="help-copy">'
            'Результат относится к открытым позициям и полученным выплатам за период. Налог на ИИС '
            'рассчитывается брокером при закрытии счёта и зависит от выбранных налоговых льгот.'
            '</div></details>')
    else:
        table = '<div class="card"><p class="muted">В этой группе пока нет бумаг с котировками.</p></div>'
    if unmatched_payments > 0:
        table += (f'<p class="muted">Ещё выплаты, которые не удалось сопоставить открытым позициям: '
                  f'{fmt(unmatched_payments)} ₽. Они не добавлены в результат по бумагам.</p>')

    ytm = weighted_bond_ytm(rows)
    stock_value = sum(float(r["value"]) for r in rows
                      if r.get("q") and r["q"].get("kind") != "bond")
    other_share = (stock_value + group["cash"]) / total if total else 0.0
    ytm_value = f'{ytm["ytm"]:.2f}%' if ytm["ytm"] is not None else "—"
    ytm_html = (
        '<div class="card analytic-card"><h2>Доходность облигаций ИИС к погашению</h2>'
        f'<div class="analysis-value">{ytm_value}</div>'
        f'<p class="muted">Средневзвешенная YTM по вложениям. Охват: {ytm["coverage"]:.0%} '
        f'стоимости облигаций. Акции, фонды и кэш: {other_share:.0%} счёта отдельно, '
        'в этот процент они не входят.</p><details class="help-details"><summary>Как пользоваться</summary>'
        '<div class="help-copy">Это модельный ориентир при удержании облигаций до погашения '
        'и выполнении эмитентом выплат. Бумаги без известной YTM не выдумываются: их доля видна '
        'в охвате.</div></details></div>')

    history = load_contour_history("iis", pf, account_key=key)
    dietz = modified_dietz_for_history(history, flows, today=today)
    if dietz.get("ok"):
        period = dietz.get("period_days", dietz["days"])
        period_note = "12 месяцев" if dietz.get("full_period") else f"доступный период: {period} дн."
        dietz_value = f'{dietz["portfolio_total"]:+.2f}%'
        dietz_note = (f'Modified Dietz за {period_note}. Пополнения и выводы учтены как потоки, '
                      'а не как прибыль.')
    else:
        dietz_value = "—"
        dietz_note = dietz.get("reason", "Недостаточно снимков")
    dietz_html = (
        '<div class="card analytic-card"><h2>Фактическая доходность за 12 мес</h2>'
        f'<div class="analysis-value">{dietz_value}</div><p class="muted">{html_mod.escape(dietz_note)}</p>'
        '<details class="help-details"><summary>Как пользоваться</summary><div class="help-copy">'
        'Показатель учитывает снимки стоимости и денежные потоки этого ИИС. Если истории меньше '
        'года, рядом указан фактически доступный срок. Пополнение счёта само по себе не увеличивает '
        'доходность.</div></details></div>')

    account_dividends = [d for d in dividends or []
                         if position_is_iis({"account": d.get("account", "broker"),
                                             "is_iis": d.get("is_iis")}, pf)
                         and (not key or d.get("account", "broker") == key)]
    analysis = build_bond_analysis(rows, bond_schedules or {}, bond_schedule_errors or {},
                                   account_dividends, today)
    cashflow = iis_cashflow_metrics(analysis)
    max_coupon = max([m["coupon"] for m in cashflow["months"]] + [1.0])
    bars = "".join(
        f'<div class="cashflow-bar" title="{html_mod.escape(m["label"])}: {fmt(m["coupon"])} ₽">'
        f'<div><i style="height:{m["coupon"] / max_coupon * 100:.1f}%"></i></div>'
        f'<span>{html_mod.escape(m["label"].split()[0][:3])}</span><b>{fmt(m["coupon"])}</b></div>'
        for m in cashflow["months"])
    cashflow_html = (
        '<div class="card analytic-card"><h2>Средний купонный поток в месяц</h2>'
        f'<div class="analysis-value">≈ {fmt(cashflow["monthly_coupon"])} ₽</div>'
        f'<p class="muted">Ожидаемые купоны за 12 месяцев: {fmt(cashflow["coupon_total"])} ₽. '
        'На ИИС показано зачисление без ежемесячного удержания 13%; налог при закрытии '
        'зависит от льгот.</p><details class="help-details"><summary>Что входит</summary>'
        '<div class="help-copy">Среднее помогает планировать, но выплаты неровномерны. '
        'Возврат номинала сюда не включён.</div></details></div>')
    principal_html = (
        f'<div class="info-note"><b>Ожидаемые погашения за 12 мес: {fmt(cashflow["principal_total"])} ₽.</b> '
        'Это возврат тела, а не доход. В купонный поток и среднемесячную сумму они не включены.</div>'
        f'<div class="cashflow-chart" aria-label="Ожидаемые купоны по месяцам">{bars}</div>')

    opened = str(group.get("meta", {}).get("openedDate") or "")
    opened_note = f'Открыт: {date_ru(opened)}. ' if opened else ""
    return (
        f'<div class="iis-panel" data-iis-panel="{html_mod.escape(group["key"], quote=True)}"'
        + ('' if group["key"] == "all" else ' hidden') + '>'
        f'<p class="muted">{html_mod.escape(opened_note)}Налоговый тип и льготы проверяйте в кабинете брокера.</p>'
        f'{summary}<div class="card"><h2>Позиции и результат</h2>{table}</div>'
        f'<div class="grid g3 analytics-grid">{ytm_html}{dietz_html}{cashflow_html}</div>'
        f'<div class="card"><h2>Купоны по месяцам и возврат номинала</h2>{principal_html}</div></div>')


def build_iis_section(rows, pf, today, bond_schedules, bond_schedule_errors, dividends,
                      legacy_iis_card):
    groups = _iis_account_groups(rows, pf)
    try:
        period_days = int(((pf or {}).get("tinvest") or {}).get("iis_period_days", 365))
    except (TypeError, ValueError):
        period_days = 365
    if period_days not in (0, 90, 365):
        period_days = 365
    options = "".join(
        f'<option value="{value}"{" selected" if value == period_days else ""}>{label}</option>'
        for value, label in ((90, "90 дней"), (365, "12 месяцев"), (0, "Вся история")))
    tabs = "".join(
        f'<button type="button" data-iis-group="{html_mod.escape(g["key"], quote=True)}" '
        f'class="{"active" if g["key"] == "all" else ""}" '
        f'onclick="selectIISGroup(this.dataset.iisGroup)">{html_mod.escape(g["label"])}</button>'
        for g in groups)
    panels = "".join(build_iis_account_panel(
        g, pf, today, bond_schedules, bond_schedule_errors, dividends, period_days)
        for g in groups)
    return (
        '<div class="page-intro"><div><h2>ИИС отдельно от основного портфеля</h2>'
        '<p class="muted">Суммы в режиме «Все ИИС» складываются, бумаги разных счетов не объединяются.</p></div>'
        f'<label class="muted">Период результата <select id="iisPeriod" onchange="saveIISPeriod(this.value)">{options}</select></label></div>'
        f'<div class="subtabs iis-tabs" role="group" aria-label="Счета ИИС">{tabs}</div>'
        f'{panels}<details class="card"><summary>Ручные параметры ИИС и налоговые правила</summary>'
        f'{legacy_iis_card}</details>')


def build_html_content(today, amount, rows, cash, fee_pct, plan, reminders, history,
                       just_saved=False, iis_cfg=None, pf=None,
                       imoex=None, imoex_error=None, last_refresh=None,
                       key_rate=None, candles=None, fundamentals=None,
                       operations=None, ops_error=None, dividends=None,
                       dividends_error=None, bond_schedules=None,
                       bond_schedule_errors=None):
    all_active_rows = [r for r in rows if not r.get("zero")]
    main_rows = rows_for_contour(rows, "broker", pf)
    active_rows = rows_for_contour(all_active_rows, "broker", pf)
    total = sum(r["value"] for r in active_rows) + cash
    iis_total = sum(r["value"] for r in all_active_rows
                    if position_is_iis(r["pos"], pf)) + iis_cash(pf)
    all_total = sum(r["value"] for r in all_active_rows) + sum(cash_components(pf).values())
    profile = profile_settings(pf)
    if iis_cfg is None and pf:
        iis_cfg = pf.get("iis")
    cushion_target = profile["cushion_target"]
    iis_value = sum(r["value"] for r in all_active_rows
                    if position_is_iis(r["pos"], pf))
    iis_type = iis_info(iis_cfg, today)["type"]

    # Суммарный P&L по позициям, где указана средняя цена
    pnl_rows = [r for r in active_rows if r["pnl_rub"] is not None]
    total_pnl_html = ""
    if pnl_rows:
        sum_pnl = sum(r["pnl_rub"] for r in pnl_rows)
        sum_basis = sum(r["cost_basis"] for r in pnl_rows)
        sum_pct = (sum_pnl / sum_basis * 100) if sum_basis > 0 else 0.0
        cls = "up" if sum_pnl >= 0 else "down"
        sign = "+" if sum_pnl >= 0 else ""
        total_pnl_html = (
            f'<div class="delta {cls}">P&amp;L: {sign}{fmt(sum_pnl)} ₽ ({sign}{sum_pct:.1f}%)</div>'
        )

    by_class = {}
    for r in active_rows:
        q = r["q"]
        if q is None:
            cls = "Без котировки"
        elif q["secid"] == CASH_FUND:
            cls = "Денежный рынок (LQDT)"
        elif q["kind"] == "bond" and q["secid"].startswith("SU"):
            cls = "ОФЗ"
        elif q["kind"] == "bond":
            cls = "Корпоративные облигации"
        else:
            cls = "Акции и фонды"
        by_class[cls] = by_class.get(cls, 0) + r["value"]
    if cash > 0:
        by_class["Свободные деньги"] = by_class.get("Свободные деньги", 0) + cash
    class_items = sorted(by_class.items(), key=lambda x: -x[1])
    class_items = [i for i in class_items if i[1] > 0] or class_items

    by_sector = {}
    for r in active_rows:
        by_sector[r["sector"]] = by_sector.get(r["sector"], 0) + r["value"]
    sector_items = sorted(by_sector.items(), key=lambda x: -x[1])

    lqdt_value = sum(r["value"] for r in active_rows
                     if r["q"] and r["q"]["secid"] == CASH_FUND)
    liquid = cash + lqdt_value
    cushion_pct = min(100, liquid / cushion_target * 100) if cushion_target else 100

    legend = "".join(
        f'<div class="row"><span class="dot" style="background:'
        f'{PALETTE[i % len(PALETTE)]}"></span>{html_mod.escape(k)} — <b>{fmt(v)} ₽</b> '
        f'<span class="muted">({v / total:.1%})</span></div>'
        for i, (k, v) in enumerate(class_items)) if total else ""

    max_sec = sector_items[0][1] if sector_items else 1
    sec_bars = "".join(
        f'<div style="margin-bottom:10px"><div style="display:flex;'
        f'justify-content:space-between;font-size:13px"><span>{html_mod.escape(k)}</span>'
        f'<span class="muted">{fmt(v)} ₽ · {v / total:.1%}</span></div>'
        f'<div class="bar"><i style="width:{v / max_sec * 100:.1f}%;'
        f'background:{PALETTE[i % len(PALETTE)]}"></i></div></div>'
        for i, (k, v) in enumerate(sector_items)) if total else ""

    trs = []
    for r in sorted(main_rows, key=lambda x: (-x["value"], x["idx"])):
        pos, q, idx = r["pos"], r["q"], r["idx"]
        note = html_mod.escape(str(pos.get("note") or pos["query"]))
        acc = ('<span class="badge iis">ИИС</span>'
               if pos.get("account") == "iis" else "")
        qty_val = pos.get("qty", 0)
        avg_val = "" if r["avg_price"] is None else f"{r['avg_price']:g}"

        qty_cell = (
            f'<input class="qty-input server-only" type="number" step="any" min="0" '
            f'value="{qty_val}" onchange="updateQty({idx}, this)">'
            f'<noscript>{qty_val}</noscript>'
        )
        avg_cell = (
            f'<input class="avg-input server-only" type="number" step="any" min="0" '
            f'placeholder="—" value="{avg_val}" onchange="updateAvgPrice({idx}, this)">'
            f'<noscript>{avg_val or "—"}</noscript>'
        )
        if r["pnl_rub"] is not None:
            p_cls = "up" if r["pnl_rub"] >= 0 else "down"
            p_sign = "+" if r["pnl_rub"] >= 0 else ""
            pnl_cell = (f'<span class="{p_cls}"><b>{p_sign}{fmt(r["pnl_rub"])} ₽</b> '
                        f'<span style="font-size:12px">({p_sign}{r["pnl_pct"]:.1f}%)</span></span>')
        else:
            pnl_cell = '<span class="muted">—</span>'

        del_btn = (
            f'<button class="danger server-only" title="Удалить" '
            f'data-name="{html_mod.escape(str(pos.get("note") or pos["query"]), quote=True)}" '
            f'onclick="deletePos({idx}, this)">✕</button>'
        )
        # сектор: в серверном режиме — выпадающий список (можно переопределить
        # вручную, «авто» сбрасывает на определение по индексам MOEX)
        cur_sector = r.get("sector", "прочее")
        opts = ['<option value="">авто</option>'] + [
            f'<option value="{s}"{" selected" if s == cur_sector else ""}>{s}</option>'
            for s in SECTOR_OPTIONS]
        if cur_sector not in SECTOR_OPTIONS:
            opts.append(f'<option value="{html_mod.escape(cur_sector, quote=True)}" selected>'
                        f'{html_mod.escape(cur_sector)}</option>')
        sector_cell = (
            f'<select class="sector-select server-only" title="Сектор: авто — по индексам MOEX" '
            f'onchange="updateSector({idx}, this)">{"".join(opts)}</select>'
            f'<span class="offline-only">{html_mod.escape(cur_sector)}</span>'
            f'<noscript>{html_mod.escape(cur_sector)}</noscript>'
        )
        if q and not r.get("zero"):
            price = (f'{q["full_price"]:.2f} ₽ '
                     f'<span class="muted">({q["price_pct"]:.2f}% + НКД {q["nkd"]:.2f})</span>'
                     if q["kind"] == "bond" else f'{q["price"]:.2f} ₽')
            share = f'{r["value"] / total:.1%}' if total else "—"
            trs.append(
                f'<tr><td>{note}{acc}</td>'
                f'<td>{sector_cell}</td>'
                f'<td class="num">{qty_cell}</td>'
                f'<td class="num">{avg_cell}</td>'
                f'<td class="num">{price}</td>'
                f'<td class="num"><b>{fmt(r["value"])} ₽</b></td>'
                f'<td class="num">{pnl_cell}</td>'
                f'<td class="num muted">{share}</td>'
                f'<td class="num server-only">{del_btn}</td></tr>')
        elif r.get("zero"):
            trs.append(
                f'<tr style="opacity:.6"><td>{note}{acc}</td>'
                f'<td>{sector_cell}</td>'
                f'<td class="num">{qty_cell}</td>'
                f'<td class="num">{avg_cell}</td>'
                f'<td class="num muted">—</td>'
                f'<td class="num muted">0 ₽</td>'
                f'<td class="num muted">—</td>'
                f'<td class="num muted">0%</td>'
                f'<td class="num server-only">{del_btn}</td></tr>')
        else:
            err = html_mod.escape(r.get("error", ""))
            trs.append(
                f'<tr style="opacity:.5"><td>{note}{acc}</td>'
                f'<td>{sector_cell}</td>'
                f'<td class="num">{qty_cell}</td>'
                f'<td class="num">{avg_cell}</td>'
                f'<td colspan="4" class="muted">нет котировки ({err})</td>'
                f'<td class="num server-only">{del_btn}</td></tr>')

    # строка кэша видна всегда, даже при нуле; сумма правится прямо в строке
    cash_share = f'{cash / total:.1%}' if total else "—"
    cash_input = (
        f'<input class="qty-input server-only" type="number" step="any" min="0" '
        f'value="{cash:.0f}" title="Введите сумму и нажмите Enter" '
        f'onchange="updateCashVal(this)">'
        f'<noscript>{fmt(cash)} ₽</noscript>'
        f'<span class="offline-only"><b>{fmt(cash)} ₽</b></span>'
    )
    trs.append(
        f'<tr><td>💵 Свободные деньги <span class="badge">кэш</span></td>'
        f'<td class="muted">кэш</td><td class="num muted">—</td><td class="num muted">—</td>'
        f'<td class="num muted">—</td>'
        f'<td class="num">{cash_input}</td>'
        f'<td class="num muted">—</td>'
        f'<td class="num muted">{cash_share}</td>'
        f'<td class="num server-only"></td></tr>')

    positions_table = (
        '<div class="muted scroll-hint">Таблицу можно прокрутить по горизонтали →</div>'
        '<div class="table-scroll"><table class="positions-main"><thead><tr><th>Бумага</th>'
        '<th>Сектор</th><th class="num">Кол-во</th><th class="num">Ср. цена</th>'
        '<th class="num">Цена</th><th class="num">Стоимость</th><th class="num">P&amp;L</th>'
        '<th class="num">Доля</th><th class="num server-only"></th></tr></thead><tbody>'
        f'{"".join(trs)}</tbody></table></div>')

    spent = sum(c for _, _, c in plan)
    plan_html = "".join(
        f'<div class="step"><span class="tag" style="background:'
        f'{TAG_COLORS.get(step, "#94a3b8")}22;color:'
        f'{TAG_COLORS.get(step, "#94a3b8")}">{html_mod.escape(step)}</span>'
        f'<span>{html_mod.escape(text)}</span>'
        + (f'<span class="cost">{fmt(cost)} ₽</span>' if cost else "")
        + "</div>"
        for step, text, cost in plan)

    coupons_html = build_coupons_section(all_active_rows, iis_type=iis_type)
    dividends_html = build_dividends_card(all_active_rows, dividends or [], dividends_error)
    bond_planning_html = build_bond_planning_section(
        all_active_rows, bond_schedules or {}, bond_schedule_errors or {}, dividends or [],
        dividends_error, today, all_total)
    iis_card_html = build_iis_card(iis_cfg, today, iis_value)
    iis_section_html = build_iis_section(
        rows, pf, today, bond_schedules, bond_schedule_errors, dividends, iis_card_html)
    last_snapshot = None
    if history:
        try:
            last_snapshot = datetime.datetime.fromisoformat(history[-1][0])
        except Exception:
            last_snapshot = None
    profile_html = build_profile_card(
        profile, schedule=schedule_settings(pf),
        last_snapshot=last_snapshot, last_refresh=last_refresh)
    advice = allocation_advice(main_rows, cash, profile, iis_cfg=iis_cfg)
    advice_html = "".join(f"<li>{html_mod.escape(item)}</li>" for item in advice)
    main_profile = dict(profile)
    main_flows = flows_for_contour(profile["flows"], "broker", pf)
    main_flow_ids = {id(flow) for flow in main_flows}
    main_profile["flows"] = [dict(flow, _pf_index=idx)
                             for idx, flow in enumerate(profile["flows"])
                             if id(flow) in main_flow_ids]
    benchmark_html = build_benchmark_section(history, main_profile, imoex or {}, imoex_error,
                                             key_rate=key_rate)
    candles_html = build_candles_card(active_rows, candles or {})
    fundamentals_html = build_fundamentals_card(fundamentals or [])
    broker_html = build_broker_card(pf)
    ops_days = int(((pf or {}).get("tinvest") or {}).get("ops_days", 90))
    deals_html = build_deals_card(operations or [], (pf or {}).get("deals") or [],
                                  ops_error, days=ops_days)
    key_rate_card = ""
    if key_rate:
        kr_date = date_ru(key_rate["date"])
        key_rate_card = (
            f'<div class="card"><h2>Ключевая ставка ЦБ</h2>'
            f'<div class="big" style="color:#fbbf24">{key_rate["rate"]:.2f}%</div>'
            f'<div class="muted">на {kr_date} · безрисковый ориентир '
            f'(вклады, короткие ОФЗ). Портфель должен обыгрывать её '
            f'на длинном горизонте.</div></div>')
    delta_html = build_delta_html(total, history, just_saved=just_saved)
    hist_points = [(ts, total_) for ts, total_ in history]  # полная дата для подсказок
    history_html = line_svg(hist_points)
    snapshot_rows = ""
    history_totals = dict(history)
    for run_id, ts, snap_total, snap_cash in load_snapshots():
        snap_total = history_totals.get(ts, snap_total)
        ts_label = datetime_ru(ts, seconds=True)
        snapshot_rows += (
            f'<tr><td>{html_mod.escape(str(ts_label))}</td>'
            f'<td class="num">{fmt(snap_total)} ₽</td>'
            f'<td class="num muted">{fmt(snap_cash)} ₽</td>'
            f'<td class="num server-only"><button class="danger" '
            f'onclick="deleteSnapshot({int(run_id)})" '
            f'title="Удалить ошибочный снимок">✕</button></td></tr>')
    history_management = ""
    if snapshot_rows:
        history_management = (
            '<details style="margin-top:10px"><summary>Снимки: удалить ошибочный '
            '(например, с задвоенной суммой)</summary>'
            '<div class="muted" style="margin:6px 0">Удаление меняет только историю '
            'и расчёт доходности, текущий портфель не затрагивается. Действие '
            'необратимо.</div><table><tr><th>Дата и время</th>'
            '<th class="num">Стоимость</th><th class="num">Кэш</th>'
            '<th class="server-only"></th></tr>' + snapshot_rows + '</table></details>')
    rem_html = "".join(f"<li>{html_mod.escape(r)}</li>" for r in reminders)

    warn = ""
    oil = by_sector.get("нефтегаз", 0) / total if total else 0
    if oil > profile["max_sector_weight"]:
        warn = (f'<div class="warn">⚠ Нефтегаз занимает {oil:.1%} портфеля '
                f'при лимите {profile["max_sector_weight"]:.0%} — новыми деньгами '
                f'не докупать, разбавлять другими покупками.</div>')

    main_performance = modified_dietz_for_history(history, main_profile["flows"], today=today)
    main_performance_html = (
        f'{main_performance["portfolio_total"]:+.2f}%' if main_performance.get("ok") else "—")
    main_paper = total - cash
    history_note = (
        'Сравнение построено по единому основному контуру из run_items: старые позиции ИИС '
        'исключены задним числом, поэтому на дате перехода нет искусственного обвала. '
        'В старых снимках кэш относится к основному счёту; раздельный кэш ИИС доступен '
        'с первого снимка новой версии.')

    return f"""<!DOCTYPE html>
<html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="data:,">
<title>Инвест-дашборд · {today:%d-%m-%Y}</title><style>{CSS}</style></head>
<body>
<a class="skip-link" href="#content">К содержимому</a>
<nav class="section-nav" aria-label="Разделы дашборда">
  <div class="brand"><strong>Мой капитал</strong><span>инвест-дашборд</span></div>
  <div class="nav-links">
    <a href="#overview" data-section="overview">Обзор</a>
    <a href="#portfolio" data-section="portfolio">Основной портфель</a>
    <a href="#iis" data-section="iis">ИИС</a>
    <a href="#goals" data-section="goals">План и цели</a>
    <a href="#payments" data-section="payments">Выплаты и лестница</a>
    <a href="#history" data-section="history">История и настройки</a>
  </div>
  <p class="nav-note">Спокойный учёт. Счета и потоки раздельно.</p>
</nav>
<div id="app" class="wrap">
<div class="topbar" id="content">
  <div><h1 id="sectionTitle">Обзор</h1>
    <div class="sub">Обновлено {datetime.datetime.now():%d-%m-%Y %H:%M:%S} ·
    данные MOEX ISS · снимков в базе: {len(history)}</div></div>
  <div class="controls server-only">
    <button class="primary" onclick="refreshQuotes(this)">Обновить данные</button>
    <select id="autoSelect" onchange="setAutoRefresh(parseInt(this.value,10))" title="Автообновление данных">
      <option value="0">Авто: выкл</option><option value="60">Авто: 1 мин</option>
      <option value="300">Авто: 5 мин</option><option value="900">Авто: 15 мин</option>
    </select>
    <button onclick="saveSnapshot(this)">Снимок в БД</button>
  </div>
</div>

<section class="page" id="page-overview" data-title="Обзор">
  <div class="page-intro"><div><h2>Ваши деньги под контролем</h2>
    <p class="muted">Общий итог и быстрый переход к каждому контуру.</p></div></div>
  <div class="hero-card"><span class="muted">Капитал на всех счетах</span>
    <div class="hero-value">{fmt(all_total)} ₽</div>
    <span class="muted">Бумаги и свободные деньги. Пополнения не считаются доходом.</span></div>
  <div class="grid g2">
    <a class="card account-card" href="#portfolio"><h2>Основной портфель</h2>
      <div class="big">{fmt(total)} ₽</div>{total_pnl_html}{delta_html}
      <p class="muted">Бумаги {fmt(main_paper)} ₽ · кэш {fmt(cash)} ₽</p></a>
    <a class="card account-card iis-accent" href="#iis"><h2>ИИС</h2>
      <div class="big">{fmt(iis_total)} ₽</div>
      <p class="muted">Бумаги {fmt(iis_value)} ₽ · кэш {fmt(iis_cash(pf))} ₽</p>
      <p class="muted">Позиции разных ИИС не объединяются.</p></a>
  </div>
  <div class="grid g4">
    <div class="card metric"><h2>Подушка · основной контур</h2><div class="big">{fmt(liquid)} ₽</div>
      <div class="bar"><i style="width:{cushion_pct:.0f}%;background:#34d399"></i></div>
      <p class="muted">{cushion_pct:.0f}% цели {fmt(cushion_target)} ₽ · LQDT + кэш</p></div>
    <div class="card metric"><h2>План на месяц</h2><div class="big">{fmt(spent)} ₽</div>
      <p class="muted">Из новых {fmt(amount)} ₽. Основной план и отдельная строка ИИС.</p>
      <a href="#goals">Открыть план</a></div>
    <div class="card metric"><h2>Доходность основного</h2><div class="big">{main_performance_html}</div>
      <p class="muted">Modified Dietz за доступный период до 12 месяцев.</p></div>
    {key_rate_card}
  </div>{warn}
</section>

<section class="page" id="page-portfolio" data-title="Основной портфель" hidden>
  <div class="page-intro"><div><h2>Основной портфель</h2>
    <p class="muted">Обычные счёта и ручные позиции broker. ИИС сюда не входит.</p></div></div>
  <div class="grid g4">
    <div class="card metric"><h2>Стоимость с кэшем</h2><div class="big">{fmt(total)} ₽</div>{total_pnl_html}</div>
    <div class="card metric"><h2>Свободные деньги</h2><div class="big">{fmt(cash)} ₽</div>
      <div class="inline-form server-only"><input id="cashInput" type="number" step="any" min="0" value="{cash:.0f}">
      <button onclick="updateCash()">Сохранить</button></div></div>
    <div class="card metric"><h2>Доходность за 12 мес</h2><div class="big">{main_performance_html}</div>
      <p class="muted">Пополнения не считаются прибылью.</p></div>
  </div>
  <div class="grid g2">
    <div class="card"><h2>Структура портфеля</h2><div class="allocation">
      {donut_svg(class_items)}<div class="legend">{legend}</div></div></div>
    <div class="card"><h2>Сектора</h2>{sec_bars}</div>
  </div>
  <div class="card"><h2>Базовые рекомендации</h2><ul class="rem">{advice_html}</ul></div>
  <div class="card"><h2>Позиции основного контура</h2>{positions_table}
    <form class="inline-form server-only" onsubmit="addPos(event)">
      <input id="addQuery" placeholder="Тикер / ISIN (напр. SBER)" required>
      <input id="addQty" type="number" step="any" min="0" placeholder="Кол-во" required>
      <input id="addAvgPrice" type="number" step="any" min="0" placeholder="Ср. цена (₽)">
      <select id="addAccount"><option value="broker">Обычный счёт</option><option value="iis">Ручной ИИС</option></select>
      <input id="addNote" placeholder="Название (пусто = с MOEX)">
      <button type="submit" class="primary">Добавить позицию</button></form></div>
  {candles_html}{fundamentals_html}
</section>

<section class="page" id="page-iis" data-title="ИИС" hidden>{iis_section_html}</section>

<section class="page" id="page-goals" data-title="План и цели" hidden>
  <div class="page-intro"><div><h2>План и цели</h2>
    <p class="muted">Новые деньги распределяются по основному контуру; взнос ИИС остаётся отдельным шагом.</p></div></div>
  <div class="grid g3">
    <div class="card"><h2>Новые деньги</h2><div class="big">{fmt(amount)} ₽</div>
      <div class="server-only"><input id="amountInput" class="amount-input" type="number" step="any" min="0" value="{amount:.0f}">
      <button onclick="updateAmount()">Пересчитать</button></div></div>
    <div class="card"><h2>К покупке по плану</h2><div class="big">{fmt(spent)} ₽</div>
      <p class="muted">План — порядок действий, а не торговый сигнал.</p></div>
    <div class="card"><h2>Комиссия в расчёте</h2><div class="big">{fee_pct:g}%</div>
      <div class="inline-form server-only"><input id="feeInput" type="number" step="0.01" min="0" max="10" value="{fee_pct:g}">
      <button onclick="updateFee()">Сохранить</button></div></div>
  </div>
  <div class="card"><h2>План на {fmt(amount)} ₽</h2><div class="plan">{plan_html}</div></div>
  <div class="card"><h2>Напоминания</h2><ul class="rem">{rem_html}</ul></div>
</section>

<section class="page" id="page-payments" data-title="Выплаты и лестница" hidden>
  <div class="page-intro"><div><h2>Выплаты и лестница</h2>
    <p class="muted">Общий контур: основной портфель и ИИС с подписями. Налоговый режим учитывается по каждой позиции.</p></div></div>
  <div class="card"><h2>Купоны по облигациям</h2>{coupons_html}</div>
  <div class="card"><h2>Дивиденды и общий пассивный доход</h2>{dividends_html}</div>
  {bond_planning_html}
</section>

<section class="page" id="page-history" data-title="История и настройки" hidden>
  <div class="page-intro"><div><h2>История и настройки</h2>
    <p class="muted">Результат основного контура, операции всех выбранных счетов и локальные данные.</p></div></div>
  <div class="info-note">{history_note}</div>
  {benchmark_html}
  {deals_html}
  <div class="card"><h2>История стоимости основного портфеля</h2>{history_html}{history_management}</div>
  <details class="card settings-block" open><summary><h2>Синхронизация с брокером</h2></summary>{broker_html}</details>
  <details class="card settings-block"><summary><h2>Профиль, лимиты и автоматика</h2></summary>{profile_html}</details>
</section>

<div class="footer">Калькулятор дисциплины, а не индивидуальная
инвестрекомендация · котировки MOEX ISS · портфель.db</div>
</div>
<div id="toast" class="toast" role="status" aria-live="polite"></div>
<script>{CLIENT_JS}</script>
</body></html>"""


def render_html(today, amount, rows, cash, fee_pct, plan, reminders, history,
                just_saved=False, iis_cfg=None, pf=None,
                imoex=None, imoex_error=None, last_refresh=None, key_rate=None,
                candles=None, fundamentals=None, operations=None, ops_error=None,
                dividends=None, dividends_error=None, bond_schedules=None,
                bond_schedule_errors=None):
    content = build_html_content(today, amount, rows, cash, fee_pct, plan,
                                 reminders, history, just_saved=just_saved,
                                 iis_cfg=iis_cfg, pf=pf,
                                 imoex=imoex, imoex_error=imoex_error,
                                 last_refresh=last_refresh, key_rate=key_rate,
                                 candles=candles, fundamentals=fundamentals,
                                 operations=operations, ops_error=ops_error,
                                 dividends=dividends, dividends_error=dividends_error,
                                 bond_schedules=bond_schedules,
                                 bond_schedule_errors=bond_schedule_errors)
    HTML_FILE.write_text(content, encoding="utf-8")
    return HTML_FILE, content


# ---------------------------------------------------------------------------
# Свечи MOEX: доходность 3/6/12 мес, просадка от максимума, волатильность
# ---------------------------------------------------------------------------
_CANDLES_CACHE = {}   # secid -> (datetime, metrics | None)
_BOARD_CACHE = {}     # secid -> (engine, market, board)


def _candles_for(secid, kind):
    """Дневные свечи за ~400 дней: список (дата, close, high)."""
    if secid not in _BOARD_CACHE:
        _BOARD_CACHE[secid] = primary_board(secid)
    engine, market, board = _BOARD_CACHE[secid]
    till = datetime.date.today()
    start = till - datetime.timedelta(days=400)
    data = http_get_json(
        f"{ISS}/engines/{engine}/markets/{market}/boards/{board}/securities/{secid}/candles.json",
        {"from": start.isoformat(), "till": till.isoformat(), "interval": 24,
         "iss.meta": "off", "candles.columns": "begin,close,high"})
    out = []
    for begin, close, high in data["candles"]["data"]:
        if close is None:
            continue
        out.append((datetime.date.fromisoformat(begin[:10]),
                    float(close), float(high or close)))
    return out


def _candle_metrics(candles):
    if len(candles) < 30:
        return None
    last_date, last_close, _ = candles[-1]

    def ret(days):
        target = last_date - datetime.timedelta(days=days)
        base = None
        for dt, close, _ in candles:  # последнее закрытие не позже target
            if dt <= target:
                base = close
            else:
                break
        if not base:
            base = candles[0][1]
        return (last_close / base - 1) * 100 if base else None

    year = [c for c in candles if c[0] >= last_date - datetime.timedelta(days=365)]
    max_high = max(h for _, _, h in year) if year else last_close
    drawdown = (last_close / max_high - 1) * 100 if max_high else None
    import math
    import statistics
    logrets = [math.log(b[1] / a[1]) for a, b in zip(candles, candles[1:]) if a[1] > 0]
    vol = statistics.pstdev(logrets) * math.sqrt(252) * 100 if len(logrets) > 10 else None
    return {"r3m": ret(91), "r6m": ret(182), "r12m": ret(365),
            "drawdown": drawdown, "vol": vol, "last_date": last_date.isoformat()}


def load_candles_metrics(rows):
    """Метрики по активным позициям с котировками; кэш 12 часов, сбои молчаливы."""
    result = {}
    jobs = {}
    for r in rows:
        q = r.get("q")
        if not q or r.get("zero"):
            continue
        secid = q["secid"]
        cached = _CANDLES_CACHE.get(secid)
        if cached and datetime.datetime.now() - cached[0] < datetime.timedelta(hours=12):
            result[secid] = cached[1]
        else:
            jobs[secid] = q["kind"]

    def work(secid, kind):
        try:
            return secid, _candle_metrics(_candles_for(secid, kind))
        except Exception:
            return secid, None

    if jobs:
        with ThreadPoolExecutor(max_workers=6) as pool:
            futures = [pool.submit(work, s, k) for s, k in jobs.items()]
            for fut in as_completed(futures):
                secid, metrics = fut.result()
                _CANDLES_CACHE[secid] = (datetime.datetime.now(), metrics)
                result[secid] = metrics
    return result


def build_candles_card(rows, metrics):
    """Таблица динамики позиций по свечам. Это контекст, а не прогноз."""
    def cell(value, inverse=False):
        if value is None:
            return '<td class="num muted">—</td>'
        cls = "up" if value >= 0 else "down"
        return f'<td class="num {cls}">{value:+.1f}%</td>'

    body = ""
    for r in sorted(rows, key=lambda x: -x["value"]):
        q = r.get("q")
        if not q or r.get("zero"):
            continue
        m = metrics.get(q["secid"])
        if not m:
            continue
        name = html_mod.escape(str(r["pos"].get("note") or q["name"]))
        vol = f'{m["vol"]:.0f}%' if m["vol"] is not None else "—"
        body += (f'<tr><td>{name}</td>{cell(m["r3m"])}{cell(m["r6m"])}{cell(m["r12m"])}'
                 f'{cell(m["drawdown"])}<td class="num muted">{vol}</td></tr>')
    if not body:
        return ('<div class="card"><h2>Динамика позиций (свечи MOEX)</h2>'
                '<p class="muted">Нет данных по свечам (история короткая или источник '
                'недоступен). Карточка заполнится при следующем обновлении.</p></div>')
    return (
        '<div class="card"><h2>Динамика позиций (свечи MOEX)</h2>'
        '<table><tr><th>Бумага</th><th class="num">3 мес</th><th class="num">6 мес</th>'
        '<th class="num">12 мес</th><th class="num">От макс. за год</th>'
        '<th class="num">Волатильность, год</th></tr>' + body + '</table>'
        '<div class="muted" style="margin-top:8px">Доходность — по дневным закрытиям, '
        'без дивидендов/купонов. «От максимума» — насколько текущая цена ниже годового пика. '
        'Волатильность — годовой разброс дневных колебаний: чем выше, тем «нервнее» бумага. '
        'Это контекст прошлого, а не прогноз.</div></div>')
# ---------------------------------------------------------------------------
# Т-Инвестиции OpenAPI v2 (REST, read-only токен): позиции, кэш, операции
# ---------------------------------------------------------------------------
TINVEST_API = "https://invest-public-api.tbank.ru/rest"
_TINVEST_INSTR_CACHE = {}  # instrumentUid -> {query, name, kind, ticker, figi}
_DIVIDEND_FIGI_CACHE = {}  # SECID MOEX -> FIGI Т-Инвестиций
_DIVIDENDS_CACHE = {}      # (FIGI, from, to) -> (datetime, события)

TINVEST_OP_LABELS = {
    "OPERATION_TYPE_BUY": "Покупка", "OPERATION_TYPE_SELL": "Продажа",
    "OPERATION_TYPE_COUPON": "Купон", "OPERATION_TYPE_DIVIDEND": "Дивиденды",
    "OPERATION_TYPE_BROKER_FEE": "Комиссия брокера",
    "OPERATION_TYPE_SERVICE_FEE": "Комиссия сервиса",
    "OPERATION_TYPE_INPUT": "Пополнение", "OPERATION_TYPE_OUTPUT": "Вывод",
    "OPERATION_TYPE_TAX": "Налог", "OPERATION_TYPE_DIV_TAX": "Налог с дивидендов",
    "OPERATION_TYPE_DIVIDEND_TAX": "Налог с дивидендов",
    "OPERATION_TYPE_ACCRUING": "Начисление", "OPERATION_TYPE_OVERNIGHT": "Овернайт",
}
TINVEST_OPERATIONS_METHOD = (
    "tinkoff.public.invest.api.contract.v1.OperationsService/GetOperationsByCursor")
TINVEST_OPERATIONS_MAX_PAGES = 100


_TINVEST_SSL_HELP = (
    "API Т-Инвестиций использует цепочку НУЦ Минцифры РФ — её нет "
    "в стандартном наборе сертификатов Python. Устанавливать сертификат "
    "в Windows НЕ нужно. Как исправить локально:\n"
    "  1) Скачайте «Russian Trusted Root CA» с официальной страницы "
    "https://www.gosuslugi.ru/tls.\n"
    "  2) Сохраните скачанный .cer как минцифры.cer (или минцифры.pem, если "
    "скачали PEM) в папку со скриптом. Конвертировать файл не нужно. "
    "Не открывайте и не устанавливайте его в хранилище Windows.\n"
    "  3) Перезапустите скрипт. В консоли появится «Сертификат только для "
    "API Т-Инвестиций: ...». Доверие действует только на запросы к "
    "invest-public-api.tbank.ru, а не на браузер, MOEX и другие сайты.\n"
    "  Если это не поможет — проверьте антивирус/VPN с проверкой HTTPS. "
    "Отключать проверку SSL не требуется.")


def _tinvest_request(method, payload, token):
    url = f"{TINVEST_API}/{method}"
    req = urllib.request.Request(
        url, data=json.dumps(payload).encode("utf-8"),
        headers={"Authorization": f"Bearer {token}",
                 "Content-Type": "application/json",
                 "User-Agent": "invest-planner/1.4"}, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=25,
                                    context=_tinvest_ssl_context()) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except Exception as e:
        reason = getattr(e, "reason", e)
        if ("CERTIFICATE_VERIFY_FAILED" in str(e)
                or "certificate verify failed" in str(reason)):
            raise RuntimeError(_TINVEST_SSL_HELP) from e
        raise


def _money(value):
    """Деньги Т-Инвестиций {units, nano} -> float."""
    if not value:
        return 0.0
    return float(value.get("units", 0)) + float(value.get("nano", 0)) / 1e9


def _tinvest_operation_type(op):
    return str(op.get("type") or op.get("operationType") or "")


def _tinvest_operation_label(otype):
    if otype in TINVEST_OP_LABELS:
        return TINVEST_OP_LABELS[otype]
    readable = str(otype or "").replace("OPERATION_TYPE_", "").replace("_", " ").strip()
    return readable.capitalize() if readable else "Операция"


def _tinvest_operation_executed(op):
    state = op.get("state")
    if isinstance(state, str):
        return state.strip().upper() in ("1", "OPERATION_STATE_EXECUTED")
    return state == 1


def _tinvest_operations_by_cursor(account_id, token, from_dt, to_dt,
                                  max_pages=TINVEST_OPERATIONS_MAX_PAGES):
    operations = []
    cursor = ""
    seen_cursors = {cursor}
    warning = None
    for _ in range(max_pages):
        payload = {"accountId": account_id, "from": from_dt, "to": to_dt,
                   "limit": 1000, "state": "OPERATION_STATE_EXECUTED"}
        if cursor:
            payload["cursor"] = cursor
        data = _tinvest_request(TINVEST_OPERATIONS_METHOD, payload, token)
        operations.extend(op for op in data.get("items") or []
                          if _tinvest_operation_executed(op))
        next_cursor = str(data.get("nextCursor") or "").strip()
        if not next_cursor:
            break
        if next_cursor in seen_cursors:
            warning = ("История операций неполная: брокер повторил cursor. "
                       "Повторите запрос позже или сократите период.")
            print(f"[!] Т-Инвестиции: {warning}")
            break
        seen_cursors.add(next_cursor)
        cursor = next_cursor
    else:
        warning = (f"История операций неполная: получено {max_pages} страниц, "
                   "но брокер вернул ещё nextCursor. Повторите запрос позже "
                   "или сократите период.")
        print(f"[!] Т-Инвестиции: {warning}")
    return operations, warning


def _tinvest_flow_key(flow, legacy_account_id=None):
    date = str(flow.get("date") or "")[:10]
    if not date:
        return None
    try:
        return (_flow_account_key(flow, legacy_account_id), date,
                round(float(flow.get("amount") or 0), 2))
    except (TypeError, ValueError):
        return None


def _dedupe_tinvest_flows(flows, legacy_account_id=None):
    unique = []
    seen = set()
    removed = 0
    for flow in flows:
        key = (_tinvest_flow_key(flow, legacy_account_id)
               if flow.get("source") == "tinvest" else None)
        if key is not None and key in seen:
            removed += 1
            continue
        unique.append(flow)
        if key is not None:
            seen.add(key)
    return unique, removed


def tinvest_instrument(uid, token):
    if uid not in _TINVEST_INSTR_CACHE:
        data = _tinvest_request(
            "tinkoff.public.invest.api.contract.v1.InstrumentsService/GetInstrumentBy",
            {"idType": "INSTRUMENT_ID_TYPE_UID", "id": uid}, token)
        ins = data.get("instrument", {})
        kind = {"share": "stock", "etf": "stock", "bond": "bond"}.get(
            ins.get("instrumentType"), "stock")
        query = ins.get("isin") if kind == "bond" and ins.get("isin") else ins.get("ticker")
        if kind == "bond" and ins.get("isin"):
            # Приводим ISIN брокера к SECID MOEX. Это одновременно чинит
            # котировки ОФЗ и позволяет совпасть с ручной позицией SU...,
            # чтобы после синхронизации не было второй строки той же бумаги.
            try:
                secid, _ = search_secid(ins["isin"])
                if secid:
                    query = secid
            except Exception:
                pass  # оставим ISIN: get_quote() тоже умеет его разрешать
        _TINVEST_INSTR_CACHE[uid] = {
            "query": query or uid, "name": ins.get("name") or query or uid,
            "kind": kind, "ticker": ins.get("ticker", ""),
            "figi": ins.get("figi", "")}
    return _TINVEST_INSTR_CACHE[uid]


def _position_query_key(pos):
    return str(pos.get("query") or "").strip().upper()


def tinvest_account_type_label(account):
    return {
        "ACCOUNT_TYPE_BROKER": "Обычный счёт",
        "ACCOUNT_TYPE_IIS": "ИИС",
        "ACCOUNT_TYPE_INVEST_BOX": "Инвесткопилка",
    }.get(str((account or {}).get("type") or ""), "Другой счёт")


def tinvest_accounts(pf, token=None):
    """Получает и сохраняет метаданные счетов, не выбирая их за пользователя."""
    cfg = pf.setdefault("tinvest", {})
    token = token or cfg.get("token") or os.environ.get("TINVEST_TOKEN")
    if not token:
        raise ValueError("Не задан токен Т-Инвестиций (read-only)")
    data = _tinvest_request(
        "tinkoff.public.invest.api.contract.v1.UsersService/GetAccounts", {}, token)
    accounts = []
    for raw in data.get("accounts") or []:
        account_id = str(raw.get("id") or "")
        if not account_id:
            continue
        account_type = str(raw.get("type") or "")
        accounts.append({
            "id": account_id,
            "name": str(raw.get("name") or f"Счёт {account_id}"),
            "type": account_type,
            "type_label": tinvest_account_type_label(raw),
            "is_iis": account_type == "ACCOUNT_TYPE_IIS",
            "openedDate": str(raw.get("openedDate") or ""),
            "status": str(raw.get("status") or ""),
        })
    if not accounts:
        raise ValueError("Токен принят, но счетов не видно")
    cfg["accounts"] = accounts
    known = {a["id"] for a in accounts}
    selected = [str(a) for a in cfg.get("selected_account_ids") or [] if str(a) in known]
    legacy = str(cfg.get("account_id") or "")
    if not selected and legacy in known:
        selected = [legacy]
    cfg["selected_account_ids"] = selected
    return accounts


def _selected_account_ids(cfg):
    selected = [str(a) for a in cfg.get("selected_account_ids") or [] if str(a)]
    legacy = str(cfg.get("account_id") or "")
    if not selected and legacy:
        selected = [legacy]
    return list(dict.fromkeys(selected))


def _tinvest_account_meta(cfg, account_id):
    for account in cfg.get("accounts") or []:
        if str(account.get("id")) == str(account_id):
            normalized = dict(account)
            normalized["is_iis"] = bool(account.get("is_iis")) or \
                account.get("type") == "ACCOUNT_TYPE_IIS"
            normalized.setdefault("name", f"Счёт {account_id}")
            normalized.setdefault("type_label", tinvest_account_type_label(account))
            return normalized
    return {"id": str(account_id), "name": f"Счёт {account_id}",
            "type": "ACCOUNT_TYPE_BROKER", "type_label": "Обычный счёт",
            "is_iis": False, "openedDate": ""}


def _owned_tinvest_position(pos, account_id, cfg):
    if pos.get("source") != "tinvest":
        return False
    if str(pos.get("account_id") or "") == str(account_id):
        return True
    legacy = str(cfg.get("account_id") or "")
    return (not pos.get("account_id") and str(account_id) == legacy
            and pos.get("account", "broker") in ("broker", f"tinvest:{legacy}"))


def _payment_batches(cfg, account_id, now):
    meta = _tinvest_account_meta(cfg, account_id)
    opened = str(meta.get("openedDate") or "")
    try:
        start = datetime.datetime.fromisoformat(opened.replace("Z", "+00:00"))
        if start.tzinfo is None:
            start = start.replace(tzinfo=datetime.timezone.utc)
    except (ValueError, TypeError):
        start = now - datetime.timedelta(days=400)
    batches = []
    while start < now:
        end = min(now, start + datetime.timedelta(days=365))
        batches.append((start.isoformat(), end.isoformat()))
        start = end
    return batches or [((now - datetime.timedelta(days=400)).isoformat(), now.isoformat())]


def tinvest_payment_history(pf, account_id, token=None, force=False):
    """Исполненные купоны/дивиденды с годовыми батчами и кэшем в JSON."""
    cfg = pf.setdefault("tinvest", {})
    token = token or cfg.get("token") or os.environ.get("TINVEST_TOKEN")
    if not token:
        return [], "Нет read-only токена"
    caches = cfg.setdefault("payments_cache", {})
    cached = caches.get(str(account_id)) or {}
    cached_at = None
    try:
        cached_at = datetime.datetime.fromisoformat(str(cached.get("cached_at") or ""))
    except ValueError:
        pass
    if (not force and cached_at
            and datetime.datetime.now() - cached_at < datetime.timedelta(hours=12)):
        return list(cached.get("items") or []), cached.get("warning")

    now = datetime.datetime.now(datetime.timezone.utc)
    payments = []
    warnings = []
    seen = set()
    for from_dt, to_dt in _payment_batches(cfg, account_id, now):
        operations, warning = _tinvest_operations_by_cursor(
            account_id, token, from_dt, to_dt)
        if warning:
            warnings.append(warning)
        for op in operations:
            otype = _tinvest_operation_type(op)
            if otype not in ("OPERATION_TYPE_COUPON", "OPERATION_TYPE_DIVIDEND"):
                continue
            item = {
                "id": op.get("id") or "", "date": op.get("date", "")[:10],
                "type": otype, "amount": abs(_money(op.get("payment"))),
                "instrumentUid": op.get("instrumentUid") or "",
                "figi": op.get("figi") or "",
                "account_key": f"tinvest:{account_id}",
            }
            key = (item["id"], item["date"], round(item["amount"], 2),
                   item["instrumentUid"])
            if key in seen:
                continue
            seen.add(key)
            payments.append(item)
    payments.sort(key=lambda item: item["date"])
    warning = " ".join(dict.fromkeys(warnings)) or None
    caches[str(account_id)] = {
        "cached_at": datetime.datetime.now().isoformat(timespec="seconds"),
        "items": payments, "warning": warning,
    }
    return payments, warning


def tinvest_cached_payments(pf, account_keys=None):
    cfg = (pf or {}).get("tinvest") or {}
    allowed = set(account_keys) if account_keys is not None else None
    result = []
    for account_id, cache in (cfg.get("payments_cache") or {}).items():
        key = f"tinvest:{account_id}"
        if allowed is not None and key not in allowed:
            continue
        result.extend(cache.get("items") or [])
    return result


def tinvest_sync(pf, token=None):
    """Синхронизирует каждый выбранный счёт независимо от остальных."""
    cfg = pf.setdefault("tinvest", {})
    token = token or cfg.get("token") or os.environ.get("TINVEST_TOKEN")
    if not token:
        raise ValueError("Не задан токен Т-Инвестиций (read-only)")
    if not cfg.get("accounts"):
        try:
            tinvest_accounts(pf, token)
        except Exception:
            if not cfg.get("account_id"):
                raise
    selected = _selected_account_ids(cfg)
    if not selected:
        raise ValueError("Выберите хотя бы один счёт для синхронизации")
    cfg["selected_account_ids"] = selected
    if not cfg.get("account_id"):
        cfg["account_id"] = selected[0]
    if not cfg.get("primary_account_id"):
        for account_id in selected:
            if not _tinvest_account_meta(cfg, account_id).get("is_iis"):
                cfg["primary_account_id"] = account_id
                break

    total_positions = total_cash = flows_added = 0
    removed_duplicates = flows_duplicates_removed = 0
    warnings = []
    synced_accounts = []
    cash_by_account = cfg.setdefault("cash_by_account", {})
    now = datetime.datetime.now(datetime.timezone.utc)

    for account_id in selected:
        meta = _tinvest_account_meta(cfg, account_id)
        portfolio = _tinvest_request(
            "tinkoff.public.invest.api.contract.v1.OperationsService/GetPortfolio",
            {"accountId": account_id}, token)
        positions = _tinvest_request(
            "tinkoff.public.invest.api.contract.v1.OperationsService/GetPositions",
            {"accountId": account_id}, token)

        previous = list(pf.get("positions") or [])
        preserved = [p for p in previous if not _owned_tinvest_position(p, account_id, cfg)]
        average_donors = {}
        for pos in previous:
            if (_owned_tinvest_position(pos, account_id, cfg)
                    or (not meta.get("is_iis") and pos.get("source") != "tinvest"
                        and pos.get("account", "broker") == "broker")):
                average_donors.setdefault(_position_query_key(pos), pos)

        synced = []
        for raw in portfolio.get("positions", []):
            qty = _money(raw.get("quantity"))
            if qty <= 0:
                continue
            ins = tinvest_instrument(raw.get("instrumentUid"), token)
            item = {
                "query": ins["query"], "qty": qty,
                "account": f"tinvest:{account_id}", "account_id": str(account_id),
                "account_type": meta.get("type", ""),
                "account_name": meta.get("name") or str(account_id),
                "is_iis": bool(meta.get("is_iis")),
                "note": ins["name"], "source": "tinvest",
                "tinvest_uid": raw.get("instrumentUid", ""),
                "tinvest_figi": ins.get("figi", ""),
            }
            if ins["kind"] == "stock":
                avg = _money(raw.get("averagePositionPrice"))
                if avg > 0:
                    item["avg_price"] = round(avg, 4)
            else:
                avg_pct = _money(raw.get("averagePositionPricePt"))
                if avg_pct > 0:
                    item["avg_price_pct"] = round(avg_pct, 6)
            donor = average_donors.get(_position_query_key(item))
            if donor:
                for field in ("avg_price", "avg_price_pct"):
                    if item.get(field) in (None, "") and donor.get(field) not in (None, ""):
                        item[field] = donor[field]
            synced.append(item)

        synced_keys = {_position_query_key(item) for item in synced}
        kept = []
        for pos in preserved:
            manual_duplicate = (
                not meta.get("is_iis") and pos.get("source") != "tinvest"
                and pos.get("account", "broker") == "broker"
                and _position_query_key(pos) in synced_keys)
            if manual_duplicate:
                removed_duplicates += 1
            else:
                kept.append(pos)
        pf["positions"] = kept + synced

        cash_rub = round(sum(_money(m) for m in positions.get("money", [])
                             if m.get("currency", "rub").lower() == "rub"), 2)
        cash_by_account[str(account_id)] = cash_rub
        if str(account_id) == _primary_broker_account_id(pf) and not meta.get("is_iis"):
            pf["cash_rub"] = cash_rub
        total_positions += len(synced)
        total_cash += cash_rub

        operations, warning = _tinvest_operations_by_cursor(
            account_id, token, (now - datetime.timedelta(days=400)).isoformat(),
            now.isoformat())
        if warning:
            warnings.append(f"{meta.get('name')}: {warning}")
        pf["flows"], removed = _dedupe_tinvest_flows(
            pf.get("flows", []), legacy_account_id=cfg.get("account_id"))
        flows_duplicates_removed += removed
        existing_ids = {
            (_flow_account_key(f, cfg.get("account_id")), f.get("id"))
            for f in pf["flows"] if f.get("source") == "tinvest" and f.get("id")}
        existing_keys = {_tinvest_flow_key(f, cfg.get("account_id"))
                         for f in pf["flows"] if f.get("source") == "tinvest"}
        account_key = f"tinvest:{account_id}"
        for op in operations:
            otype = _tinvest_operation_type(op)
            if otype not in ("OPERATION_TYPE_INPUT", "OPERATION_TYPE_OUTPUT"):
                continue
            amount = _money(op.get("payment"))
            amount = -abs(amount) if otype == "OPERATION_TYPE_OUTPUT" else abs(amount)
            flow = {
                "date": op.get("date", "")[:10], "amount": round(amount, 2),
                "note": f"Т-Инвестиции · {meta.get('name')}: "
                        + _tinvest_operation_label(otype),
                "source": "tinvest", "id": op.get("id"),
                "account_key": account_key, "account_id": str(account_id),
                "is_iis": bool(meta.get("is_iis")),
            }
            op_id = op.get("id")
            id_key = (account_key, op_id)
            key = _tinvest_flow_key(flow, cfg.get("account_id"))
            if ((op_id and id_key in existing_ids)
                    or (key is not None and key in existing_keys)):
                continue
            pf["flows"].append(flow)
            if op_id:
                existing_ids.add(id_key)
            if key is not None:
                existing_keys.add(key)
            flows_added += 1

        if cfg.get("sync_payments", True):
            try:
                _, payment_warning = tinvest_payment_history(pf, account_id, token)
                if payment_warning:
                    warnings.append(f"{meta.get('name')}: {payment_warning}")
            except Exception as exc:
                warnings.append(f"{meta.get('name')}: выплаты недоступны: {str(exc)[:120]}")
        synced_accounts.append({"account_id": str(account_id), "positions": len(synced),
                                "cash": cash_rub, "name": meta.get("name")})

    pf["flows"].sort(key=lambda x: x.get("date", ""))
    cfg["last_sync"] = datetime.datetime.now().isoformat(timespec="seconds")
    return {"positions": total_positions, "cash": total_cash, "flows_added": flows_added,
            "duplicates_removed": removed_duplicates,
            "flows_duplicates_removed": flows_duplicates_removed,
            "operations_warning": " ".join(warnings) or None,
            "account_id": cfg.get("account_id"), "accounts": synced_accounts}


def tinvest_operations(pf, days=90):
    """Исполненные операции всех выбранных счетов за выбранный период."""
    cfg = pf.get("tinvest") or {}
    token = cfg.get("token") or os.environ.get("TINVEST_TOKEN")
    account_ids = _selected_account_ids(cfg)
    if not token or not account_ids:
        return [], "Нет токена/счёта: сначала выполните синхронизацию."
    now = datetime.datetime.now(datetime.timezone.utc)
    out = []
    warnings = []
    for account_id in account_ids:
        meta = _tinvest_account_meta(cfg, account_id)
        operations, warning = _tinvest_operations_by_cursor(
            account_id, token, (now - datetime.timedelta(days=days)).isoformat(),
            now.isoformat())
        if warning:
            warnings.append(f"{meta.get('name')}: {warning}")
        for op in operations:
            otype = _tinvest_operation_type(op)
            name = ""
            if op.get("instrumentUid"):
                try:
                    name = tinvest_instrument(op["instrumentUid"], token)["name"]
                except Exception:
                    name = ""
            amount = _money(op.get("payment"))
            if otype == "OPERATION_TYPE_BUY":
                amount = -abs(amount)
            elif otype == "OPERATION_TYPE_SELL":
                amount = abs(amount)
            out.append({
                "date": op.get("date", "")[:10], "type": otype,
                "label": _tinvest_operation_label(otype),
                "name": name, "qty": float(op.get("quantity") or 0),
                "amount": amount, "source": "tinvest",
                "account_key": f"tinvest:{account_id}",
                "account_name": meta.get("name"), "is_iis": bool(meta.get("is_iis")),
                "instrumentUid": op.get("instrumentUid") or "",
                "figi": op.get("figi") or "",
            })
    out.sort(key=lambda item: item["date"], reverse=True)
    return out, " ".join(warnings) or None


def _api_date(value):
    """Timestamp REST API -> YYYY-MM-DD без сдвига календарной даты."""
    text = str(value or "")
    return text[:10] if len(text) >= 10 else ""


def _fund_or_currency_row(row):
    """Фонды и валюты не имеют дивидендов эмитента и отчётности компании."""
    q = row.get("q") or {}
    secid = str(q.get("secid") or row["pos"].get("query") or "").upper()
    text = " ".join(str(x or "") for x in (
        q.get("name"), row["pos"].get("note"), row["pos"].get("query")))
    return bool(secid == CASH_FUND
                or re.fullmatch(r"[A-Z]{3}000UTSTOM", secid)
                or re.search(r"\bETF\b|БПИФ|ПИФ", text, re.IGNORECASE))


def _dividend_figi(row, token):
    """Возвращает FIGI только для акции; фонд/валюта молча пропускаются."""
    pos = row["pos"]
    secid = row["q"]["secid"]
    if secid in _DIVIDEND_FIGI_CACHE:
        return _DIVIDEND_FIGI_CACHE[secid] or None
    if pos.get("tinvest_uid"):
        payload = {"idType": "INSTRUMENT_ID_TYPE_UID", "id": pos["tinvest_uid"]}
    else:
        payload = {"idType": "INSTRUMENT_ID_TYPE_TICKER", "id": secid,
                   "classCode": "TQBR"}
    data = _tinvest_request(
        "tinkoff.public.invest.api.contract.v1.InstrumentsService/GetInstrumentBy",
        payload, token)
    ins = data.get("instrument") or {}
    figi = ins.get("figi", "") if ins.get("instrumentType") == "share" else ""
    _DIVIDEND_FIGI_CACHE[secid] = figi
    return figi or None


def tinvest_dividends(rows, pf, force=False):
    """Объявленные дивиденды по текущим акциям за ближайшие 12 месяцев.

    Используются только события официального GetDividends: никаких прогнозов.
    lastBuyDate берём из API, а не вычитаем календарные дни из даты реестра.
    """
    cfg = (pf or {}).get("tinvest") or {}
    token = cfg.get("token") or os.environ.get("TINVEST_TOKEN")
    if not token:
        return [], ("Для дивидендного календаря сохраните read-only токен "
                    "Т-Инвестиций в карточке брокера.")

    today = datetime.date.today()
    from_dt = datetime.datetime.combine(today, datetime.time(), tzinfo=datetime.timezone.utc)
    to_dt = from_dt + datetime.timedelta(days=370)
    from_s, to_s = from_dt.isoformat(), to_dt.isoformat()
    groups = {}
    errors = []
    for row in rows:
        q = row.get("q")
        if row.get("zero") or not q or q.get("kind") != "stock":
            continue
        if _fund_or_currency_row(row):
            continue
        try:
            figi = _dividend_figi(row, token)
            if figi:
                groups.setdefault(figi, []).append(row)
        except Exception as exc:
            errors.append(f"{q.get('secid')}: {str(exc)[:100]}")

    def fetch(figi):
        key = (figi, from_s[:10], to_s[:10])
        cached = _DIVIDENDS_CACHE.get(key)
        if (cached and not force
                and datetime.datetime.now() - cached[0] < datetime.timedelta(hours=12)):
            return figi, cached[1], None
        try:
            data = _tinvest_request(
                "tinkoff.public.invest.api.contract.v1.InstrumentsService/GetDividends",
                {"figi": figi, "from": from_s, "to": to_s}, token)
            events = data.get("dividends") or []
            _DIVIDENDS_CACHE[key] = (datetime.datetime.now(), events)
            return figi, events, None
        except Exception as exc:
            return figi, [], str(exc)[:140]

    if groups:
        with ThreadPoolExecutor(max_workers=4) as pool:
            fetched = list(pool.map(fetch, groups))
    else:
        fetched = []

    result = []
    for figi, events, error in fetched:
        if error:
            errors.append(f"{groups[figi][0]['q']['secid']}: {error}")
            continue
        for event in events:
            record_date = _api_date(event.get("recordDate"))
            if not record_date or record_date < today.isoformat():
                continue
            if str(event.get("dividendType", "")).lower() == "cancelled":
                continue
            amount = _money(event.get("dividendNet"))
            if amount <= 0:
                continue
            currency = (event.get("dividendNet") or {}).get("currency", "rub").lower()
            for row in groups[figi]:
                q = row["q"]
                price = float(q.get("price") or 0)
                qty = float(row["pos"].get("qty") or 0)
                result.append({
                    "secid": q["secid"], "name": row["pos"].get("note") or q["name"],
                    "account": position_account_key(row["pos"]),
                    "is_iis": position_is_iis(row["pos"]), "qty": qty,
                    "amount": amount, "currency": currency,
                    "record_date": record_date,
                    "last_buy_date": _api_date(event.get("lastBuyDate")),
                    "payment_date": _api_date(event.get("paymentDate")),
                    "yield_current": (amount / price * 100
                                      if price > 0 and currency == "rub" else None),
                    "total": amount * qty if currency == "rub" else 0.0,
                })
    result.sort(key=lambda x: (x["record_date"], x["secid"]))
    error_text = "; ".join(errors[:3]) if errors else None
    return result, error_text


# ---------------------------------------------------------------------------
# ГИР БО ФНС: скоринг эмитентов по годовой бухотчётности
# ---------------------------------------------------------------------------
_GIRBO_CACHE = {}  # issuer -> (datetime, result)
BANK_ISSUERS = ("сбербанк", "втб", "банк", "альфа", "газпромбанк")


def _girbo_get(path, params=None):
    """GET к публичному API ГИР БО с понятной диагностикой не-JSON ответов."""
    url = "https://bo.nalog.gov.ru" + path
    if params:
        url += "?" + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)",
        "Accept": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=25, context=_ssl_context()) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            ctype = resp.headers.get("Content-Type", "")
    except urllib.error.HTTPError as e:
        prefix = ""
        try:
            prefix = e.read().decode("utf-8", errors="replace")[:80]
        except Exception:
            pass
        raise RuntimeError(f"HTTP {e.code} от bo.nalog.gov.ru"
                           + (f": {prefix.strip()}" if prefix.strip() else "")) from e
    try:
        return json.loads(raw)
    except json.JSONDecodeError as e:
        prefix = raw.strip()[:80].replace("\n", " ")
        raise RuntimeError(
            f"ГИР БО вернул не JSON ({ctype or 'тип не указан'}): "
            f"{prefix or 'пустой ответ'}") from e


def _girbo_correction(rep):
    """Достаёт актуальную корректировку отчёта: новый формат ГИР БО —
    typeCorrections[0].correction; на всякий случай понимаем и старый."""
    tcs = rep.get("typeCorrections") or []
    if tcs and isinstance(tcs[0], dict) and tcs[0].get("correction"):
        return tcs[0]["correction"]
    if rep.get("correction"):
        return rep["correction"]
    return rep


def _girbo_num(section, code):
    """Значение строки отчётности: current<код> (новый формат) или <код>."""
    for key in (f"current{code}", str(code)):
        if key not in section:
            continue
        try:
            return float(section.get(key) or 0)
        except (TypeError, ValueError):
            continue
    return 0.0


def girbo_score(issuer):
    """Метрики эмитента по годовой отчётности ГИР БО (публичный API ФНС).

    Долг/активы, чистый долг/прибыль от продаж, ROE, тренд прибыли за 3 года.
    Банки и страховые пропускаются — у них другая форма отчётности.
    """
    low = issuer.lower()
    if issuer == "Минфин":
        return {"issuer": issuer, "skip": "ОФЗ: риск Минфина оценивать не нужно."}
    if any(b in low for b in BANK_ISSUERS):
        return {"issuer": issuer, "skip": "Банк/страховая: обычные коды ОФБУ неприменимы. "
                                          "Нужны банковские отчёты: капитал, NPL, ROE и маржа."}
    cached = _GIRBO_CACHE.get(issuer)
    if cached and datetime.datetime.now() - cached[0] < datetime.timedelta(hours=24):
        return cached[1]

    result = {"issuer": issuer}
    try:
        try:
            found = _girbo_get("/advanced-search/organizations/search",
                               {"query": issuer, "page": 0})
        except Exception:
            # запасной вариант: старый адрес поиска
            found = _girbo_get("/nbo/organizations/search",
                               {"query": issuer, "page": 0})
        orgs = found.get("content") or []
        if not orgs:
            result["error"] = "Организация не найдена в ГИР БО"
        else:
            org = orgs[0]
            reports = _girbo_get(f"/nbo/organizations/{org['id']}/bfo/")
            if isinstance(reports, dict):
                reports = reports.get("content") or reports.get("bfo") or []
            reports = sorted(reports,
                             key=lambda r: str(r.get("period", 0)), reverse=True)
            if not reports:
                result["error"] = "Нет отчётности"
            else:
                corr = _girbo_correction(reports[0])
                bal = corr.get("balance") or {}
                fin = corr.get("financialResult") or {}

                assets = _girbo_num(bal, 1600)
                liabilities = _girbo_num(bal, 1400) + _girbo_num(bal, 1500)
                # Чистый долг — только заёмные обязательства (1410 + 1510)
                # минус деньги (1250). Кредиторка и прочие обязательства сюда
                # не входят: иначе «долг» компании сильно завышается.
                borrowings = _girbo_num(bal, 1410) + _girbo_num(bal, 1510)
                cash_ = _girbo_num(bal, 1250)
                equity = _girbo_num(bal, 1300)
                profit_sales = _girbo_num(fin, 2200)
                net_profit = _girbo_num(fin, 2400)
                revenue = _girbo_num(fin, 2110)  # 2110 — выручка (не 2100!)
                debt_assets = liabilities / assets if assets else None
                net_debt = max(0.0, borrowings - cash_)
                nd_profit = (net_debt / profit_sales) if profit_sales > 0 else None
                roe = net_profit / equity * 100 if equity > 0 else None
                # тренд чистой прибыли за 3 последних отчётных года
                profits = [_girbo_num(
                    (_girbo_correction(r).get("financialResult") or {}), 2400)
                    for r in reports[:3]]
                trend = None
                if len(profits) >= 2:
                    trend = "растёт" if profits[0] > profits[-1] else "падает"
                flags = []
                if debt_assets is not None:
                    flags.append(0 if debt_assets < 0.6 else (1 if debt_assets < 0.75 else 2))
                if nd_profit is not None:
                    flags.append(0 if nd_profit < 2 else (1 if nd_profit < 4 else 2))
                elif net_debt > 0 and profit_sales <= 0:
                    flags.append(2)
                if roe is not None:
                    flags.append(0 if roe >= 10 else (1 if roe >= 0 else 2))
                score = max(flags) if flags else 1
                org_name = (org.get("shortName") or org.get("name")
                            or org.get("short_name") or issuer)
                # Поиск ФНС подсвечивает совпадения тегами <strong> —
                # убираем их, чтобы теги не попадали в таблицу текстом.
                org_name = html_mod.unescape(
                    re.sub(r"<[^>]+>", "", str(org_name))).strip()
                result.update({
                    "org": org_name,
                    "period": reports[0].get("period"),
                    "debt_assets": debt_assets, "nd_profit": nd_profit, "roe": roe,
                    "net_profit": net_profit, "revenue": revenue, "trend": trend,
                    "score": score})
    except Exception as e:
        result["error"] = "ГИР БО недоступен: " + str(e)[:120]
    _GIRBO_CACHE[issuer] = (datetime.datetime.now(), result)
    return result


def load_fundamentals(rows):
    """Скоринг всех компаний портфеля; фонды и валюты не являются эмитентами."""
    issuers = []
    for r in rows:
        if r.get("zero") or not r.get("q") or _fund_or_currency_row(r):
            continue
        issuer = r["issuer"]
        if issuer not in issuers:
            issuers.append(issuer)
    if not issuers:
        return []
    with ThreadPoolExecutor(max_workers=4) as pool:
        return list(pool.map(girbo_score, issuers))


def build_fundamentals_card(scores):
    if not scores:
        return ""
    icons = {0: "🟢", 1: "🟡", 2: "🔴"}
    body = ""
    for s in scores:
        name = html_mod.escape(s["issuer"])
        if s.get("skip"):
            body += f'<tr><td>{name}</td><td colspan="6" class="muted">{html_mod.escape(s["skip"])}</td></tr>'
            continue
        if s.get("error"):
            body += f'<tr><td>{name}</td><td colspan="6" class="muted">{html_mod.escape(s["error"])}</td></tr>'
            continue
        def pc(v, mult=100):
            return "—" if v is None else f"{v * mult:.0f}%"
        nd = "—" if s["nd_profit"] is None else f'{s["nd_profit"]:.1f}×'
        roe = "—" if s["roe"] is None else f'{s["roe"]:.0f}%'
        trend = s.get("trend") or "—"
        body += (f'<tr><td>{name}<div class="muted" style="font-size:11px">'
                 f'{html_mod.escape(str(s.get("org", "")))} · {s.get("period", "—")}</div></td>'
                 f'<td class="num">{pc(s["debt_assets"])}</td>'
                 f'<td class="num">{nd}</td><td class="num">{roe}</td>'
                 f'<td class="num">{html_mod.escape(trend)}</td>'
                 f'<td class="num">{icons[s["score"]]}</td></tr>')
    return (
        '<div class="card"><h2>Здоровье эмитентов (ГИР БО ФНС)</h2>'
        '<table><tr><th>Эмитент / отчёт</th><th class="num">Долг/активы</th>'
        '<th class="num">Чистый долг/прибыль</th><th class="num">ROE</th>'
        '<th class="num">Прибыль 3 года</th><th class="num">Оценка</th></tr>'
        + body + '</table>'
        '<div class="muted" style="margin-top:8px">Пороги: долг/активы 🟢&lt;60%, 🟡60–75%, '
        '🔴&gt;75%; чистый долг (заёмные обязательства минус деньги) / прибыль от продаж '
        '🟢&lt;2×, 🟡2–4×, 🔴&gt;4× (или долг при операционном убытке); '
        'ROE 🟢≥10%, 🟡0–10%, 🔴&lt;0. Итог — худший из флагов. Это проверка '
        '«не гниёт ли бизнес» по годовой отчётности, а не прогноз цены; отчёты публикуются '
        'с задержкой. Банки/страховые не оцениваются.</div></div>')


def build_broker_card(pf):
    cfg = (pf or {}).get("tinvest") or {}
    has_token = bool(cfg.get("token")) or bool(os.environ.get("TINVEST_TOKEN"))
    last = datetime_ru(cfg.get("last_sync"), seconds=True) if cfg.get("last_sync") else "—"
    placeholder = "Токен сохранён — введите новый для замены" if has_token else "Вставьте read-only токен"
    selected = set(_selected_account_ids(cfg))
    account_rows = []
    for account in cfg.get("accounts") or []:
        account_id = str(account.get("id") or "")
        checked = " checked" if account_id in selected else ""
        name = html_mod.escape(str(account.get("name") or account_id))
        type_label = html_mod.escape(str(account.get("type_label")
                                         or tinvest_account_type_label(account)))
        opened = date_ru(account.get("openedDate")) if account.get("openedDate") else "—"
        account_rows.append(
            '<label class="broker-account">'
            f'<input type="checkbox" name="tinvestAccount" value="{html_mod.escape(account_id, quote=True)}"{checked}>'
            f'<span><strong>{name}</strong><small>{type_label} · открыт {html_mod.escape(opened)}'
            f' · {html_mod.escape(str(account.get("type") or "тип не указан"))}</small></span></label>')
    accounts_html = ("".join(account_rows) if account_rows else
                     '<p class="muted">Список счетов появится после сохранения токена или нажатия '
                     '«Получить счета».</p>')
    selected_names = [str(a.get("name") or a.get("id")) for a in cfg.get("accounts") or []
                      if str(a.get("id")) in selected]
    acc = ", ".join(selected_names) or cfg.get("account_id") or "не выбран"
    sync_payments = " checked" if cfg.get("sync_payments", True) else ""
    payment_times = [str(c.get("cached_at") or "") for c in (cfg.get("payments_cache") or {}).values()
                     if c.get("cached_at")]
    payments_last = datetime_ru(max(payment_times), seconds=True) if payment_times else "—"
    return (
        '<div class="card"><h2>Брокер: Т-Инвестиции · только чтение</h2>'
        '<div class="muted">Токен read-only позволяет только читать портфель и операции. '
        'Он хранится локально в портфель.json и отправляется только в API брокера. '
        'Ручные позиции broker и iis не удаляются; совпадающий ручной дубль заменяется '
        'только на реально синхронизируемом обычном счёте.</div>'
        '<div class="inline-form server-only">'
        f'<input id="tinvestToken" type="password" placeholder="{placeholder}" autocomplete="off">'
        '<button onclick="saveTinvest()">Сохранить токен</button>'
        '<button onclick="refreshTinvestAccounts()">Получить счета</button></div>'
        '<fieldset class="broker-accounts"><legend>Счета для синхронизации</legend>'
        f'{accounts_html}</fieldset>'
        '<label class="sync-payments server-only"><input id="syncPayments" type="checkbox"'
        f'{sync_payments}> Обновлять историю исполненных купонов и дивидендов при синхронизации</label>'
        '<div class="inline-form server-only">'
        '<button onclick="saveTinvestAccounts()">Сохранить выбор</button>'
        '<button class="primary" onclick="syncTinvest(this)">Синхронизировать выбранные</button>'
        '<button onclick="refreshPayments()">Обновить выплаты</button></div>'
        f'<div class="muted">Выбрано: {html_mod.escape(str(acc))} · последняя синхронизация: '
        f'{html_mod.escape(str(last))} · кэш выплат: {html_mod.escape(str(payments_last))}. '
        'Позиции и кэш каждого счёта заменяются отдельно. Вводы и выводы получают account_key '
        'и не смешиваются между основным портфелем и ИИС.</div></div>')


def build_deals_card(operations, manual_deals, ops_error=None, days=90):
    # Ручной журнал и операции API приводим к одному выбранному периоду,
    # чтобы итог внизу не смешивал разные даты.
    cutoff = (datetime.date.today() - datetime.timedelta(days=days)).isoformat()
    manual_period = [d for d in (manual_deals or [])
                     if str(d.get("date", ""))[:10] >= cutoff]
    items = list(operations or []) + manual_period
    items.sort(key=lambda x: x.get("date", ""), reverse=True)

    def signed_amount(op):
        amount = float(op.get("amount") or 0)
        label = str(op.get("label") or "")
        if label == "Покупка":
            return -abs(amount)
        if label == "Продажа":
            return abs(amount)
        return amount

    # Потрачено = все расходные операции, кроме вывода денег со счёта:
    # вывод — это перевод себе, а не покупка/издержка.
    spent = purchases = fees_taxes = 0.0
    for op in items:
        amount = signed_amount(op)
        if amount >= 0:
            continue
        label = str(op.get("label") or "")
        if label == "Вывод":
            continue
        outlay = -amount
        spent += outlay
        if label == "Покупка":
            purchases += outlay
        elif label in ("Комиссия", "Комиссия брокера", "Комиссия сервиса",
                       "Налог", "Налог на дивиденды", "Налог с дивидендов"):
            fees_taxes += outlay
    other_spent = max(0.0, spent - purchases - fees_taxes)
    details = f"покупки {fmt(purchases)} ₽ + комиссии/налоги {fmt(fees_taxes)} ₽"
    if other_spent:
        details += f" + прочие расходы {fmt(other_spent)} ₽"
    summary = (
        f'<tr><td colspan="4"><b>Потрачено за {days} дн.</b>'
        f'<div class="muted" style="font-size:11px">{details}; '
        f'выводы денег не учитываются</div></td>'
        f'<td class="num down"><b>{fmt(spent)} ₽</b></td></tr>')

    body = ""
    for op in items[:100]:
        amount = signed_amount(op)
        cls = "up" if amount >= 0 else "down"
        sign = "+" if amount >= 0 else ""
        qty = f'{float(op.get("qty") or 0):g} шт' if op.get("qty") else "—"
        src = (" · " + str(op.get("account_name") or "Т-Инвестиции")) \
            if op.get("source") == "tinvest" else ""
        body += (f'<tr><td>{html_mod.escape(date_ru(op.get("date", "")))}</td>'
                 f'<td>{html_mod.escape(str(op.get("label", "")))}'
                 f'<span class="muted">{html_mod.escape(src)}</span></td>'
                 f'<td>{html_mod.escape(str(op.get("name") or "—"))}</td>'
                 f'<td class="num muted">{qty}</td>'
                 f'<td class="num {cls}">{sign}{fmt(amount)} ₽</td></tr>')
    if not body:
        body = ('<tr><td colspan="5" class="muted">Пока нет операций. Синхронизируйте '
                'Т-Инвестиции или добавьте сделку вручную (удобно для ИИС другого брокера).</td></tr>')
    err_html = f'<div class="warn">{html_mod.escape(ops_error)}</div>' if ops_error else ""
    opts = "".join(f'<option value="{d}"{" selected" if d == days else ""}>{d} дней</option>'
                   for d in (30, 90, 365))
    return (
        '<div class="card"><h2>Операции</h2>' + err_html +
        '<div class="inline-form server-only">'
        f'<select id="opsDays">{opts}</select>'
        '<button onclick="loadOps()">Показать</button></div>'
        '<div class="table-scroll"><table><tr><th>Дата</th><th>Тип</th><th>Бумага</th>'
        '<th class="num">Кол-во</th><th class="num">Сумма</th></tr>'
        + body + summary + '</table></div>'
        '<div class="muted" style="margin-top:8px">Показаны только исполненные операции. '
        'Отменённые и неисполненные заявки, а также временная блокировка средств под них '
        'здесь не отображаются — это не пополнения.</div>'
        '<form class="inline-form server-only" onsubmit="addDeal(event)">'
        f'<input id="dealDate" type="text" value="{date_ru(datetime.date.today())}" required '
        'placeholder="ДД-ММ-ГГГГ" pattern="[0-9]{2}-[0-9]{2}-[0-9]{4}" '
        'title="ДД-ММ-ГГГГ" style="width:112px">'
        '<select id="dealType"><option>Покупка</option><option>Продажа</option>'
        '<option>Купон</option><option>Дивиденды</option><option>Комиссия</option>'
        '<option>Пополнение</option><option>Вывод</option><option>Прочее</option></select>'
        '<input id="dealName" placeholder="Бумага (напр. ОФЗ 26238)" style="flex:1;min-width:130px">'
        '<input id="dealQty" type="number" step="any" min="0" placeholder="Кол-во" style="width:80px">'
        '<input id="dealAmount" type="number" step="any" required placeholder="Сумма ₽" style="width:110px">'
        '<button type="submit">+ Добавить вручную</button></form>'
        '<div class="muted" style="margin-top:6px">Ручные сделки — только журнал: позиции они '
        'не меняют (количество правьте в таблице позиций). Ручные «Пополнение/Вывод» тоже '
        'добавьте потоком в карточке IMOEX.</div></div>')


# ---------------------------------------------------------------------------
# Локальный веб-сервер
# ---------------------------------------------------------------------------
class AppState:
    def __init__(self, amount):
        self.lock = threading.Lock()
        self.amount = float(amount)
        self.rows = []
        self.cache = {}
        self.cash = 0.0
        self.fee_pct = DEFAULT_BROKER_FEE_PCT
        self.plan = []
        self.html = ""
        self.pf = {}
        self.last_snapshot_dt = None   # когда последний раз писали снимок в БД
        self.last_refresh_dt = None    # когда последний раз тянули цены с MOEX
        self.candles = {}              # метрики свечей по secid
        self.fundamentals = []         # скоринг эмитентов ГИР БО
        self.operations = []           # операции Т-Инвестиций
        self.ops_error = None
        self.dividends = []            # объявленные дивиденды по текущим акциям
        self.dividends_error = None
        self.bond_schedules = {}       # купоны/амортизации MOEX по secid
        self.bond_schedule_errors = {}

    def recompute(self, save_db=False, refresh_quotes=True):
        with self.lock:
            today = datetime.date.today()
            pf = load_portfolio()
            self.pf = pf
            # refresh_quotes=False: переиспользуем уже скачанные цены,
            # догружая только новые бумаги — правки портфеля мгновенные
            seed = None if refresh_quotes else self.cache
            if refresh_quotes:
                # ручное/автообновление — честная повторная попытка:
                # сбрасываем отрицательные кэши сбоев
                _QUOTE_FAILS.clear()
                for k in [k for k, v in _IMOEX_CACHE.items() if v[1]]:
                    _IMOEX_CACHE.pop(k, None)
            self.rows, self.cache = value_portfolio(pf, cache=seed)
            self.bond_schedules, self.bond_schedule_errors = load_bond_schedules(
                self.rows, force=refresh_quotes)
            self.cash = main_cash(pf)
            self.fee_pct = float(pf.get("broker_fee_pct", DEFAULT_BROKER_FEE_PCT))
            main_rows = rows_for_contour(self.rows, "broker", pf)
            self.plan = build_plan(self.amount, today, main_rows, self.cache,
                                   self.cash, fee_pct=self.fee_pct, pf=pf)
            if refresh_quotes:
                self.last_refresh_dt = datetime.datetime.now()
                # тяжёлые внешние данные — только при полном обновлении;
                # правки портфеля переиспользуют прошлые результаты
                self.candles = load_candles_metrics(self.rows)
                self.fundamentals = load_fundamentals(main_rows)
                try:
                    self.dividends, self.dividends_error = tinvest_dividends(
                        self.rows, pf, force=True)
                except Exception as e:
                    self.dividends, self.dividends_error = [], f"Дивиденды недоступны: {e}"
                if (pf.get("tinvest") or {}).get("token") or os.environ.get("TINVEST_TOKEN"):
                    days = int((pf.get("tinvest") or {}).get("ops_days", 90))
                    try:
                        self.operations, self.ops_error = tinvest_operations(pf, days)
                    except Exception as e:
                        self.operations, self.ops_error = [], f"Операции недоступны: {e}"
            run_id = None
            if save_db:
                total = sum(r["value"] for r in rows_for_contour(self.rows, "broker", pf)
                            if not r.get("zero")) + self.cash
                run_id = save_run(self.amount, total, self.cash, self.rows, self.plan,
                                  cash_by_account=cash_components(pf))
                self.last_snapshot_dt = datetime.datetime.now()
            history = load_contour_history("broker", pf)
            imoex, imoex_error = load_imoex(history, force=refresh_quotes)
            key_rate = load_key_rate()
            reminders = build_reminders(self.rows, today, iis_cfg=pf.get("iis"))
            _, self.html = render_html(today, self.amount, self.rows, self.cash,
                                       self.fee_pct, self.plan, reminders, history,
                                       just_saved=save_db,
                                       iis_cfg=pf.get("iis"), pf=pf,
                                       imoex=imoex, imoex_error=imoex_error,
                                       last_refresh=self.last_refresh_dt,
                                       key_rate=key_rate, candles=self.candles,
                                       fundamentals=self.fundamentals,
                                       operations=self.operations,
                                       ops_error=self.ops_error,
                                       dividends=self.dividends,
                                       dividends_error=self.dividends_error,
                                       bond_schedules=self.bond_schedules,
                                       bond_schedule_errors=self.bond_schedule_errors)
            return run_id


def scheduler_loop(state):
    """Фоновые автозадачи: снимки в БД и обновление котировок по расписанию.

    Раз в минуту сверяется с НАСТЕННЫМИ часами (datetime.now), а не считает
    тики — поэтому после сна/гибернации ПК просроченная задача выполнится
    при первом же пробуждении, а расписание не «съезжает».
    """
    import time
    while True:
        time.sleep(60)
        try:
            sch = schedule_settings(state.pf)
            now = datetime.datetime.now()
            due_refresh = (
                sch["refresh_h"] > 0 and state.last_refresh_dt is not None
                and now - state.last_refresh_dt
                >= datetime.timedelta(hours=sch["refresh_h"]))
            days = SNAPSHOT_INTERVALS.get(sch["snapshot"])
            due_snapshot = bool(days) and (
                state.last_snapshot_dt is None
                or now - state.last_snapshot_dt >= datetime.timedelta(days=days))
            if due_refresh:
                print(f"\n[авто] Обновление котировок "
                      f"(расписание: каждые {sch['refresh_h']} ч)...")
                state.recompute(save_db=due_snapshot, refresh_quotes=True)
                if due_snapshot:
                    print("[авто] Заодно сохранён снимок в БД.")
            elif due_snapshot:
                state.recompute(save_db=True, refresh_quotes=False)
                print(f"\n[авто] Снимок сохранён в БД "
                      f"(расписание: {SNAPSHOT_LABELS[sch['snapshot']]}).")
        except Exception as e:
            print(f"\n[авто] Ошибка планировщика: {e}")


def make_handler(state: AppState):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, format, *args):
            pass

        def _send_json(self, code, payload):
            body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            path = urllib.parse.urlparse(self.path).path
            if path in ("/", "/index.html"):
                body = state.html.encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            else:
                self.send_error(404)

        def do_POST(self):
            length = int(self.headers.get("Content-Length", 0))
            raw = self.rfile.read(length).decode("utf-8") if length else "{}"
            try:
                data = json.loads(raw)
            except Exception:
                return self._send_json(400, {"error": "Некорректный JSON"})

            try:
                if self.path == "/api/refresh":
                    state.recompute(save_db=False)
                    return self._send_json(200, {"reload": True, "message": "Котировки и данные обновлены"})

                if self.path == "/api/snapshot":
                    run_id = state.recompute(save_db=True)
                    return self._send_json(
                        200, {"reload": True, "message": f"Снимок №{run_id} сохранён в БД"})

                if self.path == "/api/amount":
                    state.amount = max(0.0, float(data.get("amount", 0)))
                    state.recompute(save_db=False, refresh_quotes=False)
                    return self._send_json(200, {"reload": True, "message": "План пересчитан"})

                if self.path == "/api/portfolio":
                    pf = load_portfolio()
                    action = data.get("action")
                    if action == "add":
                        query = str(data["query"]).strip()
                        note = str(data.get("note") or "").strip()
                        if not note:
                            try:
                                q = get_quote(query)
                                note = q.get("name") or query
                                state.cache[query] = q
                            except Exception:
                                note = query
                        item = {
                            "query": query,
                            "qty": float(data["qty"]),
                            "account": data.get("account", "broker"),
                            "note": note,
                        }
                        if data.get("avg_price") is not None:
                            item["avg_price"] = float(data["avg_price"])
                        pf["positions"].append(item)
                        msg = f"Добавлено: {note}"
                    elif action == "update":
                        idx = int(data["idx"])
                        pf["positions"][idx]["qty"] = float(data["qty"])
                        msg = "Количество обновлено"
                    elif action == "update_avg":
                        idx = int(data["idx"])
                        avg = data.get("avg_price")
                        if avg is None or float(avg) <= 0:
                            pf["positions"][idx].pop("avg_price", None)
                        else:
                            pf["positions"][idx]["avg_price"] = float(avg)
                        msg = "Средняя цена обновлена"
                    elif action == "delete":
                        idx = int(data["idx"])
                        removed = pf["positions"].pop(idx)
                        msg = f"Удалено: {removed.get('note', removed['query'])}"
                    elif action == "cash":
                        pf["cash_rub"] = float(data["cash_rub"])
                        primary = _primary_broker_account_id(pf)
                        if primary:
                            pf.setdefault("tinvest", {}).setdefault(
                                "cash_by_account", {})[primary] = pf["cash_rub"]
                        msg = "Свободные деньги основного контура обновлены"
                    elif action == "fee":
                        pf["broker_fee_pct"] = max(0.0, float(data["broker_fee_pct"]))
                        msg = f"Комиссия обновлена: {pf['broker_fee_pct']:g}%"
                    elif action == "iis":
                        itype = int(data["iis_type"])
                        opened = str(data.get("opened") or "").strip()
                        if itype not in (0, 1, 2, 3):
                            raise ValueError("Тип ИИС должен быть 0, 1, 2 или 3")
                        if itype == 0:
                            opened = ""
                        else:
                            opened = parse_user_date(opened).isoformat()
                        pf["iis"] = {"type": itype, "opened": opened}
                        msg = "Настройки ИИС сохранены"
                    elif action == "profile":
                        mode = str(data.get("plan_mode", "generic"))
                        risk = str(data.get("risk_profile", "balanced"))
                        if mode not in ("generic", "personal") or risk not in RISK_TARGETS:
                            raise ValueError("Неизвестный режим или риск-профиль")
                        pf["plan_mode"] = mode
                        pf["risk_profile"] = risk
                        pf["cushion_target"] = max(0.0, float(data.get("cushion_target", 0)))
                        pf["max_issuer_weight"] = min(100.0, max(1.0, float(data.get("max_issuer_weight", 20))))
                        pf["max_sector_weight"] = min(100.0, max(1.0, float(data.get("max_sector_weight", 35))))
                        msg = "Профиль и лимиты сохранены"
                    elif action == "flow_add":
                        flow_date = parse_user_date(data.get("date", "")).isoformat()
                        flow_amount = float(data.get("amount", 0))
                        if flow_amount == 0:
                            raise ValueError("Сумма потока должна быть ненулевой")
                        flow = {"date": flow_date, "amount": flow_amount}
                        note = str(data.get("note") or "").strip()
                        if note:
                            flow["note"] = note
                        pf.setdefault("flows", []).append(flow)
                        pf["flows"].sort(key=lambda x: x.get("date", ""))
                        msg = "Денежный поток добавлен"
                    elif action == "snapshot_delete":
                        run_id = int(data["run_id"])
                        if not delete_run(run_id):
                            raise ValueError("Снимок не найден")
                        msg = "Ошибочный снимок удалён; доходность пересчитана"
                    elif action == "flow_delete":
                        idx = int(data["idx"])
                        pf.setdefault("flows", []).pop(idx)
                        msg = "Денежный поток удалён"
                    elif action == "sector":
                        idx = int(data["idx"])
                        sector = str(data.get("sector") or "").strip()
                        if sector and sector not in SECTOR_OPTIONS:
                            raise ValueError("Неизвестный сектор")
                        query = pf["positions"][idx]["query"]
                        q = state.cache.get(query)
                        if q:
                            key = q["secid"]
                        elif query.isascii() and query.isalpha():
                            # нет котировки (например, офлайн) — ключим как тикер,
                            # чтобы переопределение сработало и при появлении secid
                            key = query.upper()
                        else:
                            key = query
                        overrides = pf.setdefault("sectors", {})
                        if sector:
                            overrides[key] = sector
                            msg = f"Сектор задан вручную: {sector}"
                        else:
                            overrides.pop(key, None)
                            msg = "Сектор снова определяется автоматически"
                    elif action == "schedule":
                        snap = str(data.get("snapshot", "daily"))
                        if snap not in SNAPSHOT_LABELS:
                            raise ValueError("Интервал снимков: off/daily/weekly/monthly")
                        ref = int(data.get("refresh_h", 0))
                        if ref not in REFRESH_CHOICES:
                            raise ValueError("Обновление цен: только 0, 12 или 24 часа")
                        pf["schedule"] = {"snapshot": snap, "refresh_h": ref}
                        msg = (f"Расписание сохранено: снимки — "
                               f"{SNAPSHOT_LABELS[snap]}, цены — {REFRESH_LABELS[ref]}")
                    elif action == "tinvest_save":
                        token = str(data.get("token") or "").strip()
                        if len(token) < 10:
                            raise ValueError("Токен слишком короткий")
                        cfg = pf.setdefault("tinvest", {})
                        cfg["token"] = token
                        msg = "Токен сохранён локально"
                        try:
                            accounts = tinvest_accounts(pf, token)
                            msg += f". Получено счетов: {len(accounts)} — отметьте нужные"
                        except Exception as exc:
                            msg += f". Список счетов пока недоступен: {str(exc)[:100]}"
                    elif action == "tinvest_accounts":
                        accounts = tinvest_accounts(pf)
                        msg = f"Список обновлён: счетов {len(accounts)}"
                    elif action == "tinvest_select":
                        cfg = pf.setdefault("tinvest", {})
                        known = {str(a.get("id")) for a in cfg.get("accounts") or []}
                        selected = [str(a) for a in data.get("account_ids") or []]
                        if not selected or any(a not in known for a in selected):
                            raise ValueError("Выберите счета из полученного списка")
                        cfg["selected_account_ids"] = list(dict.fromkeys(selected))
                        cfg["sync_payments"] = bool(data.get("sync_payments", True))
                        primary = next((a for a in selected if not _tinvest_account_meta(
                            cfg, a).get("is_iis")), "")
                        cfg["primary_account_id"] = primary
                        msg = "Выбор счетов сохранён. Теперь можно синхронизировать"
                    elif action == "tinvest_payments":
                        cfg = pf.setdefault("tinvest", {})
                        warnings = []
                        for account_id in _selected_account_ids(cfg):
                            try:
                                _, warning = tinvest_payment_history(
                                    pf, account_id, force=True)
                                if warning:
                                    warnings.append(warning)
                            except Exception as exc:
                                warnings.append(str(exc)[:120])
                        msg = "Кэш выплат обновлён"
                        if warnings:
                            msg += ". " + " ".join(warnings)
                    elif action == "iis_period":
                        days = int(data.get("days", 365))
                        if days not in (0, 90, 365):
                            raise ValueError("Период ИИС: 90 дней, 12 месяцев или вся история")
                        pf.setdefault("tinvest", {})["iis_period_days"] = days
                        msg = "Период результата ИИС сохранён"
                    elif action == "tinvest_sync":
                        cfg = pf.setdefault("tinvest", {})
                        requested = [str(a) for a in data.get("account_ids") or [] if str(a)]
                        if requested:
                            known = {str(a.get("id")) for a in cfg.get("accounts") or []}
                            if any(a not in known for a in requested):
                                raise ValueError("Счёт не найден в полученном списке")
                            cfg["selected_account_ids"] = list(dict.fromkeys(requested))
                        cfg["sync_payments"] = bool(data.get("sync_payments", True))
                        result = tinvest_sync(pf)  # позиции/кэш/потоки из read-only API
                        msg = (f"Синхронизировано: позиций {result['positions']}, "
                               f"кэш {fmt(result['cash'])} ₽, "
                               f"новых потоков {result['flows_added']}")
                        if result["flows_duplicates_removed"]:
                            msg += (f", убрано дублей потоков "
                                    f"{result['flows_duplicates_removed']}")
                        if result["operations_warning"]:
                            msg += ". " + result["operations_warning"]
                    elif action == "tinvest_ops":
                        days = int(data.get("days", 90))
                        if days not in (30, 90, 365):
                            raise ValueError("Период: 30, 90 или 365 дней")
                        pf.setdefault("tinvest", {})["ops_days"] = days
                        try:
                            state.operations, state.ops_error = tinvest_operations(pf, days)
                        except Exception as e:
                            state.operations, state.ops_error = [], f"Операции недоступны: {e}"
                        msg = f"Операции за {days} дней"
                    elif action == "deal_add":
                        deal_date = parse_user_date(data.get("date", "")).isoformat()
                        amount = float(data.get("amount", 0))
                        if amount == 0:
                            raise ValueError("Сумма сделки должна быть ненулевой")
                        pf.setdefault("deals", []).append({
                            "date": deal_date,
                            "label": str(data.get("label") or "Прочее"),
                            "name": str(data.get("name") or "").strip(),
                            "qty": float(data.get("qty") or 0),
                            "amount": amount, "source": "manual"})
                        msg = "Сделка добавлена в журнал"
                    else:
                        return self._send_json(400, {"error": "Неизвестное действие"})
                    save_portfolio(pf)
                    state.recompute(save_db=False, refresh_quotes=False)
                    return self._send_json(200, {"reload": True, "message": msg})

                self._send_json(404, {"error": "Endpoint не найден"})
            except Exception as e:
                self._send_json(500, {"error": str(e)})

    return Handler


# ---------------------------------------------------------------------------
# Точка входа
# ---------------------------------------------------------------------------
def main():
    args = [a for a in sys.argv[1:] if a != "--no-server"]
    no_server = "--no-server" in sys.argv[1:]

    today = datetime.date.today()
    if args:
        amount = float(args[0].replace(" ", "").replace(",", "."))
    else:
        amount = float(input("Сумма для инвестирования, ₽: ").replace(" ", ""))

    print(f"\nДата: {today:%d-%m-%Y} | Новые деньги: {fmt(amount)} ₽\n")
    state = AppState(amount)
    pf0 = load_portfolio()
    if (pf0.get("tinvest") or {}).get("token") or os.environ.get("TINVEST_TOKEN"):
        try:
            res = tinvest_sync(pf0)  # автосинхронизация при запуске
            save_portfolio(pf0)
            print(f"[i] Т-Инвестиции: позиций {res['positions']}, "
                  f"кэш {fmt(res['cash'])} ₽, новых потоков {res['flows_added']}")
        except Exception as e:
            print(f"[!] Синхронизация Т-Инвестиций не удалась: {e}")
    run_id = state.recompute(save_db=True)

    print_report(rows_for_contour(state.rows, "broker", state.pf), state.cash, state.pf)

    print("=" * 62)
    print(f"ПЛАН НА {fmt(amount)} ₽ (комиссия {state.fee_pct:g}%)")
    print("=" * 62)
    spent = 0.0
    for step, text, cost in state.plan:
        spent += cost
        print(f"[{step:<8}] {text}" + (f"   ≈ {fmt(cost)} ₽" if cost else ""))
    print("-" * 62)
    print(f"Итого к покупке: ≈ {fmt(spent)} ₽ из {fmt(amount)} ₽")

    print("\nНапоминания месяца:")
    for rem in build_reminders(state.rows, today, iis_cfg=state.pf.get("iis")):
        print(f"  • {rem}")

    print(f"\n[i] Снимок №{run_id} записан в базу: {DB_FILE.name}")
    print(f"[i] Статичный дашборд обновлён: {HTML_FILE}")

    if no_server:
        return

    url = f"http://{SERVER_HOST}:{SERVER_PORT}"
    server = ThreadingHTTPServer((SERVER_HOST, SERVER_PORT), make_handler(state))
    sch = schedule_settings(state.pf)
    threading.Thread(target=scheduler_loop, args=(state,), daemon=True).start()
    print(f"[i] Интерактивный дашборд запущен: {url}")
    print(f"[i] Автоматика: снимки — {SNAPSHOT_LABELS[sch['snapshot']]}, "
          f"обновление цен — {REFRESH_LABELS[sch['refresh_h']]} "
          f"(меняется в карточке «Профиль и стратегия»)")
    print("    Для остановки нажмите Ctrl+C.\n")
    webbrowser.open(url)
    try:
        server.serve_forever()
    finally:
        server.server_close()


if __name__ == "__main__":
    try:
        main()
    except urllib.error.URLError:
        print("[!] Нет связи с MOEX ISS. Проверьте интернет и повторите.")
    except BrokenPipeError:
        pass
    except KeyboardInterrupt:
        print("\nОстановлено.")
