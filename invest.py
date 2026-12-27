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
    сделок, вводы/выводы автоматически в потоки для IMOEX и XIRR;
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
import math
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
               "flows — пополнения (+) и выводы (−) для сравнения с IMOEX и XIRR; "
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


def build_rebalance_plan(amount, rows, cache, cash, fee_pct=DEFAULT_BROKER_FEE_PCT,
                         pf=None, targets=None, include_cash=False, cushion_first=True):
    """Распределение только основного контура покупками без продаж.

    targets — доли stock/bond/cash в процентах. Стоимость покупок включает
    комиссию; эта же сумма используется в модели структуры после пополнения.
    """
    def number(value):
        try:
            result = float(value)
        except (TypeError, ValueError):
            return None
        return result if math.isfinite(result) else None

    amount = number(amount)
    cash = number(cash)
    fee_pct = number(fee_pct)
    if amount is None or amount < 0:
        return {"ok": False, "error": "Сумма новых денег должна быть числом не ниже нуля."}
    if cash is None or cash < 0:
        return {"ok": False, "error": "Свободный кэш не может быть отрицательным."}
    if fee_pct is None or fee_pct < 0:
        return {"ok": False, "error": "Комиссия должна быть числом не ниже нуля."}

    profile = profile_settings(pf)
    if targets is None:
        target_pct = {k: profile["targets"][k] * 100 for k in ("stock", "bond", "cash")}
    else:
        target_pct = {k: number((targets or {}).get(k)) for k in ("stock", "bond", "cash")}
    if any(v is None or v < 0 or v > 100 for v in target_pct.values()):
        return {"ok": False, "error": "Каждая целевая доля должна быть от 0 до 100%.",
                "targets": target_pct}
    target_sum = sum(target_pct.values())
    if abs(target_sum - 100.0) > 0.1:
        return {"ok": False,
                "error": f"Сумма целевых долей — {target_sum:.2f}%. Нормируйте их до 100%.",
                "targets": target_pct}
    target_pct = {k: v / target_sum * 100 for k, v in target_pct.items()}
    target_weights = {k: v / 100 for k, v in target_pct.items()}
    fee_rate = fee_pct / 100

    main_rows = [r for r in rows_for_contour(rows, "broker", pf) if not r.get("zero")]
    values, base_total, _, by_issuer = allocation_snapshot(main_rows, cash)
    by_issuer = dict(by_issuer)
    available = amount + (cash if include_cash else 0.0)
    total_after = base_total + amount
    planned = dict(values)
    if include_cash:
        planned["cash"] = max(0.0, planned["cash"] - cash)

    labels = {"stock": "Акции", "bond": "Облигации", "cash": "Денежный фонд"}
    purchases, skipped, notes = [], {}, []
    remaining = available

    def quote_for(cand, kind):
        try:
            q = get_quote(cand["secid"], cache)
        except Exception as exc:
            skipped[cand["secid"]] = {
                "secid": cand["secid"], "name": cand["name"], "class": labels[kind],
                "reason": f"Нет котировки: {exc}"}
            return None
        if kind == "bond":
            ytm = number(q.get("ytm"))
            price_pct = number(q.get("price_pct"))
            full_price = number(q.get("full_price"))
            if price_pct is None or full_price is None or full_price <= 0:
                skipped[cand["secid"]] = {
                    "secid": cand["secid"], "name": cand["name"], "class": labels[kind],
                    "reason": "Нет котировки или полной цены с НКД — не покупаем."}
                return None
            if price_pct > BOND_MAX_PRICE_PCT:
                skipped[cand["secid"]] = {
                    "secid": cand["secid"], "name": cand["name"], "class": labels[kind],
                    "reason": f"Цена {price_pct:.2f}% выше лимита {BOND_MAX_PRICE_PCT:g}%."}
                return None
            if ytm is None:
                skipped[cand["secid"]] = {
                    "secid": cand["secid"], "name": cand["name"], "class": labels[kind],
                    "reason": "Нет доходности к погашению (YTM) — не покупаем."}
                return None
            if ytm < BOND_MIN_YTM:
                skipped[cand["secid"]] = {
                    "secid": cand["secid"], "name": cand["name"], "class": labels[kind],
                    "reason": f"YTM {ytm:.1f}% ниже порога {BOND_MIN_YTM:g}%."}
                return None
        else:
            price = number(q.get("price"))
            if price is None or price <= 0:
                skipped[cand["secid"]] = {
                    "secid": cand["secid"], "name": cand["name"], "class": labels[kind],
                    "reason": "Нет действующей котировки — не покупаем."}
                return None
        return q

    candidates = {"stock": [], "bond": []}
    candidate_values = {secid: 0.0 for secid in
                        [c["secid"] for c in BONDS + STOCKS]}
    for row in main_rows:
        q = row.get("q")
        if q and q.get("secid") in candidate_values:
            candidate_values[q["secid"]] += float(row.get("value") or 0)
    for cls, universe in (("stock", STOCKS), ("bond", BONDS)):
        for cand in universe:
            q = quote_for(cand, cls)
            if q is not None:
                candidates[cls].append((cand, q))
        candidates[cls].sort(
            key=lambda item: (candidate_values.get(item[0]["secid"], 0.0),
                              [c["secid"] for c in universe].index(item[0]["secid"])))

    lqdt_cand = {"secid": CASH_FUND, "name": "Фонд денежного рынка LQDT",
                 "issuer": "Денежный рынок"}
    lqdt = quote_for(lqdt_cand, "cash")

    def buy(cand, q, cls, budget, purpose, reason):
        nonlocal remaining
        if cls == "stock":
            try:
                lot = max(1, int(q.get("lot") or 1))
            except (TypeError, ValueError):
                lot = 1
            unit = number(q.get("price"))
        elif cls == "bond":
            lot, unit = 1, number(q.get("full_price"))
        else:
            lot, unit = 1, number(q.get("price"))
        if unit is None or unit <= 0:
            return 0.0
        unit_cost = with_fee(unit * lot, fee_rate)
        issuer = cand.get("issuer") or q.get("name") or cand["secid"]
        exempt = cls == "cash" or issuer == "Минфин" or str(q.get("secid", "")).startswith("SU")
        issuer_cap = None
        if not exempt:
            issuer_cap = (profile["max_issuer_weight"] * total_after
                          - by_issuer.get(issuer, 0.0))
            if issuer_cap < unit_cost - 1e-7:
                skipped[cand["secid"]] = {
                    "secid": cand["secid"], "name": cand["name"], "class": labels[cls],
                    "reason": f"Лот выведет эмитента «{issuer}» за лимит "
                              f"{profile['max_issuer_weight']:.0%}."}
                return 0.0
        qty_lots = int((min(budget, remaining) + 1e-7) // unit_cost)
        if issuer_cap is not None:
            qty_lots = min(qty_lots, int((issuer_cap + 1e-7) // unit_cost))
        if qty_lots < 1:
            skipped[cand["secid"]] = {
                "secid": cand["secid"], "name": cand["name"], "class": labels[cls],
                "reason": "Целый лот не влезает в остаток бюджета класса."}
            return 0.0
        qty = qty_lots * lot
        cost = with_fee(qty * unit, fee_rate)
        while qty_lots > 0 and (cost > remaining + 1e-7 or cost > budget + 1e-7
                                or (issuer_cap is not None and cost > issuer_cap + 1e-7)):
            qty_lots -= 1
            qty = qty_lots * lot
            cost = with_fee(qty * unit, fee_rate)
        if not qty_lots:
            return 0.0
        cost = min(cost, remaining)
        remaining = max(0.0, remaining - cost)
        planned[cls] += cost
        if not exempt:
            by_issuer[issuer] = by_issuer.get(issuer, 0.0) + cost
        if issuer_cap is not None and cost >= issuer_cap - 1e-5 and qty_lots * unit_cost < budget:
            reason += f"; частично, до лимита эмитента {profile['max_issuer_weight']:.0%}"
        purchases.append({
            "secid": cand["secid"], "name": cand["name"], "class": labels[cls],
            "class_key": cls, "qty": qty, "lots": qty_lots, "lot": lot,
            "cost": cost, "fee": cost - qty * unit, "reason": reason,
            "purpose": purpose, "class_weight_after": planned[cls] / total_after * 100
            if total_after > 0 else 0.0,
        })
        skipped.pop(cand["secid"], None)
        return cost

    liquid = values["cash"]
    cushion_target = profile["cushion_target"]
    cushion_deficit = max(0.0, cushion_target - liquid)
    cushion_info = {"target": cushion_target, "liquid": liquid,
                    "deficit": cushion_deficit, "requested": 0.0, "spent": 0.0}
    if cushion_first and cushion_deficit > 0 and remaining > 0:
        cushion_budget = (remaining if cushion_deficit >= remaining
                          else min(remaining * 0.5, cushion_deficit))
        cushion_info["requested"] = cushion_budget
        if lqdt is not None:
            cushion_info["spent"] = buy(
                lqdt_cand, lqdt, "cash", cushion_budget, "cushion",
                "Закрываем цель подушки")
        else:
            notes.append("Подушку не удалось пополнить в LQDT без котировки; сумма остаётся в распределении.")
    elif cushion_first:
        notes.append(f"Подушка уже закрыта: {fmt(liquid)} ₽ при цели {fmt(cushion_target)} ₽; приоритет не применяется.")

    blocked = set()
    while remaining > 0.01 and len(blocked) < 3:
        gaps = {cls: max(0.0, target_weights[cls] * total_after - planned[cls])
                for cls in ("stock", "bond", "cash")}
        order = sorted(("stock", "bond", "cash"),
                       key=lambda cls: (-gaps[cls], ("stock", "bond", "cash").index(cls)))
        cls = next((item for item in order if item not in blocked and gaps[item] > 0.01), None)
        if cls is None:
            break
        bought = 0.0
        if cls == "cash":
            if lqdt is not None:
                bought = buy(lqdt_cand, lqdt, cls, gaps[cls], "rebalance",
                             "Докупаем недовес денежного фонда")
        else:
            for cand, q in candidates[cls]:
                bought = buy(cand, q, cls, gaps[cls], "rebalance",
                             f"Докупаем недовес: {labels[cls].lower()}")
                if bought > 0:
                    break
        if bought <= 0:
            blocked.add(cls)

    residual_before = remaining
    residual_spent = 0.0
    if remaining > 0.01 and lqdt is not None:
        residual_spent = buy(lqdt_cand, lqdt, "cash", remaining, "residual",
                             "Остаток по лотам → в денежный фонд")
    if residual_before - residual_spent > 0.005:
        notes.append(f"Неразмещённый остаток {fmt(residual_before - residual_spent)} ₽ остаётся кэшем: целый лот не помещается.")

    for cls, universe in (("stock", STOCKS), ("bond", BONDS)):
        for cand in universe:
            if cand["secid"] in skipped or any(p["secid"] == cand["secid"] for p in purchases):
                continue
            gap = target_weights[cls] * total_after - planned[cls]
            reason = ("Перевес — не докупаем." if gap < -0.01 else
                      "Класс уже у целевой доли — покупка не нужна." if gap <= 0.01 else
                      "Целый лот не влезает в остаток бюджета класса.")
            skipped[cand["secid"]] = {"secid": cand["secid"], "name": cand["name"],
                                      "class": labels[cls], "reason": reason}

    planned["cash"] += remaining
    after_total = sum(planned.values())
    before_weights = {cls: (values[cls] / base_total * 100 if base_total > 0 else 0.0)
                      for cls in values}
    after_weights = {cls: (planned[cls] / after_total * 100 if after_total > 0 else 0.0)
                     for cls in planned}
    for purchase in purchases:
        if purchase["class_key"] == "cash":
            purchase["class_weight_after"] = after_weights["cash"]
    deviation_before = sum(abs(before_weights[cls] - target_pct[cls]) for cls in target_pct)
    deviation_after = sum(abs(after_weights[cls] - target_pct[cls]) for cls in target_pct)
    purchase_total = sum(p["cost"] for p in purchases if p["purpose"] != "residual")
    spent_total = sum(p["cost"] for p in purchases)
    purchased_secids = {p["secid"] for p in purchases}
    candidate_secids = {c["secid"] for c in BONDS + STOCKS}
    skipped_list = [item for secid, item in skipped.items()
                    if secid in candidate_secids and secid not in purchased_secids]
    return {
        "ok": True, "available": available, "amount": amount,
        "included_cash": cash if include_cash else 0.0,
        "purchase_total": purchase_total, "spent_total": spent_total,
        "cash_fund_remainder": max(0.0, available - purchase_total),
        "remaining_cash": remaining, "residual_spent": residual_spent,
        "purchases": purchases,
        "skipped": sorted(skipped_list, key=lambda item: (item["class"], item["secid"])),
        "notes": notes, "cushion": cushion_info,
        "targets": target_pct, "before": values, "after": planned,
        "before_weights": before_weights, "after_weights": after_weights,
        "before_total": base_total, "after_total": after_total,
        "deviation_before": deviation_before, "deviation_after": deviation_after,
        "deviation_metric": "Сумма абсолютных отклонений по трём классам, п.п.",
    }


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
        return {"ok": False, "reason": (
            "Не удалось сопоставить снимки с торговыми днями IMOEX. Для сравнения нужны "
            "снимки портфеля, сделанные в разные торговые дни (не в один день или в "
            "выходные подряд), и доступные котировки индекса IMOEX.")}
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
# XIRR: денежные потоки инвестора и выбор стартового снимка
# ---------------------------------------------------------------------------
def _xirr_date(value):
    if isinstance(value, datetime.datetime):
        return value.date()
    if isinstance(value, datetime.date):
        return value
    text = str(value or "").strip()
    if len(text) > 10:
        return datetime.datetime.fromisoformat(text.replace("Z", "+00:00")).date()
    return datetime.date.fromisoformat(text)


def _xirr_npv(flows, rate):
    """NPV с конечным насыщением: даже экстремальные входы не дают NaN/inf."""
    total = 0.0
    limit = 1e300
    for days, cf in flows:
        try:
            term = cf * math.pow(1.0 + rate, -(days / 365.0))
        except (OverflowError, ValueError, ZeroDivisionError):
            return math.copysign(limit, cf)
        if not math.isfinite(term):
            return math.copysign(limit, cf)
        total += term
        if not math.isfinite(total) or abs(total) > limit:
            return math.copysign(limit, total)
    return total if math.isfinite(total) else 0.0


def compute_xirr(flows, start_value, start_date, end_value, end_date):
    """Годовая XIRR по потокам инвестора, только стандартная библиотека.

    ``flows`` — список ``{"date": date | "YYYY-MM-DD", "cf": float}``:
    ``cf < 0`` — вложение/пополнение из кармана, ``cf > 0`` — изъятие/вывод
    инвестору. Функция сама добавляет ``-start_value`` на ``start_date`` и
    ``+end_value`` на ``end_date``. Внешние потоки должны быть строго после
    даты стартового снимка и не позже конечной даты, чтобы не задвоить взнос,
    уже учтённый в стоимости снимка. При ошибке возвращается только
    ``{"ok": False, "reason": "..."}``; при успехе ``flows_used`` содержит
    стартовый, внешние и финальный потоки в хронологическом порядке.
    """
    try:
        start_day = _xirr_date(start_date)
        end_day = _xirr_date(end_date)
        start = float(start_value)
        end = float(end_value)
        if not math.isfinite(start) or not math.isfinite(end):
            return {"ok": False, "reason": "Стоимость портфеля должна быть конечным числом."}
        if start_day >= end_day:
            return {"ok": False, "reason": "Дата начала должна быть раньше конечной даты."}
        if start < 0:
            return {"ok": False, "reason": "Стартовая стоимость не может быть отрицательной."}
        if end < 0:
            return {"ok": False, "reason": "Итоговая стоимость не может быть отрицательной."}

        external = []
        for flow in flows or []:
            try:
                day = _xirr_date(flow.get("date"))
                cf = float(flow.get("cf"))
            except (TypeError, ValueError, AttributeError):
                return {"ok": False, "reason": "Проверьте даты и суммы денежных потоков."}
            if not math.isfinite(cf):
                return {"ok": False, "reason": "Суммы денежных потоков должны быть конечными."}
            if day <= start_day or day > end_day:
                return {"ok": False, "reason": (
                    "Денежный поток выходит за границы периода. Поток на дату "
                    "стартового снимка включать не нужно.")}
            if cf:
                external.append((day, cf))
        external.sort(key=lambda item: item[0])
        all_flows = [(start_day, -start)] + external + [(end_day, end)]
        if not any(cf < 0 for _, cf in all_flows) or not any(cf > 0 for _, cf in all_flows):
            return {"ok": False, "reason": (
                "Для расчёта нужны и вложения, и итоговая стоимость или вывод: "
                "сейчас все денежные потоки имеют один знак.")}

        dated = [((day - start_day).days, cf) for day, cf in all_flows]
        lo, hi = -0.9999, 10.0
        npv_lo, npv_hi = _xirr_npv(dated, lo), _xirr_npv(dated, hi)
        if npv_lo == 0:
            rate = lo
        elif npv_hi == 0:
            rate = hi
        else:
            if (npv_lo > 0) == (npv_hi > 0):
                hi = 100.0
                npv_hi = _xirr_npv(dated, hi)
            if npv_hi == 0:
                rate = hi
            elif (npv_lo > 0) == (npv_hi > 0):
                return {"ok": False, "reason": (
                    "Не удалось найти ставку в разумном диапазоне. Проверьте знаки "
                    "и суммы пополнений, выводов и стоимости портфеля.")}
            else:
                rate = (lo + hi) / 2
                for _ in range(120):
                    mid = (lo + hi) / 2
                    npv_mid = _xirr_npv(dated, mid)
                    if npv_mid == 0:
                        lo = hi = mid
                        rate = mid
                        continue
                    if (npv_lo > 0) != (npv_mid > 0):
                        hi, npv_hi = mid, npv_mid
                    else:
                        lo, npv_lo = mid, npv_mid
                    rate = mid
        if not math.isfinite(rate) or rate < -0.9999:
            return {"ok": False, "reason": "Расчёт дал некорректную ставку. Проверьте входные данные."}
        profit = end - start + sum(cf for _, cf in external)
        if not math.isfinite(profit):
            return {"ok": False, "reason": "Результат в рублях слишком велик для расчёта."}
        return {
            "ok": True, "rate": rate, "profit_rub": profit,
            "start_date": start_day.isoformat(), "end_date": end_day.isoformat(),
            "days": (end_day - start_day).days,
            "flows_used": [{"date": day.isoformat(), "cf": cf} for day, cf in all_flows],
            "npv": _xirr_npv(dated, rate),
        }
    except (TypeError, ValueError, OverflowError, AttributeError):
        return {"ok": False, "reason": "Не удалось прочитать даты или суммы для расчёта XIRR."}


def select_xirr_start(history, desired_date, all_time=False):
    """Ближайший снимок: ±7 дней (при равенстве раньше), затем +30 дней."""
    points = {}
    for ts, value in history or []:
        try:
            dt = datetime.datetime.fromisoformat(str(ts).replace("Z", "+00:00"))
            amount = float(value)
            if math.isfinite(amount):
                points[dt.date()] = (dt, amount)
        except (TypeError, ValueError, OverflowError):
            continue
    dates = sorted(points)
    if not dates:
        return None
    if all_time:
        day = dates[0]
        dt, value = points[day]
        return {"date": day, "value": value, "ts": dt.isoformat(), "approximate": False}
    desired = _xirr_date(desired_date)
    near = [day for day in dates if abs((day - desired).days) <= 7]
    if near:
        day = min(near, key=lambda item: (abs((item - desired).days), item))
    else:
        later = [day for day in dates if 0 < (day - desired).days <= 30]
        if not later:
            return None
        day = min(later)
    dt, value = points[day]
    return {"date": day, "value": value, "ts": dt.isoformat(),
            "approximate": day != desired}


def _xirr_flow_day(flow):
    try:
        return _xirr_date(flow.get("date"))
    except (TypeError, ValueError, AttributeError):
        return None


def _xirr_api_fallback_key(flow, legacy_account_id=None):
    day = _xirr_flow_day(flow)
    try:
        amount = round(float(flow.get("amount")), 2)
    except (TypeError, ValueError):
        return None
    if not day:
        return None
    otype = str(flow.get("operation_type") or "")
    if not otype:
        otype = "OPERATION_TYPE_OUTPUT" if amount < 0 else "OPERATION_TYPE_INPUT"
    return (_flow_account_key(flow, legacy_account_id), day.isoformat(), amount, otype)


def xirr_contour_operations(pf, contour="broker", account_key=None):
    """Объединяет кэш API и старые потоки, не дублируя брокерские записи."""
    cfg = (pf or {}).get("tinvest") or {}
    legacy_id = cfg.get("account_id")
    cached = cached_xirr_operations(pf)
    cached = flows_for_contour(cached, contour, pf, account_key=account_key)
    existing = flows_for_contour((pf or {}).get("flows") or [], contour, pf,
                                 account_key=account_key)
    external = [dict(flow) for flow in cached if flow.get("category") == "external"]
    payments = [dict(flow) for flow in cached if flow.get("category") == "issuer_payment"]
    seen_ids = {(str(flow.get("account_key") or ""), str(flow.get("id")))
                for flow in external if flow.get("id")}
    seen_keys = {_xirr_api_fallback_key(flow, legacy_id) for flow in external}
    for original in existing:
        if original.get("source") != "tinvest":
            continue
        flow = dict(original)
        flow.setdefault("category", "external")
        id_key = (str(flow.get("account_key") or ""), str(flow.get("id")))
        key = _xirr_api_fallback_key(flow, legacy_id)
        if (flow.get("id") and id_key in seen_ids) or (key is not None and key in seen_keys):
            continue
        external.append(flow)
        if flow.get("id"):
            seen_ids.add(id_key)
        if key is not None:
            seen_keys.add(key)
    manual = [dict(flow) for flow in existing if flow.get("source") != "tinvest"]
    external.sort(key=lambda flow: (str(flow.get("date") or ""), str(flow.get("id") or "")))
    manual.sort(key=lambda flow: str(flow.get("date") or ""))
    payments.sort(key=lambda flow: str(flow.get("date") or ""))
    return {"external": external, "manual": manual, "payments": payments}


def _xirr_period(period_key, desired, history, operations, end_value, today,
                 include_payouts, all_time=False):
    missing_reason = (
        "Недостаточно истории снимков для этого периода. Сделайте снимок портфеля "
        "в другой день — с накоплением истории расчёт заработает")
    start = select_xirr_start(history, desired, all_time=all_time)
    if not start:
        return {"ok": False, "reason": missing_reason, "missing_history": True,
                "period": period_key, "end_date": today.isoformat()}
    start_day = start["date"]
    included = []
    rows = []
    active_api_signatures = set()
    for flow in operations["external"]:
        day = _xirr_flow_day(flow)
        try:
            amount = float(flow.get("amount"))
        except (TypeError, ValueError):
            continue
        if not day or not math.isfinite(amount) or not amount:
            continue
        is_payout = bool(flow.get("payout_to_card"))
        if start_day < day <= today:
            if is_payout and not include_payouts:
                rows.append({"date": day.isoformat(), "cf": -amount, "included": False,
                             "status": "payout_off", "kind": "Вывод выплат эмитента на карту",
                             "source": "брокер API", "status_label": "не учтено: настройка выключена"})
                continue
            included.append(flow)
            active_api_signatures.add((day.isoformat(), round(abs(amount), 2)))
            rows.append({"date": day.isoformat(), "cf": -amount, "included": True,
                         "status": "included",
                         "kind": ("Вывод выплат эмитента на карту" if is_payout else
                                  ("Пополнение" if amount > 0 else "Вывод")),
                         "source": "брокер API", "status_label": "учтено"})
        elif day == start_day:
            rows.append({"date": day.isoformat(), "cf": -amount, "included": False,
                         "status": "boundary", "kind": "Пополнение" if amount > 0 else "Вывод",
                         "source": "брокер API",
                         "status_label": "не учтено: уже входит в стартовый снимок"})
    for flow in operations["manual"]:
        day = _xirr_flow_day(flow)
        try:
            amount = float(flow.get("amount"))
        except (TypeError, ValueError):
            continue
        if not day or not math.isfinite(amount) or not amount:
            continue
        kind = "Пополнение" if amount > 0 else "Вывод"
        if start_day < day <= today:
            duplicate = (day.isoformat(), round(abs(amount), 2)) in active_api_signatures
            if not duplicate:
                included.append(flow)
            rows.append({"date": day.isoformat(), "cf": -amount, "included": not duplicate,
                         "status": "duplicate" if duplicate else "included", "kind": kind,
                         "source": "ручной",
                         "status_label": ("учтён один раз (совпадает с брокерским)"
                                          if duplicate else "учтено")})
        elif day == start_day:
            rows.append({"date": day.isoformat(), "cf": -amount, "included": False,
                         "status": "boundary", "kind": kind, "source": "ручной",
                         "status_label": "не учтено: уже входит в стартовый снимок"})
    result = compute_xirr(
        [{"date": _xirr_flow_day(flow), "cf": -float(flow["amount"])} for flow in included],
        start["value"], start_day, end_value, today)
    result.update({"period": period_key, "start_value": start["value"],
                   "end_value": float(end_value), "desired_date": _xirr_date(desired).isoformat(),
                   "approximate": start["approximate"], "all_time": all_time,
                   "include_payouts": include_payouts})
    if "days" not in result:
        result["days"] = (today - start_day).days
    result.setdefault("start_date", start_day.isoformat())
    result.setdefault("end_date", today.isoformat())
    rows.sort(key=lambda row: (row["date"], not row["included"], row["source"], row["kind"]))
    table = [{"date": start_day.isoformat(), "cf": -start["value"], "included": True,
              "status": "start", "kind": "Стартовая стоимость", "source": "снимок",
              "status_label": "поток в начале"}]
    table.extend(rows)
    table.append({"date": today.isoformat(), "cf": float(end_value), "included": True,
                  "status": "end", "kind": "Итоговая стоимость", "source": "текущий расчёт",
                  "status_label": "последний поток"})
    result["table_flows"] = table
    result["excluded_payments"] = [
        flow for flow in operations["payments"]
        if (_xirr_flow_day(flow) is not None and start_day < _xirr_flow_day(flow) <= today)]
    return result


def calculate_xirr_periods(pf, history, end_value, today, contour="broker", account_key=None):
    """Два заранее рассчитанных набора для трёх периодов, без запросов из JS."""
    operations = xirr_contour_operations(pf, contour, account_key)
    variants = {}
    for include_payouts, variant in ((False, "without"), (True, "with")):
        variants[variant] = {
            "12m": _xirr_period("12m", today - datetime.timedelta(days=365), history,
                                operations, end_value, today, include_payouts),
            "ytd": _xirr_period("ytd", datetime.date(today.year, 1, 1), history,
                                operations, end_value, today, include_payouts),
            "all": _xirr_period("all", today - datetime.timedelta(days=365), history,
                                operations, end_value, today, include_payouts, all_time=True),
        }
    warnings = []
    cfg = (pf or {}).get("tinvest") or {}
    if cfg.get("xirr_flow_warning"):
        warnings.append(str(cfg["xirr_flow_warning"]))
    for cache in (cfg.get("xirr_flow_cache") or {}).values():
        if cache.get("warning"):
            warnings.append(str(cache["warning"]))
    return {"variants": variants, "warnings": list(dict.fromkeys(warnings))}


# ---------------------------------------------------------------------------
# HTML-дашборд
# ---------------------------------------------------------------------------
PALETTE = ["#5b8def", "#34d399", "#fbbf24", "#f472b6",
           "#a78bfa", "#38bdf8", "#fb923c", "#94a3b8"]

CSS = """
:root {
  color-scheme: dark;
  --bg: #0d1117;
  --sidebar: #10151c;
  --surface: #161b22;
  --surface-raised: #1b222c;
  --surface-soft: #111720;
  --border: #272f3a;
  --border-soft: #202732;
  --text: #e6edf3;
  --text-soft: #c0cad5;
  --muted: #8b98a8;
  --blue: #6b97f0;
  --blue-strong: #4382e8;
  --green: #43d6a0;
  --red: #ff7878;
  --amber: #f2bc5c;
  --violet: #ae8cf5;
  --sidebar-width: 238px;
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
  font-synthesis: none;
}

* { box-sizing: border-box; margin: 0; padding: 0; }
html { background: var(--bg); scroll-behavior: smooth; }
body { min-width: 320px; background: var(--bg); color: var(--text); line-height: 1.5; font-size: 14px; }
button, input, select { font: inherit; }
button, a, input, select, summary { -webkit-tap-highlight-color: transparent; }
button { color: inherit; }
a { color: inherit; text-decoration: none; }
svg { fill: none; stroke: currentColor; stroke-width: 1.7; stroke-linecap: round; stroke-linejoin: round; flex: none; }
button, select, input { border: 1px solid var(--border); background: var(--surface-soft); color: var(--text); border-radius: 9px; }
button { cursor: pointer; }
button:hover { border-color: #4a617e; }
button:focus-visible, a:focus-visible, select:focus-visible, input:focus-visible, summary:focus-visible { outline: 2px solid var(--blue); outline-offset: 3px; }
[hidden] { display: none !important; }
::selection { background: #315d9c; color: white; }
.svg-defs { position: absolute; width: 0; height: 0; overflow: hidden; }
.skip-link { position: fixed; left: 16px; top: -60px; z-index: 200; padding: 10px 14px; border-radius: 8px; background: var(--blue-strong); color: white; }
.skip-link:focus { top: 16px; }

.sidebar { position: fixed; inset: 0 auto 0 0; z-index: 40; width: var(--sidebar-width); padding: 25px 15px 20px; background: var(--sidebar); border-right: 1px solid var(--border-soft); display: flex; flex-direction: column; }
.brand { display: flex; align-items: center; gap: 11px; padding: 0 10px 28px; }
.brand-mark { display: flex; align-items: flex-end; justify-content: center; gap: 3px; width: 34px; height: 34px; padding: 7px; border: 1px solid #315177; border-radius: 10px; background: linear-gradient(145deg, #1d3654, #172336); }
.brand-mark span { width: 4px; background: var(--blue); border-radius: 3px 3px 1px 1px; }
.brand-mark span:nth-child(1) { height: 8px; opacity: .65; }
.brand-mark span:nth-child(2) { height: 13px; opacity: .85; }
.brand-mark span:nth-child(3) { height: 18px; }
.brand strong { display: block; font-size: 16px; line-height: 1.2; letter-spacing: -.01em; }
.brand small { display: block; color: var(--muted); font-size: 11px; margin-top: 3px; letter-spacing: .02em; }
.close-menu { display: none !important; margin-left: auto; }
.nav-list { display: flex; flex-direction: column; gap: 5px; }
.nav-link { min-height: 45px; padding: 11px 12px; display: flex; align-items: center; gap: 11px; color: #98a5b5; border: 1px solid transparent; border-radius: 10px; font-size: 13px; font-weight: 550; transition: color .16s, background .16s, border-color .16s; }
.nav-link svg { width: 18px; height: 18px; color: #7c8b9e; }
.nav-link:hover { color: var(--text); background: #171e28; }
.nav-link.active { color: #edf4ff; background: #1a2940; border-color: #294365; }
.nav-link.active svg { color: #82aaff; }
.nav-badge { margin-left: auto; padding: 2px 5px; border-radius: 5px; background: #342b1b; color: var(--amber); font-size: 9px; font-weight: 700; letter-spacing: .02em; }
.sidebar-bottom { margin-top: auto; padding: 20px 3px 0; }
.sidebar-bottom > p { color: #657386; font-size: 11px; line-height: 1.65; padding: 14px 10px 0; }
.discipline-note { display: flex; align-items: center; gap: 9px; padding: 12px 10px; border: 1px solid var(--border); border-radius: 11px; background: #151c25; }
.discipline-note strong { display: block; font-size: 11px; font-weight: 600; }
.discipline-note small { display: block; margin-top: 2px; color: var(--muted); font-size: 10px; }
.discipline-note a { display: flex; margin-left: auto; color: var(--muted); }
.discipline-note a svg { width: 15px; }
.status-dot { display: inline-block; width: 7px; height: 7px; border-radius: 50%; background: var(--green); box-shadow: 0 0 0 3px #43d6a014; flex: none; }
.overlay { position: fixed; inset: 0; z-index: 35; background: #03070dc4; backdrop-filter: blur(3px); }

.main { margin-left: var(--sidebar-width); min-width: 0; padding: 0 30px; }
.topbar { max-width: 1240px; min-height: 90px; margin: 0 auto; display: flex; align-items: center; justify-content: space-between; gap: 18px; border-bottom: 1px solid var(--border-soft); }
.topbar-title { display: flex; align-items: center; gap: 12px; min-width: 0; }
.eyebrow { color: var(--muted); font-size: 11px; line-height: 1.2; margin-bottom: 5px; }
.topbar h1 { font-size: 19px; line-height: 1.2; letter-spacing: -.02em; }
.topbar-actions { display: flex; align-items: center; gap: 9px; }
.demo-badge { padding: 4px 8px; border: 1px solid #4d4128; border-radius: 6px; background: #211e16; color: #cdb785; font-size: 10px; white-space: nowrap; }
.avatar { width: 33px; height: 33px; display: grid; place-items: center; border-radius: 50%; background: #243752; border: 1px solid #345073; color: #b9d4ff; font-size: 12px; font-weight: 700; }
.icon-button { display: inline-grid; place-items: center; width: 34px; height: 34px; padding: 0; background: transparent; border-color: transparent; border-radius: 8px; }
.icon-button:hover { background: var(--surface-raised); }
.icon-button svg { width: 19px; height: 19px; }
.menu-button { display: none; }
.button { min-height: 35px; display: inline-flex; align-items: center; justify-content: center; gap: 7px; padding: 7px 12px; font-size: 12px; font-weight: 600; white-space: nowrap; transition: background .15s, border-color .15s; }
.button svg { width: 15px; height: 15px; }
.button.primary { background: #326fca; border-color: #3c79d4; color: white; }
.button.primary:hover { background: #3e7edc; border-color: #5b91e3; }
.button.secondary { background: #19212b; border-color: #303b48; color: var(--text-soft); }
.button.secondary:hover { background: #212c38; }
.small-button { min-height: 31px; padding: 5px 10px; font-size: 11px; }
.fixture-note { max-width: 1240px; margin: 15px auto 0; display: flex; align-items: center; gap: 7px; color: #7f8b99; font-size: 11px; }
.fixture-note svg { width: 14px; height: 14px; }
.page { max-width: 1240px; margin: 0 auto; padding: 26px 0 12px; animation: page-in .2s ease-out; }
@keyframes page-in { from { opacity: .3; transform: translateY(3px); } to { opacity: 1; transform: none; } }
.page-intro { min-height: 58px; display: flex; justify-content: space-between; align-items: flex-start; gap: 20px; margin-bottom: 20px; }
.page-intro h2 { font-size: 25px; line-height: 1.25; letter-spacing: -.035em; }
.page-intro p { color: var(--muted); font-size: 13px; margin-top: 6px; }
.section-kicker { display: block; color: var(--muted); font-size: 10px; font-weight: 650; letter-spacing: .07em; text-transform: uppercase; line-height: 1.4; margin-bottom: 5px; }
.as-of { color: var(--muted); font-size: 11px; padding-top: 7px; white-space: nowrap; }
.card { min-width: 0; background: var(--surface); border: 1px solid var(--border); border-radius: 14px; padding: 19px; }
.card + .card { }
.card-heading { display: flex; align-items: flex-start; justify-content: space-between; gap: 14px; margin-bottom: 17px; }
.card-heading h3 { font-size: 15px; line-height: 1.35; letter-spacing: -.01em; }
.card-heading select { padding: 5px 8px; color: var(--muted); font-size: 11px; }
.text-link, .metric-link { display: inline-flex; align-items: center; gap: 5px; color: #86aaf0; font-size: 11px; white-space: nowrap; }
.text-link svg, .metric-link svg { width: 13px; height: 13px; }
.text-link:hover, .metric-link:hover { color: #b4ceff; }
.soft-badge, .count-badge { display: inline-block; padding: 3px 7px; border-radius: 6px; background: #202833; color: #97a5b5; font-size: 10px; font-weight: 500; line-height: 1.3; white-space: nowrap; }
.count-badge { min-width: 23px; text-align: center; border-radius: 20px; }
.positive { color: var(--green) !important; }
.negative { color: var(--red) !important; }
.amber-text { color: var(--amber) !important; }
.green-text { color: var(--green) !important; }
.violet-text { color: var(--violet) !important; }
.muted-value { color: #667487; }
.small { font-size: 12px; }
.two-columns { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 16px; margin-top: 16px; }
.metrics-grid { display: grid; gap: 14px; margin-top: 16px; }
.metrics-grid.four { grid-template-columns: repeat(4, minmax(0, 1fr)); }
.metrics-grid.three { grid-template-columns: repeat(3, minmax(0, 1fr)); }
.metric { padding: 17px; }
.metric > span, .metric-top > span:first-child { color: var(--muted); font-size: 11px; }
.metric > strong { display: block; margin-top: 8px; font-size: 22px; line-height: 1.25; letter-spacing: -.025em; font-variant-numeric: tabular-nums; }
.metric > strong small { color: var(--muted); font-size: 12px; font-weight: 500; letter-spacing: 0; }
.metric > p { margin-top: 7px; color: var(--muted); font-size: 11px; line-height: 1.5; }
.metric-top { min-height: 20px; display: flex; align-items: center; justify-content: space-between; gap: 8px; }
.metric-top > svg { width: 18px; height: 18px; color: #778ba5; }
.metric-top > svg.green-icon { color: var(--green); }
.metric-top > svg.amber-icon { color: var(--amber); }
.metric .progress { margin-top: 12px; }
.metric-link { margin-top: 9px; }
.progress { height: 6px; overflow: hidden; border-radius: 10px; background: #252d38; }
.progress i { display: block; height: 100%; border-radius: inherit; background: var(--blue); }
.card-footnote { color: var(--muted); font-size: 11px; line-height: 1.6; margin-top: 14px; }
.scroll-hint { display: none; color: var(--muted); font-size: 10px; margin: -4px 0 10px; }
.table-scroll { max-width: 100%; overflow-x: auto; scrollbar-width: thin; scrollbar-color: #394656 transparent; }
table { width: 100%; border-collapse: collapse; font-size: 12px; font-variant-numeric: tabular-nums; }
th { padding: 10px 12px; color: #7e8b9a; border-bottom: 1px solid var(--border); font-size: 9px; font-weight: 600; letter-spacing: .05em; text-align: left; text-transform: uppercase; white-space: nowrap; }
td { padding: 13px 12px; border-bottom: 1px solid var(--border-soft); vertical-align: middle; }
tbody tr:last-child td { border-bottom: 0; }
tbody tr:hover { background: #1a202980; }
td strong { display: block; color: #dce5ee; font-size: 12px; font-weight: 600; }
td span { display: block; margin-top: 3px; color: var(--muted); font-size: 10px; }
.num { text-align: right; white-space: nowrap; }
.details-block { margin-top: 14px; padding-top: 11px; border-top: 1px solid var(--border-soft); }
.details-block summary, .analytic-card details summary { color: #94a3b5; font-size: 11px; cursor: pointer; list-style-position: inside; }
.details-block summary:hover, .analytic-card details summary:hover { color: var(--text); }
.details-block > p, .details-block details p, .analytic-card details p { max-width: 85ch; color: var(--muted); font-size: 11px; line-height: 1.65; margin-top: 9px; }
.status-ok { display: inline-flex; align-items: center; gap: 5px; color: var(--green); font-size: 10px; white-space: nowrap; }
.status-ok::before { content: ""; width: 5px; height: 5px; border-radius: 50%; background: var(--green); }
.info-box { padding: 12px; border: 1px solid #263d5a; border-radius: 9px; background: #121e2d; color: #93a9c2; font-size: 11px; line-height: 1.6; }
.xirr-card { margin-top: 20px; min-width: 0; }
.xirr-card.xirr-iis { border-color: #493d28; background: linear-gradient(140deg, #1b1b1a, var(--surface) 45%); }
.xirr-card.xirr-iis .section-kicker { color: var(--amber); }
.xirr-tabs { margin-bottom: 13px; }
.xirr-payout-option { display: flex; align-items: flex-start; gap: 9px; max-width: 760px; margin: 4px 0 18px; color: var(--text-soft); font-size: 12px; line-height: 1.5; cursor: pointer; }
.xirr-payout-option input { flex: none; margin-top: 2px; accent-color: var(--blue); }
.xirr-period-content { min-width: 0; }
.xirr-rate { font-size: 30px; line-height: 1.25; font-weight: 720; letter-spacing: -.03em; font-variant-numeric: tabular-nums; }
.xirr-rate > span { color: var(--muted); font-size: 14px; font-weight: 500; letter-spacing: 0; }
.xirr-result { margin-top: 9px; color: var(--text-soft); font-size: 14px; line-height: 1.55; }
.xirr-snapshot-note { margin-top: 5px; color: var(--muted); font-size: 11px; }
.xirr-help { max-width: 90ch; margin-top: 14px; color: var(--muted); font-size: 12px; line-height: 1.65; }
.xirr-unavailable { margin-top: 14px; }
.xirr-flow-table { min-width: 680px; }
.xirr-flow-excluded { opacity: .48; }
.xirr-flow-excluded .num { color: var(--muted) !important; }
.xirr-anchor { margin-top: 10px; color: var(--text-soft); font-size: 12px; line-height: 1.55; }
.xirr-dietz-value { margin-top: 12px; color: var(--text-soft); font-size: 20px; font-weight: 650; }
.xirr-card code { color: #b9d4ff; overflow-wrap: anywhere; }

/* Обзор */
.hero-card { min-height: 220px; display: grid; grid-template-columns: minmax(270px, .9fr) minmax(340px, 1.4fr); align-items: center; gap: 20px; padding: 28px 30px; overflow: hidden; border: 1px solid #273648; border-radius: 16px; background: radial-gradient(circle at 92% 0%, #1c325052, transparent 46%), linear-gradient(120deg, #151e29, #141a23); }
.label { color: #9eacbd; font-size: 12px; }
.hero-value { margin-top: 8px; font-size: clamp(32px, 3.2vw, 43px); line-height: 1.2; font-weight: 720; letter-spacing: -.045em; white-space: nowrap; font-variant-numeric: tabular-nums; }
.hero-value span { color: #9aabbf; font-size: .65em; font-weight: 500; }
.hero-main > .positive { margin-top: 11px; font-size: 13px; font-weight: 650; }
.hero-main > .positive span { margin-left: 6px; color: var(--muted); font-weight: 400; }
.hero-chart { align-self: end; min-width: 0; }
.hero-chart svg { display: block; width: 100%; height: 150px; overflow: visible; }
.hero-chart .area { fill: url(#hero-fill); stroke: none; }
.hero-chart .line { fill: none; stroke: var(--blue); stroke-width: 2.5; }
.hero-chart circle { fill: var(--surface); stroke: var(--blue); stroke-width: 3; }
.chart-caption { display: flex; justify-content: space-between; color: #6f7e90; font-size: 10px; padding: 0 2px; }
.account-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 16px; margin-top: 16px; }
.account-card { position: relative; overflow: hidden; }
.account-card::before { content: ""; position: absolute; top: 0; left: 19px; right: 19px; height: 2px; background: var(--blue); opacity: .8; }
.account-card.iis-accent::before { background: var(--amber); }
.account-kicker { display: block; min-height: 17px; color: var(--muted); font-size: 10px; margin-bottom: 4px; }
.account-kicker.blue { color: #87aaf0; }
.account-kicker.amber { color: #c5a668; }
.account-card h3 .soft-badge { margin-left: 5px; vertical-align: middle; }
.account-total { font-size: 28px; line-height: 1.3; font-weight: 680; letter-spacing: -.03em; font-variant-numeric: tabular-nums; }
.account-card > .positive { margin-top: 4px; }
.account-split { display: flex; gap: 24px; margin-top: 18px; padding-top: 13px; border-top: 1px solid var(--border-soft); }
.account-split span { color: var(--muted); font-size: 11px; }
.account-split b { color: var(--text-soft); margin-left: 5px; font-weight: 550; font-variant-numeric: tabular-nums; }
.overview-bottom { margin-top: 16px; }
.attention-list { list-style: none; }
.attention-list li { display: flex; align-items: flex-start; gap: 11px; padding: 12px 0; border-top: 1px solid var(--border-soft); }
.attention-list li:first-child { border-top: 0; padding-top: 0; }
.attention-list li:last-child { padding-bottom: 0; }
.attention-mark { width: 7px; height: 7px; margin-top: 6px; border-radius: 50%; flex: none; }
.amber-bg { background: var(--amber); }
.blue-bg { background: var(--blue); }
.green-bg { background: var(--green); }
.attention-list strong { font-size: 12px; font-weight: 600; }
.attention-list p { color: var(--muted); font-size: 11px; margin-top: 3px; }
.attention-list a { display: flex; margin: 3px 0 0 auto; color: #68798e; }
.attention-list a svg { width: 15px; height: 15px; }
.payment-preview > div { display: flex; align-items: center; gap: 10px; padding: 10px 0; border-top: 1px solid var(--border-soft); }
.payment-preview > div:first-child { border-top: 0; padding-top: 0; }
.payment-preview > div > span:nth-child(2) { min-width: 0; }
.payment-preview strong { display: block; font-size: 11px; font-weight: 600; }
.payment-preview small { display: block; color: var(--muted); font-size: 10px; margin-top: 2px; }
.payment-preview > div > b { margin-left: auto; font-size: 11px; white-space: nowrap; }
.date-box { width: 34px; flex: none; color: var(--muted); font-size: 9px; text-align: center; text-transform: uppercase; }
.date-box b { display: block; color: var(--text-soft); font-size: 15px; line-height: 1.1; }

/* Основной портфель */
.compact-metrics { margin-top: 0; }
.structure-grid { margin-top: 16px; }
.allocation-wrap { display: flex; align-items: center; gap: 28px; min-height: 180px; }
.donut { width: 150px; aspect-ratio: 1; flex: none; border-radius: 50%; display: grid; place-items: center; background: conic-gradient(var(--blue) 0 38%, var(--green) 38% 81%, var(--amber) 81% 100%); }
.donut::before { content: ""; grid-area: 1/1; width: 96px; aspect-ratio: 1; border-radius: 50%; background: var(--surface); }
.donut > div { z-index: 1; grid-area: 1/1; text-align: center; }
.donut strong { display: block; font-size: 14px; }
.donut span { display: block; color: var(--muted); font-size: 9px; margin-top: 3px; }
.legend { list-style: none; flex: 1; min-width: 0; }
.legend li { display: grid; grid-template-columns: 8px 1fr auto; gap: 6px 9px; align-items: center; padding: 8px 0; border-bottom: 1px solid var(--border-soft); }
.legend li:last-child { border-bottom: 0; }
.legend i { width: 7px; height: 7px; border-radius: 2px; grid-row: span 2; }
.legend span { font-size: 11px; }
.legend b { font-size: 12px; }
.legend small { grid-column: 2/4; color: var(--muted); font-size: 10px; }
.limit-row + .limit-row { margin-top: 18px; }
.limit-row > div:first-child { display: flex; justify-content: space-between; gap: 12px; color: var(--text-soft); font-size: 11px; margin-bottom: 8px; }
.limit-row b { font-weight: 600; }
.limit-row small { display: block; color: var(--muted); font-size: 10px; margin-top: 6px; }
.table-card { margin-top: 16px; }
.positions-table { min-width: 790px; }
.positions-table th:first-child, .positions-table td:first-child { padding-left: 4px; }
.table-explanation { max-width: 90ch; margin: -5px 0 14px; color: var(--muted); font-size: 11px; line-height: 1.6; }
.simple-line-chart { display: block; width: 100%; height: 205px; }
.simple-line-chart .grid-line, .benchmark-chart .grid-line { fill: none; stroke: #27303b; stroke-width: 1; stroke-dasharray: 3 5; }
.simple-line-chart .line, .benchmark-chart .line { fill: none; stroke: var(--blue); stroke-width: 2.3; }
.simple-line-chart .violet-line { stroke: var(--violet); opacity: .75; }
.simple-line-chart circle, .benchmark-chart circle { fill: var(--surface); stroke: var(--blue); stroke-width: 2.5; }
.simple-line-chart text, .benchmark-chart text { fill: #738094; stroke: none; font-size: 9px; }
.inline-legend { display: flex; justify-content: center; gap: 20px; color: var(--muted); font-size: 10px; }
.inline-legend span { display: flex; align-items: center; gap: 6px; }
.inline-legend i { width: 14px; height: 2px; border-radius: 2px; }
.recommendations { list-style: none; display: flex; flex-direction: column; gap: 15px; }
.recommendations li { display: flex; align-items: flex-start; gap: 10px; }
.recommendations li > span { display: grid; place-items: center; width: 23px; height: 23px; border: 1px solid #34465d; border-radius: 7px; background: #192638; color: #8eb4f5; font-size: 10px; flex: none; }
.recommendations strong { font-size: 12px; font-weight: 600; }
.recommendations p { color: var(--muted); font-size: 11px; margin-top: 3px; }
.mini-health { display: flex; flex-direction: column; gap: 8px; margin-top: 12px; }
.mini-health span { display: flex; justify-content: space-between; gap: 12px; color: var(--text-soft); font-size: 11px; }
.mini-health b { font-size: 10px; font-weight: 500; }

/* ИИС */
.account-context { display: flex; align-items: center; flex-wrap: wrap; gap: 9px; margin-bottom: 14px; padding: 10px 13px; border: 1px solid #3e3525; border-radius: 10px; background: #1b1915; color: #9d9586; font-size: 10px; }
.account-context strong { color: var(--amber); font-size: 11px; }
.amber-dot { background: var(--amber); box-shadow: 0 0 0 3px #f2bc5c14; }
.context-separator { height: 14px; width: 1px; background: #40392b; margin: 0 3px; }
.iis-summary { margin-top: 0; }
.total-metric { border-color: #493d28; background: linear-gradient(140deg, #1b1b1a, var(--surface)); }
.money-dot { width: 8px; height: 8px; border: 2px solid var(--green); border-radius: 50%; }
.iis-table { min-width: 900px; }
.iis-table tfoot td { border-top: 1px solid #36404b; border-bottom: 0; background: #19202a; color: var(--text-soft); font-weight: 600; }
.analytics-cards { align-items: stretch; }
.analytic-card { position: relative; }
.analytic-icon, .goal-icon { width: 34px; height: 34px; display: grid; place-items: center; border-radius: 9px; margin-bottom: 16px; }
.analytic-icon svg, .goal-icon svg { width: 17px; height: 17px; }
.blue-bg-soft { background: #1b2b43; color: #85aaf2; }
.green-bg-soft { background: #183229; color: var(--green); }
.amber-bg-soft { background: #332a1a; color: var(--amber); }
.analytic-value { margin: 6px 0 2px; font-size: 28px; line-height: 1.25; font-weight: 700; letter-spacing: -.03em; font-variant-numeric: tabular-nums; }
.analytic-value small { color: var(--muted); font-size: 12px; font-weight: 500; letter-spacing: 0; }
.analytic-card h3 { font-size: 12px; font-weight: 600; color: var(--text-soft); }
.analytic-card > p { color: var(--muted); font-size: 11px; line-height: 1.6; margin-top: 13px; }
.analytic-card details { margin-top: 12px; padding-top: 10px; border-top: 1px solid var(--border-soft); }
.coverage { margin-top: 14px; }
.coverage span { display: block; color: #9fb1c7; font-size: 10px; margin-top: 7px; }
.mini-comparison { display: flex; justify-content: space-between; gap: 8px; margin-top: 14px; padding: 8px 9px; border-radius: 7px; background: #131a22; color: var(--muted); font-size: 10px; }
.mini-comparison b { color: var(--text-soft); font-weight: 600; }
.coupon-chart-card { margin-top: 16px; }
.chart-total { text-align: right; }
.chart-total span { display: block; color: var(--muted); font-size: 9px; }
.chart-total strong { display: block; color: var(--amber); font-size: 13px; margin-top: 2px; }
.coupon-layout { display: grid; grid-template-columns: minmax(0, 1fr) 190px; gap: 24px; align-items: center; }
.coupon-chart { height: 195px; display: flex; align-items: stretch; gap: 8px; padding: 16px 6px 0; border-bottom: 1px solid #35404c; background: repeating-linear-gradient(to bottom, transparent 0, transparent 48px, #232c3622 49px); }
.bar-cell { min-width: 0; flex: 1; display: flex; flex-direction: column; align-items: stretch; }
.chart-bar { height: 154px; padding: 0; display: flex; align-items: flex-end; border: 0; background: transparent; border-radius: 4px 4px 0 0; overflow: hidden; }
.chart-bar i { display: block; width: 100%; height: var(--height); min-height: 0; border-radius: 4px 4px 1px 1px; background: linear-gradient(to top, #3c6db6, #6b97f0); opacity: .75; transition: opacity .15s, filter .15s; }
.chart-bar:hover i, .chart-bar.active i { opacity: 1; filter: brightness(1.16); }
.chart-bar.active { outline: none; }
.chart-bar.active i { background: linear-gradient(to top, #b58438, var(--amber)); }
.chart-bar.zero { border-bottom: 3px solid #3a4654; border-radius: 0; }
.chart-bar.zero i { display: none; }
.bar-cell > span { padding: 7px 0 0; color: var(--muted); font-size: 9px; text-align: center; }
.chart-baseline { display: flex; justify-content: space-between; color: #657386; font-size: 9px; margin-top: 10px; }
.chart-side { padding: 17px; border: 1px solid var(--border); border-radius: 11px; background: #131a23; }
.chart-side > strong { display: block; color: var(--amber); font-size: 24px; letter-spacing: -.03em; }
.chart-side > p { color: var(--muted); font-size: 10px; line-height: 1.6; margin-top: 8px; }
.average-note { margin-top: 12px; padding-top: 10px; border-top: 1px solid var(--border); color: #a8b4c2; font-size: 10px; line-height: 1.5; }
.principal-return { display: flex; align-items: center; gap: 12px; margin-top: 20px; padding: 13px; border: 1px solid #2c3541; border-radius: 10px; background: #131922; }
.principal-icon { width: 32px; height: 32px; display: grid; place-items: center; flex: none; border-radius: 8px; background: #202a36; color: #93a4b9; }
.principal-icon svg { width: 16px; height: 16px; }
.principal-return > div { min-width: 0; }
.principal-return strong { font-size: 11px; }
.principal-return p { color: var(--muted); font-size: 10px; margin-top: 3px; }
.principal-return > .soft-badge { margin-left: auto; }
.iis-rules { margin-top: 16px; }
.rules-grid { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 22px; }
.rules-grid > div + div { border-left: 1px solid var(--border); padding-left: 22px; }
.rules-grid span { color: var(--muted); font-size: 10px; }
.rules-grid strong { display: block; margin-top: 5px; font-size: 13px; }
.rules-grid p { color: var(--muted); font-size: 10px; line-height: 1.55; margin-top: 5px; }

/* Цели */
.goals-grid { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 16px; }
.goal-card { display: flex; flex-direction: column; }
.goal-top { display: flex; align-items: flex-start; justify-content: space-between; }
.goal-top .icon-button { color: var(--muted); letter-spacing: 2px; }
.goal-card h3 { font-size: 20px; letter-spacing: -.02em; }
.goal-amount { display: flex; flex-direction: column; margin-top: 18px; }
.goal-amount strong { font-size: 20px; letter-spacing: -.02em; font-variant-numeric: tabular-nums; }
.goal-amount span { color: var(--muted); font-size: 11px; margin-top: 3px; }
.goal-progress { height: 7px; margin-top: 14px; }
.goal-percent { display: flex; justify-content: space-between; gap: 8px; margin-top: 7px; }
.goal-percent b { font-size: 11px; }
.goal-percent span { color: var(--muted); font-size: 10px; }
.goal-dates { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 10px; margin-top: 18px; padding-top: 15px; border-top: 1px solid var(--border-soft); }
.goal-dates > div + div { padding-left: 10px; border-left: 1px solid var(--border-soft); }
.goal-dates span { display: block; min-height: 30px; color: var(--muted); font-size: 9px; line-height: 1.45; }
.goal-dates strong { display: block; margin-top: 4px; font-size: 12px; }
.goal-dates small { display: block; color: #778598; font-size: 9px; margin-top: 4px; }
.goal-insight { margin-top: 16px; padding: 10px; border-radius: 8px; background: #172335; color: #9cb3d2; font-size: 10px; line-height: 1.55; }
.green-insight { background: #152820; color: #8fbdae; }
.model-note { display: flex; align-items: flex-start; gap: 11px; margin-top: 16px; padding: 14px 16px; border: 1px solid #263d5a; border-radius: 11px; background: #111c2a; }
.model-note > svg { width: 17px; height: 17px; color: #80a9e9; margin-top: 1px; }
.model-note strong { font-size: 11px; color: #b8cbe4; }
.model-note p { color: #91a3b8; font-size: 10px; line-height: 1.65; margin-top: 3px; }
.model-note b { color: #b2c2d5; font-weight: 550; }
.monthly-plan { margin-top: 16px; }
.plan-total { display: flex; align-items: center; gap: 8px; }
.plan-total > span { color: var(--muted); font-size: 10px; }
.plan-total label { display: flex; align-items: center; gap: 4px; color: var(--muted); font-size: 11px; }
.plan-total input { width: 92px; padding: 6px 8px; text-align: right; font-weight: 650; font-variant-numeric: tabular-nums; }
.plan-layout { display: grid; grid-template-columns: minmax(0, 1.8fr) minmax(210px, .8fr); gap: 22px; }
.plan-steps { display: flex; flex-direction: column; gap: 9px; }
.plan-step { display: flex; align-items: center; gap: 12px; min-width: 0; padding: 13px; border: 1px solid var(--border-soft); border-radius: 10px; background: #131a23; }
.step-number { color: #52657b; font-size: 11px; font-weight: 700; }
.plan-step > div { min-width: 0; }
.plan-step .section-kicker { font-size: 8px; margin-bottom: 3px; }
.plan-step h4 { font-size: 12px; font-weight: 600; }
.plan-step p { color: var(--muted); font-size: 10px; margin-top: 3px; }
.plan-step > strong { margin-left: auto; font-size: 12px; white-space: nowrap; font-variant-numeric: tabular-nums; }
.plan-aside { padding: 15px; border: 1px solid var(--border-soft); border-radius: 10px; background: #131922; }
.plan-check { display: flex; align-items: flex-start; gap: 9px; padding: 11px 0; border-top: 1px solid var(--border-soft); }
.check-mark { width: 17px; height: 17px; display: grid; place-items: center; flex: none; border-radius: 50%; background: #19382d; color: var(--green); font-size: 10px; }
.plan-check strong { font-size: 10px; }
.plan-check p { color: var(--muted); font-size: 9px; line-height: 1.55; margin-top: 3px; }
.simple-checklist { list-style: none; display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 16px; }
.simple-checklist li { position: relative; padding-left: 18px; color: var(--text-soft); font-size: 11px; line-height: 1.6; }
.simple-checklist li::before { content: "✓"; position: absolute; left: 0; color: var(--green); }

.plan-tabs { flex: none; margin: 0; }
.allocation-plan { min-width: 0; }
.allocation-plan h4 { margin: 0 0 5px; font-size: 13px; }
.rebalance-controls { display: grid; grid-template-columns: minmax(170px, .45fr) minmax(0, 1fr); gap: 14px; align-items: end; margin-top: 16px; }
.rebalance-controls label, .rebalance-targets label { display: flex; flex-direction: column; gap: 6px; min-width: 0; color: var(--muted); font-size: 11px; }
.rebalance-controls input, .rebalance-targets input { width: 100%; min-width: 0; }
.rebalance-formula { min-width: 0; padding: 10px 12px; border: 1px solid var(--border-soft); border-radius: 9px; background: #131a23; color: var(--text-soft); font-size: 12px; overflow-wrap: anywhere; }
.rebalance-check { display: flex; align-items: flex-start; gap: 9px; margin-top: 14px; color: var(--text-soft); font-size: 12px; line-height: 1.5; cursor: pointer; }
.rebalance-check input { flex: none; margin-top: 2px; }
.rebalance-target-heading { display: flex; align-items: center; justify-content: space-between; gap: 12px; margin-top: 18px; }
.rebalance-targets { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 12px; margin-top: 10px; }
.rebalance-validation { display: flex; align-items: center; justify-content: space-between; gap: 12px; flex-wrap: wrap; }
.rebalance-validation[hidden] { display: none; }
.rebalance-actions { margin-top: 17px; }
.rebalance-result { min-width: 0; margin-top: 17px; }
.rebalance-summary { padding: 16px; border: 1px solid #2c4665; border-radius: 11px; background: #142235; }
.rebalance-summary > span { display: block; color: #91a8c3; font-size: 10px; text-transform: uppercase; letter-spacing: .06em; }
.rebalance-summary > strong { display: block; margin-top: 7px; color: #e0ebf8; font-size: 18px; line-height: 1.45; overflow-wrap: anywhere; }
.rebalance-summary > p { margin-top: 7px; color: #96a9bd; font-size: 11px; line-height: 1.55; }
.rebalance-structure { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 10px; margin-top: 12px; }
.rebalance-structure > div { min-width: 0; padding: 11px; border: 1px solid var(--border-soft); border-radius: 9px; background: #131a23; }
.rebalance-structure span, .rebalance-structure small { display: block; color: var(--muted); font-size: 10px; }
.rebalance-structure strong { display: block; margin: 5px 0; font-size: 13px; overflow-wrap: anywhere; }
.rebalance-deviation { margin-top: 12px; color: var(--text-soft); font-size: 12px; line-height: 1.6; }
.rebalance-table { min-width: 960px; }
.rebalance-skipped { list-style: none; margin-top: 10px; }
.rebalance-skipped li { display: grid; grid-template-columns: minmax(150px, .6fr) minmax(0, 1fr); gap: 14px; padding: 10px 0; border-top: 1px solid var(--border-soft); }
.rebalance-skipped li:first-child { border-top: 0; }
.rebalance-skipped strong { display: block; font-size: 11px; }
.rebalance-skipped span { display: block; margin-top: 3px; color: var(--muted); font-size: 10px; }
.rebalance-skipped p { color: var(--muted); font-size: 11px; line-height: 1.55; }
.rebalance-notes { margin-top: 12px; padding-left: 18px; color: var(--muted); font-size: 11px; line-height: 1.6; }

/* Выплаты */
.segmented { display: flex; padding: 3px; border: 1px solid var(--border); border-radius: 10px; background: var(--surface-soft); }
.segmented button { min-height: 30px; padding: 5px 10px; border: 0; background: transparent; color: var(--muted); font-size: 10px; }
.segmented button.active { background: #263b58; color: #dbe9ff; border-radius: 7px; }
.ladder-card { margin-top: 16px; }
.ladder-list { display: flex; flex-direction: column; gap: 13px; }
.ladder-list > div { display: grid; grid-template-columns: 42px minmax(100px, 1fr) 90px 180px; align-items: center; gap: 14px; }
.ladder-list > div > span { color: var(--text-soft); font-size: 11px; }
.ladder-track { height: 15px; background: #111720; border-radius: 4px; overflow: hidden; }
.ladder-track i { display: block; height: 100%; border-radius: 4px; background: linear-gradient(90deg, #3768ad, var(--blue)); }
.ladder-list strong { font-size: 11px; text-align: right; white-space: nowrap; }
.ladder-list small { color: var(--muted); font-size: 10px; }
.calendar-table { min-width: 520px; }
.duration-value { margin-bottom: 17px; }
.duration-value strong { display: block; font-size: 28px; letter-spacing: -.03em; }
.duration-value span { color: var(--muted); font-size: 10px; }
.scenario { display: flex; justify-content: space-between; gap: 12px; padding: 11px 0; border-top: 1px solid var(--border-soft); font-size: 11px; }
.scenario b { font-weight: 600; text-align: right; }
.payments-grid .info-box { margin-top: 15px; }

/* История и настройки */
.subtabs { display: flex; gap: 4px; padding: 4px; margin-bottom: 16px; width: fit-content; max-width: 100%; border: 1px solid var(--border); border-radius: 11px; background: #111720; }
.subtabs button { padding: 7px 13px; border: 0; border-radius: 7px; background: transparent; color: var(--muted); font-size: 11px; }
.subtabs button.active { color: var(--text); background: #25364d; }
.benchmark-stats { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 15px; margin-bottom: 14px; }
.benchmark-stats > div { padding: 11px 13px; border-radius: 9px; background: #131a23; }
.benchmark-stats span { display: block; color: var(--muted); font-size: 10px; }
.benchmark-stats strong { display: block; margin-top: 4px; font-size: 20px; }
.benchmark-chart { display: block; width: 100%; height: 240px; }
.benchmark-chart .amber-line { stroke: var(--amber); }
.benchmark-chart .amber-circle { stroke: var(--amber); }
.operation-row { display: flex; align-items: center; gap: 12px; padding: 12px 0; border-top: 1px solid var(--border-soft); }
.operation-row:first-of-type { border-top: 0; }
.operation-date { color: var(--muted); font-size: 10px; }
.operation-row > div { min-width: 0; }
.operation-row strong { display: block; font-size: 11px; }
.operation-row small { display: block; color: var(--muted); font-size: 9px; margin-top: 3px; }
.operation-row > b { margin-left: auto; font-size: 11px; white-space: nowrap; }
.expense-total { font-size: 26px; font-weight: 650; letter-spacing: -.03em; }
.expense-total span { display: block; color: var(--muted); font-size: 10px; font-weight: 400; letter-spacing: 0; }
.expense-split { display: flex; flex-direction: column; gap: 9px; margin-top: 19px; padding-top: 14px; border-top: 1px solid var(--border-soft); }
.expense-split span { display: flex; justify-content: space-between; color: var(--muted); font-size: 11px; }
.expense-split b { color: var(--text-soft); }
.settings-grid { margin-top: 0; }
.settings-form { display: flex; flex-direction: column; gap: 13px; }
.settings-form label, dialog label { display: flex; flex-direction: column; gap: 6px; color: var(--muted); font-size: 10px; }
.settings-form input, .settings-form select, dialog input { width: 100%; min-width: 0; padding: 9px 10px; color: var(--text-soft); font-size: 11px; }
.form-row { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 8px; }
.settings-form .button { align-self: flex-start; margin-top: 4px; }
.setting-status { display: flex; justify-content: space-between; gap: 10px; padding: 9px 0; border-top: 1px solid var(--border-soft); color: var(--muted); font-size: 10px; }
.setting-status b { color: var(--text-soft); font-weight: 500; text-align: right; }
.broker-card { margin-top: 16px; }
.broker-content { display: flex; align-items: center; justify-content: space-between; gap: 20px; }
.broker-content p { max-width: 80ch; color: var(--muted); font-size: 11px; line-height: 1.6; }
.broker-content p b { color: var(--text-soft); }
.broker-accounts { display: flex; gap: 18px; flex-wrap: wrap; margin-top: 13px; }
.broker-accounts span { display: flex; align-items: center; gap: 6px; color: #9eadbd; font-size: 10px; }
.broker-accounts i { width: 5px; height: 5px; border-radius: 50%; background: var(--green); }

.footer { max-width: 1240px; margin: 24px auto 0; padding: 20px 0 26px; border-top: 1px solid var(--border-soft); color: #637083; font-size: 10px; line-height: 1.65; text-align: center; }
.toast { position: fixed; right: 22px; bottom: 22px; z-index: 100; max-width: min(360px, calc(100vw - 32px)); padding: 11px 15px; border: 1px solid #3b5f8d; border-radius: 10px; background: #1c304a; color: #e2eeff; box-shadow: 0 12px 32px #0006; font-size: 12px; opacity: 0; transform: translateY(10px); pointer-events: none; transition: opacity .2s, transform .2s; }
.toast.visible { opacity: 1; transform: none; }
dialog { width: min(420px, calc(100vw - 32px)); padding: 22px; border: 1px solid #364457; border-radius: 15px; background: var(--surface); color: var(--text); box-shadow: 0 24px 80px #0008; }
dialog::backdrop { background: #03070dcc; backdrop-filter: blur(4px); }
dialog form { display: flex; flex-direction: column; gap: 15px; }
.dialog-heading { display: flex; align-items: center; justify-content: space-between; }
.dialog-heading h2 { font-size: 18px; }
.dialog-actions { display: flex; justify-content: flex-end; gap: 9px; margin-top: 4px; }

@media (min-width: 1500px) {
  :root { --sidebar-width: 252px; }
  .main { padding: 0 40px; }
  .page, .topbar, .fixture-note, .footer { max-width: 1320px; }
}

@media (max-width: 1180px) {
  .main { padding: 0 22px; }
  .metrics-grid.four { grid-template-columns: repeat(2, minmax(0, 1fr)); }
  .goals-grid { grid-template-columns: 1fr; }
  .goal-card { display: grid; grid-template-columns: 1fr 1fr; column-gap: 25px; }
  .goal-top, .goal-card > .section-kicker, .goal-card h3, .goal-amount, .goal-progress, .goal-percent { grid-column: 1; }
  .goal-dates { grid-column: 2; grid-row: 1/6; margin-top: 0; padding-top: 0; border-top: 0; align-content: center; }
  .goal-insight { grid-column: 1/3; }
  .hero-card { grid-template-columns: minmax(260px, .9fr) minmax(280px, 1.2fr); }
  .analytics-cards { grid-template-columns: 1fr; }
  .analytic-card { display: grid; grid-template-columns: 44px 1fr; column-gap: 10px; }
  .analytic-card .analytic-icon { grid-row: 1/5; }
  .analytic-card .section-kicker, .analytic-card .analytic-value, .analytic-card h3 { grid-column: 2; }
  .analytic-card .coverage, .analytic-card .mini-comparison, .analytic-card > p, .analytic-card details { grid-column: 1/3; }
  .analytic-card > p { margin-top: 10px; }
  .plan-layout { grid-template-columns: 1fr; }
  .plan-aside { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 12px; }
  .plan-aside > .section-kicker, .plan-aside > .card-footnote { grid-column: 1/4; }
  .plan-check { border-top: 0; padding: 4px 0; }
}

@media (max-width: 960px) {
  :root { --sidebar-width: 210px; }
  .nav-link { padding-left: 9px; padding-right: 9px; font-size: 12px; gap: 8px; }
  .nav-badge { display: none; }
  .main { padding: 0 18px; }
  .hero-card { padding: 23px; }
  .hero-value { font-size: 32px; }
  .account-split { flex-direction: column; gap: 5px; }
  .two-columns { grid-template-columns: 1fr; }
  .structure-grid, .payments-grid { grid-template-columns: 1fr; }
  .coupon-layout { grid-template-columns: 1fr; }
  .chart-side { display: grid; grid-template-columns: 1fr auto; gap: 3px 15px; }
  .chart-side > p { grid-column: 1/3; }
  .average-note { grid-column: 1/3; }
  .simple-checklist { grid-template-columns: 1fr; gap: 9px; }
  .ladder-list > div { grid-template-columns: 40px minmax(90px, 1fr) 85px; }
  .ladder-list small { grid-column: 2/4; margin-top: -9px; }
}

@media (max-width: 760px) {
  :root { --sidebar-width: 280px; }
  body.menu-open { overflow: hidden; }
  .sidebar { width: min(290px, 86vw); transform: translateX(-105%); visibility: hidden; transition: transform .22s ease, visibility .22s; box-shadow: 18px 0 60px #0008; }
  .sidebar.open { transform: translateX(0); visibility: visible; }
  .brand { padding-bottom: 25px; }
  .close-menu { display: inline-grid !important; }
  .nav-link { min-height: 48px; padding: 12px; font-size: 13px; gap: 11px; }
  .nav-badge { display: inline-block; }
  .main { margin-left: 0; padding: 0 16px; }
  .topbar { min-height: 74px; }
  .topbar h1 { font-size: 17px; }
  .eyebrow { font-size: 9px; }
  .menu-button { display: inline-grid; margin-left: -6px; }
  .demo-badge { display: none; }
  .avatar { display: none; }
  .refresh-button { width: 34px; padding: 0; }
  .refresh-button span { display: none; }
  .fixture-note { margin-top: 11px; align-items: flex-start; font-size: 10px; line-height: 1.45; }
  .fixture-note svg { margin-top: 1px; }
  .page { padding-top: 20px; }
  .page-intro { gap: 12px; margin-bottom: 17px; }
  .page-intro h2 { font-size: 22px; }
  .page-intro p { font-size: 11px; line-height: 1.5; }
  .page-intro > .button { padding: 7px 9px; font-size: 10px; }
  .page-intro > .button svg { display: none; }
  .as-of { display: none; }
  .hero-card { min-height: 0; grid-template-columns: 1fr; gap: 14px; padding: 22px 19px 14px; }
  .hero-value { font-size: 34px; }
  .hero-chart svg { height: 105px; }
  .account-grid { grid-template-columns: 1fr; }
  .account-split { flex-direction: row; gap: 18px; }
  .metrics-grid.three, .metrics-grid.four { grid-template-columns: 1fr; }
  .metrics-grid { gap: 10px; margin-top: 10px; }
  .metric { padding: 15px; }
  .metric > strong { font-size: 21px; }
  .card { padding: 16px; border-radius: 12px; }
  .card-heading { gap: 10px; margin-bottom: 14px; }
  .card-heading h3 { font-size: 14px; }
  .card-heading .soft-badge { white-space: normal; text-align: right; }
  .overview-bottom, .two-columns { gap: 10px; margin-top: 10px; }
  .allocation-wrap { gap: 20px; }
  .donut { width: 125px; }
  .donut::before { width: 80px; }
  .donut strong { font-size: 12px; }
  .table-card { margin-top: 10px; }
  .scroll-hint { display: block; }
  .account-context { line-height: 1.5; }
  .context-separator { display: none; }
  .account-context > span:last-child { flex-basis: 100%; padding-left: 16px; }
  .iis-summary { margin-top: 0; }
  .analytic-card { display: block; }
  .analytic-card .analytic-icon { margin-bottom: 13px; }
  .coupon-chart { height: 170px; gap: 4px; padding-left: 0; padding-right: 0; }
  .chart-bar { height: 129px; }
  .bar-cell > span { font-size: 8px; }
  .chart-baseline { font-size: 8px; }
  .principal-return { align-items: flex-start; flex-wrap: wrap; }
  .principal-return > .soft-badge { margin-left: 44px; }
  .rules-grid { grid-template-columns: 1fr; gap: 13px; }
  .rules-grid > div + div { border-left: 0; border-top: 1px solid var(--border-soft); padding: 13px 0 0; }
  .goal-card { display: flex; }
  .goal-top, .goal-card > .section-kicker, .goal-card h3, .goal-amount, .goal-progress, .goal-percent, .goal-dates, .goal-insight { grid-column: auto; grid-row: auto; }
  .goal-dates { margin-top: 18px; padding-top: 15px; border-top: 1px solid var(--border-soft); }
  .goal-dates > div + div { padding-left: 12px; border-left: 1px solid var(--border-soft); }
  .model-note { padding: 12px; }
  .monthly-plan .card-heading { flex-direction: column; }
  .plan-total { width: 100%; flex-wrap: wrap; }
  .plan-total > span { margin-right: auto; }
  .plan-tabs { display: grid; grid-template-columns: minmax(0, 1fr); overflow: visible; }
  .plan-tabs button { white-space: normal; }
  .rebalance-controls, .rebalance-targets, .rebalance-structure { grid-template-columns: minmax(0, 1fr); }
  .rebalance-target-heading { align-items: flex-start; flex-direction: column; }
  .rebalance-skipped li { grid-template-columns: minmax(0, 1fr); gap: 6px; }
  .plan-step { align-items: flex-start; gap: 9px; padding: 11px; }
  .plan-step > strong { padding-top: 15px; font-size: 11px; }
  .plan-aside { display: block; }
  .plan-check { border-top: 1px solid var(--border-soft); padding: 11px 0; }
  .segmented { width: 100%; order: 2; }
  .segmented button { flex: 1; }
  #page-payments .page-intro { flex-direction: column; }
  .ladder-list > div { grid-template-columns: 38px minmax(70px, 1fr) 77px; gap: 9px; }
  .subtabs { width: 100%; overflow-x: auto; }
  .subtabs button { flex: 1; padding: 7px 9px; white-space: nowrap; font-size: 10px; }
  .benchmark-stats { grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 8px; }
  .benchmark-chart { height: auto; min-height: 160px; }
  .form-row { grid-template-columns: 1fr; }
  .broker-content { align-items: flex-start; flex-direction: column; }
  .toast { right: 16px; bottom: 16px; }
}

@media (max-width: 420px) {
  .main { padding: 0 13px; }
  .topbar-title { gap: 7px; }
  .page-intro { flex-wrap: wrap; }
  .page-intro > .button { margin-top: 2px; }
  .hero-value { font-size: 31px; }
  .hero-main > .positive span { display: block; margin: 3px 0 0; }
  .account-total { font-size: 25px; }
  .account-card h3 .soft-badge { display: table; margin: 5px 0 0; }
  .account-split { flex-direction: column; gap: 5px; }
  .account-split b { float: right; }
  .account-split span { display: flex; justify-content: space-between; }
  .allocation-wrap { gap: 14px; }
  .donut { width: 108px; }
  .donut::before { width: 70px; }
  .legend li { gap: 4px 7px; }
  .goal-dates { gap: 8px; }
  .goal-dates strong { font-size: 11px; }
  .plan-step { flex-wrap: wrap; }
  .plan-step > div { flex: 1; }
  .plan-step > strong { width: 100%; padding: 0 0 0 27px; text-align: left; }
  .plan-total > span { flex-basis: 100%; }
  .iis-rules .card-heading { flex-direction: column; }
  .operation-row { flex-wrap: wrap; gap: 7px 10px; }
  .operation-row > b { margin-left: 0; flex-basis: 100%; padding-left: 80px; }
}

@media (prefers-reduced-motion: reduce) {
  html { scroll-behavior: auto; }
  *, *::before, *::after { animation: none !important; transition: none !important; }
}


/* Совместимость рабочих карточек и форм с дизайн-системой prototype */
.card h2, .card h3 { color: var(--text); font-size: 15px; font-weight: 600; line-height: 1.35; letter-spacing: -.01em; text-transform: none; margin-bottom: 12px; }
.card h2 { display: block; }
.big { font-size: 28px; line-height: 1.3; font-weight: 680; letter-spacing: -.03em; font-variant-numeric: tabular-nums; }
.muted { color: var(--muted); font-size: 11px; line-height: 1.55; }
.up { color: var(--green) !important; }
.down { color: var(--red) !important; }
.delta { margin-top: 5px; font-size: 12px; font-weight: 600; }
.badge { display: inline-block; padding: 3px 7px; border-radius: 6px; background: #202833; color: #97a5b5; font-size: 10px; }
.badge.iis { background: #342b1b; color: var(--amber); }
button { padding: 7px 12px; font-size: 12px; font-weight: 600; }
button.primary { background: #326fca; border-color: #3c79d4; color: #fff; }
button.secondary { background: #19212b; border-color: #303b48; color: var(--text-soft); }
button.danger { padding: 4px 8px; background: transparent; color: var(--red); }
button:disabled { opacity: .55; cursor: wait; }
input, select { padding: 7px 9px; min-width: 0; }
.topbar-actions select { max-width: 112px; color: var(--muted); font-size: 11px; padding: 6px 8px; }
.topbar-actions .button { flex: none; }
.snapshot-button svg { width: 15px; height: 15px; }
.fixture-note { line-height: 1.5; }
.metrics-grid.auto-fit { grid-template-columns: repeat(auto-fit, minmax(220px, 1fr)); }
.grid { display: grid; grid-template-columns: minmax(0, 1fr); gap: 16px; margin-top: 16px; min-width: 0; }
.grid.g2 { grid-template-columns: repeat(2, minmax(0, 1fr)); }
.grid.g3 { grid-template-columns: repeat(3, minmax(0, 1fr)); }
.grid.g4 { grid-template-columns: repeat(4, minmax(0, 1fr)); }
.page > .card, .page > .grid, .page > .bond-planning, .page > .info-note, .page > .settings-block { margin-top: 16px; }
.card .big { margin: 5px 0; }
.card .inline-form { margin-top: 12px; }
.inline-form { display: flex; gap: 8px; flex-wrap: wrap; align-items: center; padding-top: 12px; border-top: 1px solid var(--border-soft); }
.inline-form input, .inline-form select { max-width: 100%; }
.inline-form #addQuery, .inline-form #addNote { flex: 1; min-width: 140px; }
.qty-input { width: 76px; text-align: right; padding: 5px 7px; }
.avg-input { width: 90px; text-align: right; padding: 5px 7px; }
.amount-input { width: 130px; text-align: right; font-size: 16px; font-weight: 650; }
.sector-select { max-width: 140px; padding: 4px; font-size: 11px; }
#cashInput { width: 110px; }
#feeInput { width: 85px; }
.allocation { display: flex; align-items: center; gap: 20px; flex-wrap: wrap; }
.legend { display: flex; flex-direction: column; gap: 8px; }
.legend .row { display: flex; align-items: center; gap: 8px; font-size: 12px; }
.dot { width: 9px; height: 9px; border-radius: 3px; flex: none; }
.bar { height: 6px; overflow: hidden; border-radius: 10px; background: #252d38; margin-top: 8px; }
.bar > i { display: block; height: 100%; border-radius: inherit; background: var(--blue); }
.progress { margin-top: 8px; }
.info-note, .info-box { margin-top: 14px; padding: 12px 14px; border: 1px solid #263d5a; border-radius: 10px; background: #121e2d; color: #93a9c2; font-size: 11px; line-height: 1.6; }
.warn { margin-top: 12px; padding: 11px 14px; border: 1px solid #6b4a1f; border-radius: 10px; background: #2d1f16; color: #e6c58d; font-size: 12px; line-height: 1.55; }
.details-block { margin-top: 14px; }
.details-block > .card { border: 0; padding: 12px 0 0; background: transparent; }
.details-block summary h2 { display: inline; }
.help-details { margin-top: 13px; padding-top: 10px; border-top: 1px solid var(--border-soft); }
.help-details > summary, .month-details > summary { cursor: pointer; color: #94a3b5; font-size: 11px; list-style-position: inside; }
.help-copy { max-width: 85ch; margin-top: 9px; color: var(--muted); font-size: 11px; line-height: 1.65; }
.help-copy p + p { margin-top: 9px; }
.diag { margin-top: 10px; border-top: 1px solid var(--border-soft); padding-top: 8px; }
.diag summary { cursor: pointer; color: var(--muted); font-size: 11px; }
.table-explanation { max-width: 90ch; }
.table-scroll { margin-top: 12px; }
.positions-main { min-width: 1050px; }
.cashflow-table { min-width: 650px; }
.scenario-table { min-width: 550px; }
.month-details { min-width: 150px; }
.event-list { list-style: none; min-width: 430px; margin: 9px 0 10px; font-size: 11px; }
.event-list li { display: flex; justify-content: space-between; align-items: flex-start; gap: 18px; padding: 7px 0; border-top: 1px solid var(--border-soft); }
.event-list li > span { min-width: 0; }
.event-list li > b { flex: none; }
.coupon-stats { display: flex; gap: 20px; flex-wrap: wrap; margin-bottom: 14px; padding-bottom: 12px; border-bottom: 1px solid var(--border-soft); }
.analysis-metrics { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 16px; margin-bottom: 16px; }
.analysis-metric { min-width: 0; border-top: 1px solid var(--border); padding-top: 10px; }
.analysis-value { margin: 5px 0; font-size: 23px; line-height: 1.25; font-weight: 720; letter-spacing: -.025em; font-variant-numeric: tabular-nums; overflow-wrap: anywhere; }
.bond-planning { margin-top: 24px; min-width: 0; }
.bond-section-head { max-width: 800px; padding: 0 2px; }
.bond-section-head h2 { font-size: 21px; line-height: 1.25; }
.bond-section-head p { margin-top: 7px; color: var(--muted); font-size: 12px; line-height: 1.6; }
.bond-card { margin-top: 16px; }
.maturity-row + .maturity-row { margin-top: 17px; }
.maturity-label { display: flex; justify-content: space-between; align-items: baseline; gap: 12px; font-size: 12px; }
.plan { display: flex; flex-direction: column; gap: 9px; }
.step { display: flex; align-items: center; gap: 12px; min-width: 0; padding: 13px; border: 1px solid var(--border-soft); border-radius: 10px; background: #131a23; }
.step > span:nth-child(2) { min-width: 0; color: var(--text-soft); font-size: 12px; }
.tag { flex: none; padding: 3px 9px; border-radius: 999px; font-size: 10px; font-weight: 700; text-transform: uppercase; }
.cost { margin-left: auto; font-weight: 700; white-space: nowrap; font-variant-numeric: tabular-nums; }
ul.rem { list-style: none; display: flex; flex-direction: column; gap: 8px; }
ul.rem li { color: var(--text-soft); font-size: 12px; line-height: 1.55; }
ul.rem li::before { content: "• "; color: var(--blue); font-weight: 700; }
.chart-wrap { position: relative; min-height: 80px; }
.chart-wrap svg { display: block; max-width: 100%; cursor: crosshair; touch-action: none; }
.chart-tooltip { position: absolute; z-index: 8; pointer-events: none; display: none; max-width: 260px; padding: 8px 10px; border: 1px solid #484f58; border-radius: 9px; background: #0d1117f2; box-shadow: 0 6px 18px #0008; font-size: 11px; line-height: 1.5; white-space: nowrap; }
.chart-summary { display: flex; gap: 14px; flex-wrap: wrap; align-items: baseline; margin: 0 0 8px; color: var(--muted); font-size: 13px; }
.chart-hint { margin-left: auto; color: var(--muted); font-size: 12px; }
.chart-wrap svg text, .hero-chart svg text { stroke: none !important; font-family: inherit; font-weight: 400; font-size: 12px !important; }
.hero-chart .chart-wrap { min-height: 220px; }
.hero-chart .chart-wrap > svg { width: 100%; height: 220px; }
.hero-chart .chart-wrap > p { display: grid; min-height: 145px; place-items: center; text-align: center; }
.donut-seg { transition: stroke-width .15s, opacity .15s; cursor: pointer; }
.donut-seg:hover { stroke-width: 20; opacity: .88; }
.iis-toolbar { display: flex; align-items: center; justify-content: space-between; gap: 12px; margin-bottom: 14px; }
.iis-toolbar > label { display: flex; align-items: center; gap: 8px; white-space: nowrap; }
.iis-toolbar .subtabs { margin-bottom: 0; }
.iis-panel > .metrics-grid, .iis-panel > .card { margin-top: 14px; }
.iis-panel .iis-summary { margin-top: 0; }
.iis-panel .analytics-cards { margin-top: 16px; }
.iis-panel .analytic-card > p { color: var(--muted); }
.iis-panel .analytic-value { font-size: 27px; }
.iis-panel .analytic-value small { color: var(--muted); font-size: 11px; font-weight: 500; }
.iis-panel tfoot td { border-top: 1px solid #36404b; border-bottom: 0; background: #19202a; color: var(--text-soft); font-weight: 600; }
.iis-panel tfoot td span { font-weight: 400; }
.iis-panel .positive > strong, .iis-panel .negative > strong { color: inherit; }
.iis-panel .chart-bar { padding: 0; }
.iis-rules { margin-top: 16px; }
.settings-block > summary { cursor: pointer; list-style-position: inside; }
.settings-block > summary h2 { display: inline; }
.settings-block > .card { margin-top: 14px; }
.broker-accounts { display: grid; gap: 8px; margin-top: 12px; padding: 10px 12px; border: 1px solid var(--border); border-radius: 10px; }
.broker-accounts legend { padding: 0 5px; color: var(--muted); font-size: 11px; }
.broker-account { display: flex; align-items: flex-start; gap: 9px; cursor: pointer; }
.broker-account input { margin-top: 4px; flex: none; }
.broker-account span { display: flex; flex-direction: column; gap: 2px; }
.broker-account small { color: var(--muted); font-size: 11px; }
.sync-payments { display: flex; align-items: center; gap: 8px; margin-top: 11px; color: var(--text-soft); font-size: 12px; }
#tinvestToken { flex: 1; min-width: 200px; }
.form-row { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 8px; }

@media (max-width: 1180px) {
  .grid.g4, .metrics-grid.auto-fit { grid-template-columns: repeat(2, minmax(0, 1fr)); }
  .grid.g3 { grid-template-columns: repeat(2, minmax(0, 1fr)); }
}
@media (max-width: 900px) {
  .grid.g2 { grid-template-columns: minmax(0, 1fr); }
}
@media (max-width: 760px) {
  .topbar-actions { flex-wrap: wrap; justify-content: flex-end; gap: 7px; }
  .topbar-actions select { width: 86px; padding: 5px; font-size: 10px; }
  .snapshot-button { width: 34px; padding: 0; }
  .snapshot-button span { display: none; }
  .grid.g3, .grid.g4, .metrics-grid.auto-fit { grid-template-columns: minmax(0, 1fr); }
  .analysis-metrics { grid-template-columns: minmax(0, 1fr); gap: 8px; }
  .iis-toolbar { align-items: stretch; flex-direction: column; }
  .iis-toolbar > label { justify-content: space-between; white-space: normal; }
  .iis-toolbar .subtabs { width: 100%; }
  .step { align-items: flex-start; }
  .step .cost { padding-top: 3px; }
  .form-row { grid-template-columns: minmax(0, 1fr); }
}
@media (max-width: 420px) {
  .topbar { gap: 10px; }
  .topbar-title { gap: 7px; }
  .topbar-actions { max-width: 180px; }
  .hero-chart .chart-wrap > svg { height: 115px; }
  .hero-chart .chart-wrap { min-height: 110px; }
  .step { flex-wrap: wrap; }
  .step .cost { width: 100%; margin-left: 0; padding-left: 27px; }
}

/* Десктопная читаемость и пользовательский масштаб */
:root { --ui-scale: 1; }
.scale-control { display: inline-flex; align-items: center; padding: 3px; border: 1px solid var(--border); border-radius: 10px; background: var(--surface-soft); }
.scale-control button { min-height: 30px; padding: 4px 8px; border: 0; background: transparent; color: var(--muted); font-size: 12px; }
.scale-control button.active { border-radius: 7px; background: #263b58; color: #dbe9ff; }
.scale-label { color: var(--muted); font-size: 12px; white-space: nowrap; }
dialog { margin: auto; }
.goal-menu { position: relative; }
.goal-actions { position: absolute; z-index: 20; top: 36px; right: 0; min-width: 150px; padding: 5px; border: 1px solid var(--border); border-radius: 10px; background: var(--surface-raised); box-shadow: 0 12px 30px #0008; }
.goal-actions button { display: block; width: 100%; padding: 8px 9px; border: 0; background: transparent; color: var(--text-soft); text-align: left; font-size: 12px; }
.goal-actions button:hover { background: #263447; }
.plan-total-summary { display: flex; align-items: center; justify-content: space-between; gap: 14px; flex-wrap: wrap; margin-bottom: 16px; padding: 11px 13px; border: 1px solid var(--border-soft); border-radius: 10px; background: #131a23; color: var(--muted); font-size: 13px; }
.plan-total-summary label { display: flex; align-items: center; gap: 7px; }
.plan-total-summary input { width: 72px; padding: 5px 7px; }
.topbar, .page, .fixture-note, .footer { zoom: var(--ui-scale); width: calc(100% / var(--ui-scale)); max-width: calc(1840px / var(--ui-scale)); }
.donut-svg { width: 190px; height: 190px; flex: none; }
.history-chart { display: block; width: 100%; height: auto; min-height: 170px; }
.hero-chart { width: 100%; min-width: 0; }
.hero-chart svg.hero-sparkline { display: block; width: 100%; height: 240px; }
.hero-placeholder { display: grid; min-height: 180px; place-items: center; color: var(--muted); font-size: 13px; text-align: center; }

@media (min-width: 761px) {
  :root { --sidebar-width: 256px; }
  body { font-size: 15px; line-height: 1.5; }
  .main { margin-left: var(--sidebar-width); padding: 0 32px; min-width: 0; }
  .page, .topbar, .footer, .fixture-note { max-width: calc(1840px / var(--ui-scale)); margin: 0 auto; width: calc(100% / var(--ui-scale)); }
  .sidebar { padding: 27px 16px 22px; }
  .brand strong { font-size: 18px; }
  .brand small { font-size: 12px; }
  .nav-link { min-height: 48px; font-size: 14.5px; }
  .nav-link svg { width: 20px; height: 20px; }
  .nav-badge { font-size: 11px; }
  .sidebar-bottom > p { font-size: 12px; }
  .discipline-note strong { font-size: 12px; }
  .discipline-note small { font-size: 11px; }
  .topbar { min-height: 94px; }
  .topbar h1 { font-size: 24px; }
  .eyebrow { font-size: 13px; }
  .topbar-actions .button { min-height: 38px; font-size: 13.5px; }
  .topbar-actions select { font-size: 12.5px; }
  .page-intro h2 { font-size: 28px; }
  .page-intro p { font-size: 14px; }
  .section-kicker { font-size: 11.5px; }
  .card { padding: 22px; border-radius: 16px; }
  .card h2, .card h3 { font-size: 16px; }
  .goal-card h3 { font-size: 22px; }
  .simple-checklist li { font-size: 13px; }
  .metrics-grid, .two-columns, .grid, .account-grid, .goals-grid { gap: 20px; }
  .table-card, .two-columns, .grid, .coupon-chart-card, .ladder-card, .monthly-plan { margin-top: 20px; }
  .card.metric > span, .metric-top > span:first-child { font-size: 13px; }
  .metric > strong { font-size: 28px; }
  .metric > strong small { font-size: 15px; }
  .metric > p, .card-footnote { font-size: 13.5px; }
  .big { font-size: 32px; }
  .account-total { font-size: 32px; }
  .account-kicker { font-size: 12px; }
  .account-split span { font-size: 13px; }
  .hero-value { font-size: clamp(40px, 3.2vw, 50px); }
  .label { font-size: 13px; }
  .table-explanation, .help-copy, .analytic-card > p, .coverage span, .mini-comparison, .account-context, .muted { font-size: 13.5px; }
  .analytic-card h3 { font-size: 14px; }
  .analytic-value { font-size: 30px; }
  .analytic-value small { font-size: 14px; }
  table { font-size: 13.5px; }
  th { font-size: 11.5px; }
  td { padding: 13px 12px; }
  td strong { font-size: 14px; }
  td span { font-size: 12px; }
  .soft-badge, .count-badge { font-size: 12px; }
  input, select, button { font-size: 13.5px; }
  .text-link, .metric-link { font-size: 13px; }
  .details-block summary, .analytic-card details summary, .help-details > summary { font-size: 13px; }
  .details-block > p, .details-block details p, .analytic-card details p { font-size: 13px; }
  .legend .row, .legend span, .legend b { font-size: 13px; }
  .legend small { font-size: 12px; }
  .chart-total span, .chart-baseline, .bar-cell > span, .chart-side > p, .average-note, .principal-return p { font-size: 12px; }
  .principal-return strong { font-size: 13px; }
  .fixture-note { font-size: 12px; }
  .footer { font-size: 12px; }
}

.chart-tooltip { max-width: min(300px, calc(100% - 16px)); white-space: normal; font-size: 13px; line-height: 1.5; }
@media (min-width: 761px) {
  body { font-size: 16px; }
  .brand strong { font-size: 19px; }
  .brand small { font-size: 13px; }
  .nav-link { font-size: 15.5px; }
  .sidebar-bottom > p { font-size: 13px; }
  .discipline-note strong { font-size: 13px; }
  .discipline-note small { font-size: 12px; }
  .topbar h1 { font-size: 26px; }
  .eyebrow { font-size: 14px; }
  .topbar-actions .button, input, select, button { font-size: 14.5px; }
  .scale-control button, .scale-label { font-size: 13px; }
  .page-intro h2 { font-size: 30px; }
  .page-intro p { font-size: 15px; }
  .section-kicker { font-size: 12.5px; }
  .card h2, .card h3 { font-size: 17px; }
  .card.metric > span, .metric-top > span:first-child { font-size: 14px; }
  .metric > strong { font-size: 30px; }
  .metric > strong small { font-size: 16px; }
  .metric > p, .card-footnote { font-size: 14.5px; }
  .big, .account-total { font-size: 34px; }
  .account-kicker { font-size: 13px; }
  .account-split span { font-size: 14px; }
  .hero-value { font-size: clamp(44px, 3.2vw, 54px); }
  .label { font-size: 14px; }
  .table-explanation, .help-copy, .analytic-card > p, .coverage span, .mini-comparison, .account-context, .muted { font-size: 14.5px; }
  .analytic-card h3 { font-size: 15px; }
  .analytic-value small { font-size: 15px; }
  table { font-size: 14.5px; }
  th { font-size: 12.5px; }
  td strong { font-size: 15px; }
  td span { font-size: 13px; }
  .soft-badge, .count-badge { font-size: 13px; }
  .text-link, .metric-link { font-size: 14px; }
  .details-block summary, .analytic-card details summary, .help-details > summary { font-size: 14px; }
  .details-block > p, .details-block details p, .analytic-card details p { font-size: 14px; }
  .legend .row, .legend span, .legend b { font-size: 14px; }
  .legend small { font-size: 13px; }
  .chart-total span, .chart-baseline, .bar-cell > span, .chart-side > p, .average-note, .principal-return p { font-size: 13px; }
  .principal-return strong { font-size: 14px; }
  .fixture-note, .footer { font-size: 13px; }
  .chart-summary { font-size: 14px; }
  .chart-hint { font-size: 13px; }
  .chart-wrap svg text, .hero-chart svg text { font-size: 13px !important; }
  .goal-dates span, .goal-dates small, .goal-insight, .model-note p, .goal-actions button { font-size: 13px; }
  .goal-dates strong { font-size: 14px; }
}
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
    return (f'<svg class="donut-svg" viewBox="0 0 120 120" width="{size}" height="{size}">'
            f'<circle r="45" cx="60" cy="60" fill="none" stroke="#21262d" '
            f'stroke-width="16"/>{"".join(parts)}</svg>')


def nice_grid_values(lo, hi):
    import math
    if hi <= lo:
        return [lo]
    raw = (hi - lo) / 3
    magnitude = 10 ** math.floor(math.log10(raw))
    step = 10 * magnitude
    for multiplier in (1, 2, 2.5, 5, 10):
        candidate = multiplier * magnitude
        if candidate >= raw:
            step = candidate
            break
    first = math.ceil(lo / step) * step
    last = math.floor(hi / step) * step
    values = []
    value = first
    while value <= last + step * 0.001 and len(values) < 4:
        values.append(value)
        value += step
    return values or [lo, hi]


def line_svg(points, width=1200, height=260):
    if len(points) < 2:
        return ('<p class="muted">График истории появится после второго '
                'снимка в базе.</p>')
    vals = [float(v) for _, v in points]
    lo, hi = min(vals), max(vals)
    span = (hi - lo) or 1
    left, right, top, bottom = 76, 18, 18, 42
    plot_right = width - right
    plot_bottom = height - bottom
    n = len(points)

    def xy(i, v):
        x = left + i * (plot_right - left) / max(n - 1, 1)
        y = top + (hi - v) / span * (plot_bottom - top)
        return x, y

    grid = []
    for value in nice_grid_values(lo, hi):
        _, y = xy(0, value)
        grid.append(
            f'<line x1="{left}" x2="{plot_right}" y1="{y:.1f}" y2="{y:.1f}" '
            'stroke="#30363d" stroke-dasharray="3 5"/>'
            f'<text x="4" y="{y + 4:.1f}" fill="#8b98a8" font-size="12" text-anchor="start">'
            f'{fmt(value)} ₽</text>')

    data = []
    for i, (label, v) in enumerate(points):
        x, y = xy(i, v)
        delta = v - vals[i - 1] if i else 0.0
        delta_pct = delta / vals[i - 1] * 100 if i and vals[i - 1] else None
        data.append({"x": round(x, 2), "y": round(y, 2), "label": label,
                     "value": round(v, 2), "delta": round(delta, 2),
                     "deltaPct": delta_pct})
    pts = " ".join(f"{p['x']:.1f},{p['y']:.1f}" for p in data)
    total_delta = vals[-1] - vals[0]
    total_pct = total_delta / vals[0] * 100 if vals[0] else 0.0
    delta_cls = "up" if total_delta >= 0 else "down"
    first_label = str(points[0][0])[8:10] + "." + str(points[0][0])[5:7] \
        if len(str(points[0][0])) >= 10 else str(points[0][0])
    last_label = str(points[-1][0])[8:10] + "." + str(points[-1][0])[5:7] \
        if len(str(points[-1][0])) >= 10 else str(points[-1][0])
    chart_json = html_mod.escape(json.dumps(data, ensure_ascii=False), quote=True)
    return (
        f'<div class="chart-wrap interactive-chart" data-kind="history" '
        f'data-chart="{chart_json}" data-width="{width}" data-height="{height}">'
        f'<div class="chart-summary"><span>За период: <b class="{delta_cls}">'
        f'{signed_ru(total_delta)} ₽ ({signed_ru(total_pct, 1)}%)</b></span>'
        f'<span>Мин: {fmt(lo)} ₽</span><span>Макс: {fmt(hi)} ₽</span>'
        '<span class="chart-hint">Наведите курсор на график</span></div>'
        f'<svg class="history-chart" viewBox="0 0 {width} {height}" width="100%">'
        f'{"".join(grid)}<polyline points="{pts}" fill="none" stroke="#6b97f0" '
        'stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/>'
        f'<line class="chart-hover-line" x1="0" x2="0" y1="8" y2="{plot_bottom}" '
        'stroke="#8b949e" stroke-dasharray="3 3" style="display:none"/>'
        '<circle class="chart-hover-dot" cx="0" cy="0" r="5" fill="#161b22" '
        'stroke="#e6edf3" stroke-width="2" style="display:none"/>'
        f'<text x="{left}" y="{height - 7}" fill="#8b98a8" font-size="12" text-anchor="start">'
        f'{html_mod.escape(first_label)}</text>'
        f'<text x="{plot_right}" y="{height - 7}" fill="#8b98a8" font-size="12" '
        f'text-anchor="end">{html_mod.escape(last_label)}</text></svg>'
        '<div class="chart-tooltip"></div></div>')


def hero_sparkline_svg(points, width=900, height=240):
    if len(points) < 2:
        return '<div class="hero-placeholder">График появится после двух снимков в разные дни.</div>'
    values = [float(value) for _, value in points]
    lo, hi = min(values), max(values)
    span = (hi - lo) or 1.0
    left, right, top, bottom = 76, 14, 18, 42
    plot_right, plot_bottom = width - right, height - bottom

    def xy(idx, value):
        x = left + idx * (plot_right - left) / (len(values) - 1)
        y = top + (hi - value) / span * (plot_bottom - top)
        return x, y

    def short_money(value):
        if abs(value) >= 1000:
            return f"{value / 1000:.1f} тыс. ₽".replace(".", ",")
        return f"{fmt(value)} ₽"

    grid = []
    for value, label in ((hi, "Макс"), (lo, "Мин")):
        _, y = xy(0, value)
        label_y = y - 7 if value == hi else y + 15
        grid.append(
            f'<line x1="{left}" x2="{plot_right}" y1="{y:.1f}" y2="{y:.1f}" '
            'stroke="#3a4654" stroke-dasharray="3 5"/>'
            f'<text x="4" y="{label_y:.1f}" fill="#8b98a8" font-size="12" text-anchor="start">'
            f'{label}: {html_mod.escape(short_money(value))}</text>')

    coords = [xy(idx, value) for idx, value in enumerate(values)]
    path = " ".join(f"{'M' if idx == 0 else 'L'}{x:.1f},{y:.1f}"
                    for idx, (x, y) in enumerate(coords))
    area = f"{path} L{plot_right:.1f},{plot_bottom:.1f} L{left:.1f},{plot_bottom:.1f} Z"
    last_x, last_y = coords[-1]

    def full_date(value):
        text = str(value)
        return f"{text[8:10]}.{text[5:7]}.{text[:4]}" if len(text) >= 10 else text

    data = []
    for idx, ((label, value), (x, y)) in enumerate(zip(points, coords)):
        previous = values[idx - 1] if idx else 0.0
        delta = value - previous if idx else 0.0
        data.append({"x": round(x, 2), "y": round(y, 2), "label": label,
                     "value": round(value, 2), "delta": round(delta, 2),
                     "deltaPct": delta / previous * 100 if previous else None})
    chart_json = html_mod.escape(json.dumps(data, ensure_ascii=False), quote=True)
    return (
        f'<div class="chart-wrap interactive-chart hero-interactive" data-kind="history" '
        f'data-chart="{chart_json}" data-width="{width}" data-height="{height}">'
        f'<svg class="hero-sparkline" viewBox="0 0 {width} {height}" role="img" '
        'aria-label="История стоимости всех счетов"><defs>'
        '<linearGradient id="hero-sparkline-fill" x1="0" y1="0" x2="0" y2="1">'
        '<stop offset="0" stop-color="#6b97f0" stop-opacity=".28"/>'
        '<stop offset="1" stop-color="#6b97f0" stop-opacity=".02"/>'
        '</linearGradient></defs>'
        f'{"".join(grid)}<path d="{area}" fill="url(#hero-sparkline-fill)" stroke="none"/>'
        f'<path d="{path}" fill="none" stroke="#6b97f0" stroke-width="2.5" '
        'stroke-linecap="round" stroke-linejoin="round"/>'
        f'<circle cx="{last_x:.1f}" cy="{last_y:.1f}" r="5" fill="#161b22" '
        'stroke="#6b97f0" stroke-width="2.5"/>'
        f'<line class="chart-hover-line" x1="0" x2="0" y1="8" y2="{plot_bottom}" '
        'stroke="#8b949e" stroke-dasharray="3 3" style="display:none"/>'
        '<circle class="chart-hover-dot" cx="0" cy="0" r="5" fill="#161b22" '
        'stroke="#e6edf3" stroke-width="2" style="display:none"/>'
        f'<text x="{left}" y="{height - 7}" fill="#8b98a8" font-size="12" text-anchor="start">'
        f'{html_mod.escape(full_date(points[0][0]))}</text>'
        f'<text x="{plot_right}" y="{height - 7}" fill="#8b98a8" font-size="12" '
        f'text-anchor="end">{html_mod.escape(full_date(points[-1][0]))}</text></svg>'
        '<div class="chart-tooltip"></div></div>')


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
        f'<svg class="benchmark-chart" viewBox="0 0 {width} {height}" width="100%">'
        f'{"".join(grid)}{line(p_vals, "#5b8def")}{line(b_vals, "#fbbf24")}'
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
        flows_table = ('<div class="table-scroll"><table><tr><th>Дата</th><th class="num">Сумма</th><th>Комментарий</th>'
                       '<th class="server-only"></th></tr>' + "".join(flow_rows) + '</table></div>')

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
const sectionEyebrows = {
  overview: 'Мои финансы', portfolio: 'Счета и активы', iis: 'Отдельный счёт',
  goals: 'Стратегия', payments: 'Денежный поток', history: 'Учёт и данные'
};

function showSection(id, updateHash=true, scroll=true) {
  const sectionId = sectionTitles[id] ? id : 'overview';
  activeSection = sectionId;
  document.querySelectorAll('.page').forEach(page => { page.hidden = page.id !== `page-${sectionId}`; });
  document.querySelectorAll('.nav-link').forEach(link => {
    const active = link.dataset.section === sectionId;
    link.classList.toggle('active', active);
    if (active) link.setAttribute('aria-current', 'page');
    else link.removeAttribute('aria-current');
  });
  const title = document.getElementById('section-title');
  const eyebrow = document.getElementById('section-eyebrow');
  if (title) title.textContent = sectionTitles[sectionId];
  if (eyebrow) eyebrow.textContent = sectionEyebrows[sectionId];
  document.title = `${sectionTitles[sectionId]} — Инвест-дашборд`;
  localStorage.setItem('invest_section', sectionId);
  if (updateHash && location.hash !== `#${sectionId}`) history.replaceState(null, '', `#${sectionId}`);
  closeMenu();
  if (scroll) window.scrollTo(0, 0);
}

function openMenu() {
  const sidebar = document.getElementById('sidebar');
  const overlay = document.getElementById('overlay');
  const menuButton = document.getElementById('open-menu');
  if (!sidebar || !overlay || !menuButton) return;
  sidebar.classList.add('open');
  overlay.hidden = false;
  document.body.classList.add('menu-open');
  menuButton.setAttribute('aria-expanded', 'true');
  const closeButton = document.getElementById('close-menu');
  if (closeButton) closeButton.focus();
}

function closeMenu(returnFocus = false) {
  const sidebar = document.getElementById('sidebar');
  const overlay = document.getElementById('overlay');
  const menuButton = document.getElementById('open-menu');
  if (sidebar) sidebar.classList.remove('open');
  if (overlay) overlay.hidden = true;
  document.body.classList.remove('menu-open');
  if (menuButton) menuButton.setAttribute('aria-expanded', 'false');
  if (returnFocus && window.matchMedia('(max-width: 760px)').matches && menuButton) menuButton.focus();
}

function bindMenu() {
  const menuButton = document.getElementById('open-menu');
  const closeButton = document.getElementById('close-menu');
  if (menuButton) menuButton.onclick = openMenu;
  if (closeButton) closeButton.onclick = () => closeMenu(true);
}

function applyUiScale(value, store=true) {
  const allowed = ['1', '1.15', '1.25'];
  const scale = allowed.includes(String(value)) ? String(value) : '1';
  document.documentElement.style.setProperty('--ui-scale', scale);
  document.querySelectorAll('[data-ui-scale]').forEach(button => {
    const active = button.dataset.uiScale === scale;
    button.classList.toggle('active', active);
    button.setAttribute('aria-pressed', String(active));
  });
  if (store) localStorage.setItem('invest_ui_scale', scale);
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

function applyXirrCard(card, period, includePayouts) {
  const variant = includePayouts ? 'with' : 'without';
  let keepDetailsOpen = false;
  const current = card.querySelector('[data-xirr-panel]:not([hidden])');
  if (current) {
    const details = current.querySelector('[data-xirr-details]');
    keepDetailsOpen = Boolean(details && details.open);
  }
  card.querySelectorAll('[data-xirr-panel]').forEach(panel => {
    const selected = panel.dataset.period === period && panel.dataset.payouts === variant;
    panel.hidden = !selected;
    if (selected && keepDetailsOpen) {
      const details = panel.querySelector('[data-xirr-details]');
      if (details) details.open = true;
    }
  });
  card.querySelectorAll('[data-xirr-period]').forEach(button => {
    const active = button.dataset.xirrPeriod === period;
    button.classList.toggle('active', active);
    button.setAttribute('aria-pressed', String(active));
  });
  card.querySelectorAll('[data-xirr-payout-toggle]').forEach(input => { input.checked = includePayouts; });
}

function setXirrPeriod(period) {
  const valid = ['12m', 'ytd', 'all'].includes(period) ? period : '12m';
  localStorage.setItem('invest_xirr_period', valid);
  const includePayouts = localStorage.getItem('invest_xirr_include_payouts') === '1';
  document.querySelectorAll('[data-xirr-card]').forEach(card => applyXirrCard(card, valid, includePayouts));
}

function setXirrPayouts(checked) {
  const includePayouts = Boolean(checked);
  localStorage.setItem('invest_xirr_include_payouts', includePayouts ? '1' : '0');
  const period = localStorage.getItem('invest_xirr_period') || '12m';
  document.querySelectorAll('[data-xirr-card]').forEach(card => applyXirrCard(card, period, includePayouts));
}

function initXirrCards() {
  const period = localStorage.getItem('invest_xirr_period') || '12m';
  const includePayouts = localStorage.getItem('invest_xirr_include_payouts') === '1';
  document.querySelectorAll('[data-xirr-card]').forEach(card => applyXirrCard(card, period, includePayouts));
}

function selectPlanMode(mode, store=true) {
  const valid = mode === 'rebalance' ? 'rebalance' : 'classic';
  document.querySelectorAll('[data-plan-panel]').forEach(panel => {
    panel.hidden = panel.dataset.planPanel !== valid;
  });
  document.querySelectorAll('[data-plan-mode]').forEach(button => {
    const active = button.dataset.planMode === valid;
    button.classList.toggle('active', active);
    button.setAttribute('aria-selected', String(active));
    button.tabIndex = active ? 0 : -1;
  });
  if (store) localStorage.setItem('invest_plan_mode', valid);
  if (valid === 'rebalance') updateRebalanceAvailable();
}

function rebalanceNumber(id) {
  const el = document.getElementById(id);
  const value = el ? Number.parseFloat(el.value) : NaN;
  return Number.isFinite(value) ? value : NaN;
}

function formatRebalanceRub(value) {
  return `${Math.round(value).toLocaleString('ru-RU')} ₽`;
}

function rebalanceData() {
  const el = document.getElementById('rebalanceData');
  if (!el) return {cash: 0, current: null};
  try { return JSON.parse(el.textContent); }
  catch (e) { return {cash: 0, current: null}; }
}

function updateRebalanceAvailable() {
  const el = document.getElementById('rebalanceAvailable');
  if (!el) return;
  const rawAmount = rebalanceNumber('rebalanceAmount');
  const amount = Number.isFinite(rawAmount) && rawAmount >= 0 ? rawAmount : 0;
  const includeCash = document.getElementById('rebalanceIncludeCash').checked;
  const cash = Number(rebalanceData().cash) || 0;
  const available = amount + (includeCash ? cash : 0);
  el.textContent = includeCash
    ? `Доступно: ${formatRebalanceRub(amount)} + ${formatRebalanceRub(cash)} кэш = ${formatRebalanceRub(available)}`
    : `Доступно: ${formatRebalanceRub(amount)} (кэш не включён)`;
}

function fillRebalanceCurrent() {
  const current = rebalanceData().current;
  if (!current) return toast('В основном портфеле пока нет стоимости для расчёта текущих долей', true);
  document.getElementById('rebalanceStock').value = Number(current.stock).toFixed(2);
  document.getElementById('rebalanceBond').value = Number(current.bond).toFixed(2);
  document.getElementById('rebalanceCash').value = Number(current.cash).toFixed(2);
  document.getElementById('rebalanceValidation').hidden = true;
}

function showRebalanceValidation(message) {
  document.getElementById('rebalanceValidationText').textContent = message;
  document.getElementById('rebalanceValidation').hidden = false;
}

function normalizeRebalanceTargets() {
  const values = ['rebalanceStock', 'rebalanceBond', 'rebalanceCash'].map(rebalanceNumber);
  if (values.some(value => !Number.isFinite(value) || value < 0)) {
    return showRebalanceValidation('Введите три неотрицательные доли, затем повторите нормирование.');
  }
  const sum = values.reduce((total, value) => total + value, 0);
  if (sum <= 0) return showRebalanceValidation('Сумма долей равна нулю. Укажите хотя бы одну долю выше нуля.');
  ['rebalanceStock', 'rebalanceBond', 'rebalanceCash'].forEach((id, index) => {
    document.getElementById(id).value = (values[index] / sum * 100).toFixed(2);
  });
  document.getElementById('rebalanceValidation').hidden = true;
}

async function calculateRebalance() {
  if (!isServer) return toast('Запустите скрипт без --no-server для расчёта', true);
  const amount = rebalanceNumber('rebalanceAmount');
  if (!Number.isFinite(amount) || amount < 0) {
    return showRebalanceValidation('Сумма новых денег должна быть числом не ниже нуля.');
  }
  const values = ['rebalanceStock', 'rebalanceBond', 'rebalanceCash'].map(rebalanceNumber);
  if (values.some(value => !Number.isFinite(value) || value < 0 || value > 100)) {
    return showRebalanceValidation('Каждая целевая доля должна быть от 0 до 100%.');
  }
  const sum = values.reduce((total, value) => total + value, 0);
  if (Math.abs(sum - 100) > 0.1) {
    return showRebalanceValidation(`Сумма долей — ${sum.toFixed(2)}%. Нажмите «Нормировать до 100%» или измените значения.`);
  }
  document.getElementById('rebalanceValidation').hidden = true;
  if (busy) return;
  busy = true;
  const button = document.getElementById('rebalanceCalculate');
  button.disabled = true;
  button.textContent = 'Расчёт...';
  try {
    const res = await fetch('/api/rebalance', {
      method: 'POST', headers: {'Content-Type': 'application/json'},
      body: JSON.stringify({
        amount, targets: {stock: values[0], bond: values[1], cash: values[2]},
        include_cash: document.getElementById('rebalanceIncludeCash').checked,
        cushion_first: document.getElementById('rebalanceCushion').checked
      })
    });
    const data = await res.json();
    if (!res.ok) throw new Error(data.error || 'Ошибка сервера');
    document.getElementById('rebalanceResult').innerHTML = data.html;
  } catch (e) {
    toast(e.message, true);
  } finally {
    busy = false;
    button.disabled = false;
    button.textContent = 'Рассчитать распределение';
  }
}

function saveIISPeriod(value) {
  apiCall('/api/portfolio', {action: 'iis_period', days: parseInt(value, 10)});
}

let toastTimer;
function toast(msg, isErr=false) {
  const el = document.getElementById('toast');
  window.clearTimeout(toastTimer);
  el.textContent = msg;
  el.style.background = isErr ? '#da3633' : '#1c304a';
  el.classList.add('visible');
  toastTimer = setTimeout(() => el.classList.remove('visible'), 3000);
}

async function syncDom() {
  const res = await fetch('/?_=' + Date.now());
  const text = await res.text();
  const doc = new DOMParser().parseFromString(text, 'text/html');
  const nextApp = doc.getElementById('app');
  const nextSidebar = doc.getElementById('sidebar');
  if (nextApp) {
    document.getElementById('app').innerHTML = nextApp.innerHTML;
    if (nextSidebar) document.getElementById('sidebar').innerHTML = nextSidebar.innerHTML;
    bindMenu();
    applyUiScale(localStorage.getItem('invest_ui_scale') || '1', false);
    initInteractiveCharts();
    showSection(activeSection, false, false);
    selectPlanMode(localStorage.getItem('invest_plan_mode') || 'classic', false);
    selectIISGroup(localStorage.getItem('invest_iis_group') || 'all', false);
    initXirrCards();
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

function syncIISAccounts(btn) {
  const accountIds = Array.from(document.querySelectorAll(
    'input[name="tinvestAccount"][data-is-iis="true"]:checked')).map(input => input.value);
  if (!accountIds.length) return toast('Сначала выберите ИИС в настройках синхронизации', true);
  if (btn) { btn.disabled = true; btn.textContent = 'Синхронизация...'; }
  const payments = document.getElementById('syncPayments');
  apiCall('/api/portfolio', {action: 'tinvest_sync', account_ids: accountIds,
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

function goalDataById(id) {
  const el = document.getElementById('goalData');
  if (!el) return [];
  try { return JSON.parse(el.textContent); } catch (e) { return []; }
}

function updateGoalType() {
  const type = document.getElementById('goal-type').value;
  const current = document.getElementById('goal-current');
  current.disabled = type !== 'accumulation';
  document.getElementById('goal-rate').disabled = type === 'cushion';
}

function openGoalForm(id) {
  if (!isServer) return toast('Запустите скрипт с сервером, чтобы сохранить цель', true);
  const goals = goalDataById();
  const goal = goals.find(item => item.id === id) || {
    id: '', name: '', type: 'accumulation', category: 'Личная цель',
    current: 0, target: 300000, monthly: 10000, rate: 10
  };
  document.getElementById('goal-id').value = goal.id;
  document.getElementById('goal-name').value = goal.name;
  document.getElementById('goal-type').value = goal.type;
  document.getElementById('goal-current').value = goal.current;
  document.getElementById('goal-target').value = goal.target;
  document.getElementById('goal-monthly').value = goal.monthly;
  document.getElementById('goal-rate').value = goal.rate;
  document.getElementById('goal-dialog-title').textContent = goal.id ? 'Изменить цель' : 'Новая цель';
  updateGoalType();
  document.getElementById('goal-dialog').showModal();
}

function closeGoalForm() {
  document.getElementById('goal-dialog').close();
}

function toggleGoalMenu(id) {
  const menu = document.getElementById(`goal-actions-${id}`);
  if (!menu) return;
  document.querySelectorAll('.goal-actions').forEach(item => {
    if (item !== menu) item.hidden = true;
  });
  menu.hidden = !menu.hidden;
}

function saveGoal(event) {
  event.preventDefault();
  const payload = {
    action: 'goal_save', id: document.getElementById('goal-id').value,
    name: document.getElementById('goal-name').value.trim(),
    type: document.getElementById('goal-type').value,
    current: parseFloat(document.getElementById('goal-current').value) || 0,
    target: parseFloat(document.getElementById('goal-target').value),
    monthly: parseFloat(document.getElementById('goal-monthly').value) || 0,
    rate: parseFloat(document.getElementById('goal-rate').value) || 0
  };
  if (!payload.name || !(payload.target > 0)) return toast('Укажите название и сумму цели', true);
  closeGoalForm();
  apiCall('/api/portfolio', payload);
}

function deleteGoal(id) {
  if (!confirm('Удалить эту цель? История портфеля и снимки не изменятся.')) return;
  apiCall('/api/portfolio', {action: 'goal_delete', id});
}

document.addEventListener('click', event => {
  if (!event.target.closest('.goal-menu')) {
    document.querySelectorAll('.goal-actions').forEach(menu => { menu.hidden = true; });
  }
});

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
      const uiScale = parseFloat(getComputedStyle(document.documentElement).getPropertyValue('--ui-scale')) || 1;
      const tooltipRect = tooltip.getBoundingClientRect();
      const tw = tooltipRect.width / uiScale, th = tooltipRect.height / uiScale;
      const gap = 12;
      const pointX = px / uiScale, pointY = py / uiScale;
      const chartWidth = rect.width / uiScale, chartHeight = rect.height / uiScale;
      const onLeft = px > rect.width * 0.65;
      let tooltipLeft = onLeft ? pointX - tw - gap : pointX + gap;
      tooltipLeft = Math.max(gap, Math.min(tooltipLeft, chartWidth - tw - gap));
      tooltip.style.left = tooltipLeft + 'px';
      tooltip.style.top = Math.max(4, Math.min(pointY - th - 10, chartHeight - th - 4)) + 'px';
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
  bindMenu();
  const overlay = document.getElementById('overlay');
  if (overlay) overlay.onclick = () => closeMenu(true);
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && document.getElementById('sidebar').classList.contains('open')) {
      closeMenu(true);
    }
  });
  document.addEventListener('click', event => {
    if (event.target.closest('.nav-link, .sidebar-bottom a')) closeMenu();
  });
  window.addEventListener('resize', () => {
    if (!window.matchMedia('(max-width: 760px)').matches) closeMenu();
  });
  applyUiScale(localStorage.getItem('invest_ui_scale') || '1', false);
  initInteractiveCharts();
  const hashSection = location.hash.slice(1);
  const initialSection = sectionTitles[hashSection] ? hashSection :
    (localStorage.getItem('invest_section') || 'overview');
  showSection(initialSection, true, false);
  selectPlanMode(localStorage.getItem('invest_plan_mode') || 'classic', false);
  selectIISGroup(localStorage.getItem('invest_iis_group') || 'all', false);
  initXirrCards();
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
        '<div class="table-scroll"><table><tr><th>Дата</th><th>Облигация</th><th class="num">Кол-во</th>'
        '<th class="num">Выплата (к зачисл. / грязн.)</th><th class="num">Налог</th></tr>'
        f'{rows_html}</table></div>'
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
        table = ('<div class="table-scroll"><table><tr><th>Купить не позднее</th><th>Реестр / выплата</th>'
                 '<th>Акция</th><th class="num">У вас</th>'
                 '<th class="num">На акцию, до НДФЛ</th><th class="num">Доходность к цене</th>'
                 '<th class="num">Вам, до НДФЛ</th></tr>' + body + '</table></div>')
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


def _analysis_metric(label, value, note="", value_class=""):
    return (f'<div class="analysis-metric"><div class="muted">{label}</div>'
            f'<div class="analysis-value {value_class}">{value}</div>'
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
                   '<div class="table-scroll"><table><tr><th>Облигация</th><th>Финальная дата</th>'
                   '<th class="num">Лет</th><th class="num">Номинал</th></tr>'
                   f'{detail_rows}</table></div></details>')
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
    plus_cls = "up" if plus_one is not None and plus_one >= 0 else "down"
    metrics += _analysis_metric(
        "Сценарий: доходности +1 п.п.",
        signed_money(plus_one) if plus_one is not None and items else "—",
        "изменение цены только рассчитанных облигаций",
        plus_cls if plus_one is not None and items else "")
    impact = plus_one / total_portfolio * 100 if plus_one is not None and total_portfolio > 0 else None
    impact_cls = "up" if impact is not None and impact >= 0 else "down"
    metrics += _analysis_metric(
        "Влияние на весь портфель",
        f"{impact:+.2f}%".replace('-', '−') if impact is not None and items else "—",
        "акции, фонды и кэш в сценарии не меняются",
        impact_cls if impact is not None and items else "")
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
                f'<td class="num {cls}">{bond_pct:+.2f}%</td>'
                f'<td class="num {cls}">{portfolio_pct:+.2f}%</td></tr>')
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


def signed_ru(value, digits=0):
    value = float(value)
    sign = "+" if value >= 0 else "−"
    number = f"{abs(value):,.{digits}f}".replace(",", " ").replace(".", ",")
    return f"{sign}{number}"


def xirr_date_ru(value):
    try:
        return _xirr_date(value).strftime("%d.%m.%Y")
    except (TypeError, ValueError, AttributeError):
        return "—"


def _xirr_dietz_details(dietz):
    if not dietz:
        return ""
    if dietz.get("ok"):
        value = f'{signed_ru(dietz["portfolio_total"], 2)}%'
        period = dietz.get("period_days", dietz.get("days", 0))
        note = f"Доходность за доступный период: {period} дн."
    else:
        value = "—"
        note = dietz.get("reason", "Недостаточно снимков")
    return (
        '<details class="details-block xirr-dietz"><summary>Расчёт методом Modified Dietz</summary>'
        f'<div class="xirr-dietz-value">{html_mod.escape(value)}</div>'
        f'<p>{html_mod.escape(str(note))} Modified Dietz сравнивает снимки и взвешивает потоки '
        'по времени; XIRR подбирает одну годовую ставку, которая обнуляет NPV всех потоков. '
        'Это разные методы, поэтому их значения могут отличаться.</p></details>')


def _xirr_flow_details(period):
    rows = []
    for flow in period.get("table_flows") or []:
        included = bool(flow.get("included"))
        cf = float(flow.get("cf") or 0)
        attrs = ""
        if included:
            attrs = (f' data-xirr-flow="included" data-date="{flow["date"]}" '
                     f'data-cf="{cf:.17g}"')
        else:
            attrs = ' data-xirr-excluded="true"'
        explanation = " · ".join(str(part) for part in (
            flow.get("kind"), flow.get("source"), flow.get("status_label")) if part)
        cls = "positive" if cf >= 0 else "negative"
        rows.append(
            f'<tr class="{"xirr-flow-included" if included else "xirr-flow-excluded"}"{attrs}>'
            f'<td>{xirr_date_ru(flow["date"])}</td>'
            f'<td class="num {cls}">{signed_ru(cf, 2)} ₽</td>'
            f'<td>{html_mod.escape(explanation)}</td></tr>')
    table = (
        '<p>Суммы даны со знаком для денег из вашего кармана: пополнение = минус, вывод = плюс. '
        'Именно эти числа подставляются в формулу.</p>'
        f'<p>В расчёт включены потоки строго после {xirr_date_ru(period["start_date"])} и не позднее '
        f'{xirr_date_ru(period["end_date"])}. Поток в день стартового снимка не добавляется повторно.</p>'
        '<div class="table-scroll"><table class="xirr-flow-table"><thead><tr><th>Дата</th>'
        '<th class="num">Поток в Excel</th><th>Пояснение</th></tr></thead><tbody>'
        + "".join(rows) + '</tbody></table></div>'
        f'<div class="xirr-anchor">Стартовая стоимость на {xirr_date_ru(period["start_date"])}: '
        f'{signed_ru(period["start_value"], 2)} ₽ (поток в начале: '
        f'{signed_ru(-period["start_value"], 2)} ₽)</div>'
        f'<div class="xirr-anchor">Итоговая стоимость на {xirr_date_ru(period["end_date"])}: '
        f'{signed_ru(period["end_value"], 2)} ₽ (последний поток: '
        f'{signed_ru(period["end_value"], 2)} ₽)</div>'
        '<p>Проверка в Excel: введите в столбец A эти суммы со знаками (начиная со стартовой '
        'и заканчивая итоговой), в столбец B — даты в формате даты Excel, и примените функцию '
        '<code>=ЧИСТВНДОХ(A:A;B:B)</code> — получите ту же ставку. Приглушённые строки со '
        'статусом «не учтено» в формулу не входят.</p>')
    payments = period.get("excluded_payments") or []
    if payments:
        payment_rows = "".join(
            f'<tr><td>{xirr_date_ru(item.get("date"))}</td>'
            f'<td>{html_mod.escape(str(item.get("note") or "Выплата эмитента"))}</td>'
            f'<td class="num">+{fmt(float(item.get("amount") or 0))} ₽</td></tr>'
            for item in payments)
        table += (
            '<details class="details-block"><summary>Операции выплат эмитента за период '
            '(в расчёт не включены)</summary><p>Обычные купоны и дивиденды не доказывают вывод '
            'на карту. Если они остались на счёте, добавлять их к потокам было бы двойным счётом.</p>'
            '<div class="table-scroll"><table><thead><tr><th>Дата</th><th>Операция</th>'
            f'<th class="num">Сумма</th></tr></thead><tbody>{payment_rows}</tbody></table></div></details>')
    return ('<details class="details-block" data-xirr-details><summary>Из чего посчитана доходность '
            f'(потоки для проверки)</summary>{table}</details>')


def build_xirr_card(card_id, data, dietz=None, contour="broker"):
    """Карточка с готовым HTML всех режимов: переключатели не вызывают fetch."""
    safe_id = re.sub(r"[^a-zA-Z0-9_-]+", "-", card_id)
    labels = {"12m": "За 12 мес", "ytd": "С начала года", "all": "За всё время"}
    buttons = "".join(
        f'<button type="button" data-xirr-period="{key}" aria-pressed="{str(key == "12m").lower()}" '
        f'class="{"active" if key == "12m" else ""}" onclick="setXirrPeriod(\'{key}\')">{label}</button>'
        for key, label in labels.items())
    panels = []
    for variant in ("without", "with"):
        for key in ("12m", "ytd", "all"):
            period = data["variants"][variant][key]
            selected = variant == "without" and key == "12m"
            content = []
            if period.get("ok"):
                rate = period["rate"] * 100
                cls = "positive" if rate >= 0 else "negative"
                all_time = ' · с первого сохранённого снимка' if period.get("all_time") else ""
                content.append(
                    f'<div class="xirr-rate {cls}" data-xirr-rate="{period["rate"]:.17g}">'
                    f'{signed_ru(rate, 1)}% <span>годовых (XIRR)</span></div>'
                    f'<div class="xirr-result">Результат за период: '
                    f'{signed_ru(period["profit_rub"])} ₽ (с учётом пополнений) · '
                    f'с {xirr_date_ru(period["start_date"])} по {xirr_date_ru(period["end_date"])} '
                    f'({period["days"]} дней){all_time}</div>')
                if period.get("approximate"):
                    content.append(f'<div class="xirr-snapshot-note">Стартовый снимок от '
                                   f'{xirr_date_ru(period["start_date"])}</div>')
                if period["days"] < 90:
                    content.append('<div class="warn">Период короче 3 месяцев: при пересчёте в годовой '
                                   'процент цифра сильно колеблется — ориентируйтесь в первую очередь '
                                   'на результат в рублях</div>')
                content.append(_xirr_flow_details(period))
            else:
                reason = str(period.get("reason") or "Недостаточно данных для расчёта")
                advice = "" if period.get("missing_history") else \
                    " Проверьте даты и суммы потоков, затем сохраните новый снимок."
                content.append(f'<div class="info-box xirr-unavailable">{html_mod.escape(reason + advice)}</div>')
            panels.append(
                f'<section class="xirr-period-content" data-xirr-panel data-period="{key}" '
                f'data-payouts="{variant}"{"" if selected else " hidden"}>{"".join(content)}</section>')
    warnings = "".join(f'<div class="warn">{html_mod.escape(text)}</div>' for text in data.get("warnings") or [])
    manual_note = (' Ручные потоки без указания счёта относятся к основному портфелю.'
                   if contour == "broker" else "")
    return (
        f'<article class="card xirr-card {"xirr-iis" if contour == "iis" else ""}" '
        f'id="{safe_id}" data-xirr-card>'
        '<div class="card-heading"><div><span class="section-kicker">Фактический результат</span>'
        '<h2>Доходность ваших денег (XIRR)</h2></div><span class="soft-badge">без роста от пополнений</span></div>'
        f'<div class="subtabs xirr-tabs" role="group" aria-label="Период XIRR">{buttons}</div>'
        '<label class="xirr-payout-option"><input type="checkbox" data-xirr-payout-toggle '
        'onchange="setXirrPayouts(this.checked)"> <span>Учитывать выведенные на карту купоны и '
        'дивиденды как вывод из портфеля</span></label>'
        f'{warnings}{"".join(panels)}'
        '<p class="xirr-help">Показывает годовую доходность именно ваших денег с учётом дат взносов: '
        'пополнения не раздувают процент. Купоны, дивиденды и рост цены уже сидят в итоговой стоимости '
        f'портфеля, поэтому не считаются пополнениями — иначе они посчитались бы дважды.{manual_note}</p>'
        f'{_xirr_dietz_details(dietz)}</article>')


def xirr_metric_html(data):
    period = data["variants"]["without"]["12m"]
    if not period.get("ok"):
        return "—"
    cls = "positive" if period["rate"] >= 0 else "negative"
    return f'<span class="{cls}">{signed_ru(period["rate"] * 100, 1)}%</span>'


def pnl_summary(rows):
    known = [r for r in rows if r.get("pnl_rub") is not None and r.get("cost_basis")]
    if not known:
        return None
    value = sum(float(r["pnl_rub"]) for r in known)
    basis = sum(float(r["cost_basis"]) for r in known)
    return value, (value / basis * 100 if basis else None)


def pnl_badge(summary, suffix=""):
    if not summary:
        return '<div class="muted-value small">—</div>'
    value, pct = summary
    cls = "positive" if value >= 0 else "negative"
    pct_text = f" · {signed_ru(pct, 1)}%" if pct is not None else ""
    return (f'<div class="{cls} small">{signed_ru(value)} ₽{html_mod.escape(pct_text)}'
            f'{html_mod.escape(suffix)}</div>')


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
        '<div class="metrics-grid three iis-summary">'
        '<article class="card metric"><div class="metric-top"><span>Бумаги на ИИС</span>'
        f'<span class="soft-badge">{len(rows)} позиций</span></div><strong>{fmt(paper_value)} ₽</strong>'
        '<p>Полная рыночная стоимость акций и облигаций с НКД.</p></article>'
        '<article class="card metric"><div class="metric-top"><span>Свободные деньги на ИИС</span>'
        f'<span class="money-dot"></span></div><strong>{fmt(group["cash"])} ₽</strong>'
        '<p>Только деньги этого счёта, без основного портфеля.</p></article>'
        '<article class="card metric total-metric"><div class="metric-top"><span>Итого по ИИС</span>'
        '<svg class="amber-icon"><use href="#i-iis"/></svg></div>'
        f'<strong>{fmt(total)} ₽</strong>{pnl_badge(pnl_summary(rows))}</article></div>')

    body = []
    clean_total = nkd_total = pnl_total = basis_total = 0.0
    for row in sorted(rows, key=lambda item: -item["value"]):
        pos, q = row["pos"], row.get("q")
        if not q:
            continue
        qty = float(pos.get("qty") or 0)
        nkd = float(q.get("nkd") or 0) * qty if q.get("kind") == "bond" else 0.0
        if q.get("kind") == "bond":
            clean_unit = q.get("price_rub")
            if clean_unit is None and q.get("full_price") is not None:
                clean_unit = float(q["full_price"]) - float(q.get("nkd") or 0)
            if clean_unit is None and q.get("price_pct") is not None and q.get("face") is not None:
                clean_unit = float(q["face"]) * float(q["price_pct"]) / 100
            clean = float(clean_unit) * qty if clean_unit is not None else float(row["value"]) - nkd
        else:
            clean = float(q.get("price") or 0) * qty
        payment = received.get(row["idx"], 0.0)
        pnl = row.get("pnl_rub")
        result = (pnl or 0.0) + payment if pnl is not None or payment else None
        pct = result / row["cost_basis"] * 100 if result is not None and row.get("cost_basis") else None
        clean_total += clean
        nkd_total += nkd
        if pnl is not None:
            pnl_total += pnl
            basis_total += float(row.get("cost_basis") or 0)
        name = html_mod.escape(str(q.get("name") or pos.get("note") or pos.get("query")))
        kind_label = "облигация" if q.get("kind") == "bond" else "акция / фонд"
        if pnl is None:
            pnl_html = '<span class="muted-value">—</span>'
            pnl_cls = ""
        else:
            pnl_html = (f'<strong>{signed_ru(pnl)} ₽</strong>'
                        f'<span>{signed_ru(row["pnl_pct"], 1)}%</span>')
            pnl_cls = "positive" if pnl >= 0 else "negative"
        if result is None:
            result_html = '<span class="muted-value">—</span>'
            result_cls = ""
        else:
            result_html = f'<strong>{signed_ru(result)} ₽</strong>'
            if pct is not None:
                result_html += f'<span>{signed_ru(pct, 1)}%</span>'
            result_cls = "positive" if result >= 0 else "negative"
        payment_html = (f'<strong>+{fmt(payment)} ₽</strong>' if payment
                        else '<span class="muted-value">—</span>')
        nkd_html = f'<span>НКД: {fmt(nkd)} ₽</span>' if nkd else ""
        body.append(
            f'<tr><td><strong>{name}</strong><span>{html_mod.escape(str(pos.get("query")))} · {kind_label}</span></td>'
            f'<td class="num">{qty:g} шт.</td>'
            f'<td class="num"><strong>{fmt(clean)} ₽</strong>{nkd_html}</td>'
            f'<td class="num {pnl_cls}">{pnl_html}</td>'
            f'<td class="num {"positive" if payment else ""}">{payment_html}</td>'
            f'<td class="num {result_cls}">{result_html}</td></tr>')
    if body:
        total_result = pnl_total + matched_payments
        total_pct = total_result / basis_total * 100 if basis_total else None
        total_cls = "positive" if total_result >= 0 else "negative"
        total_pct_html = f'<span>{signed_ru(total_pct, 1)}% · без свободных денег</span>' \
            if total_pct is not None else '<span>без свободных денег</span>'
        table = (
            '<article class="card table-card iis-positions"><div class="card-heading"><div>'
            '<span class="section-kicker">Состав счёта</span><h3>Позиции ИИС</h3></div>'
            '<span class="soft-badge">Выплаты учтены в результате</span></div>'
            '<p class="table-explanation">«Изменение цены» — только переоценка чистой рыночной '
            'стоимости. НКД указан под стоимостью. «Общий результат» добавляет полученные выплаты.</p>'
            '<p class="scroll-hint">Таблицу можно прокрутить по горизонтали →</p>'
            '<div class="table-scroll"><table class="positions-table iis-table"><thead><tr><th>Бумага</th>'
            '<th class="num">Количество</th><th class="num">Стоимость</th><th class="num">Изменение цены</th>'
            '<th class="num">Купоны / дивиденды</th><th class="num">Общий результат</th></tr></thead><tbody>'
            + "".join(body) + '</tbody><tfoot><tr><td colspan="2">Всего по бумагам</td>'
            f'<td class="num"><strong>{fmt(clean_total)} ₽</strong>'
            + (f'<span>НКД: {fmt(nkd_total)} ₽</span>' if nkd_total else "")
            + f'</td><td class="num"><strong>{signed_ru(pnl_total)} ₽</strong></td>'
            f'<td class="num positive"><strong>+{fmt(matched_payments)} ₽</strong></td>'
            f'<td class="num {total_cls}"><strong>{signed_ru(total_result)} ₽</strong>{total_pct_html}</td>'
            '</tr></tfoot></table></div>'
            '<details class="details-block"><summary>Как читать результат</summary><p>'
            'Результат относится к открытым позициям и полученным выплатам за выбранный период. '
            'Налог на ИИС рассчитывается брокером при закрытии счёта и зависит от выбранных '
            'налоговых льгот.</p></details></article>')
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
        '<article class="card analytic-card"><div class="analytic-icon blue-bg-soft"><svg><use href="#i-payments"/></svg></div>'
        '<span class="section-kicker">Облигации ИИС</span>'
        f'<div class="analytic-value">{ytm_value} <small>годовых</small></div><h3>Средневзвешенная YTM</h3>'
        f'<div class="coverage"><div class="progress"><i style="width:{ytm["coverage"] * 100:.0f}%"></i></div>'
        f'<span>Охват {ytm["coverage"]:.0%} стоимости облигаций</span></div>'
        f'<p>Акции, фонды и кэш: {other_share:.0%} счёта отдельно, в YTM они не входят.</p>'
        '<details><summary>Как пользоваться</summary><p>Модельный ориентир при удержании до '
        'погашения и выполнении выплат. Бумаги без известной YTM видны в охвате.</p></details></article>')

    history = load_contour_history("iis", pf, account_key=key)
    dietz = modified_dietz_for_history(history, flows, today=today)
    xirr_data = calculate_xirr_periods(pf, history, total, today, "iis", account_key=key)
    xirr_html = build_xirr_card(f'xirr-iis-{group["key"]}', xirr_data, dietz, contour="iis")

    account_dividends = [d for d in dividends or []
                         if position_is_iis({"account": d.get("account", "broker"),
                                             "is_iis": d.get("is_iis")}, pf)
                         and (not key or d.get("account", "broker") == key)]
    analysis = build_bond_analysis(rows, bond_schedules or {}, bond_schedule_errors or {},
                                   account_dividends, today)
    cashflow = iis_cashflow_metrics(analysis)
    max_coupon = max([m["coupon"] for m in cashflow["months"]] + [1.0])
    bars = "".join(
        f'<div class="bar-cell"><button type="button" class="chart-bar{" zero" if not m["coupon"] else ""}" '
        f'style="--height:{m["coupon"] / max_coupon * 100:.1f}%" '
        f'aria-label="{html_mod.escape(m["label"])}: {fmt(m["coupon"])} ₽"><i></i></button>'
        f'<span>{html_mod.escape(m["label"].split()[0][:3])}</span></div>'
        for m in cashflow["months"])
    cashflow_html = (
        '<article class="card analytic-card"><div class="analytic-icon amber-bg-soft"><svg><use href="#i-income"/></svg></div>'
        '<span class="section-kicker">Прогноз на 12 месяцев</span>'
        f'<div class="analytic-value">{fmt(cashflow["monthly_coupon"])} ₽ <small>/мес</small></div>'
        '<h3>Средний купонный поток</h3>'
        f'<div class="mini-comparison"><span>Купоны за год</span><b>{fmt(cashflow["coupon_total"])} ₽</b></div>'
        '<p>Без ежемесячного удержания 13%; налог при закрытии зависит от льгот.</p>'
        '<details><summary>Что входит</summary><p>Возврат номинала сюда не включён. '
        'Среднее не означает одинаковую выплату каждый месяц.</p></details></article>')
    contribution_html = (
        '<article class="card analytic-card"><div class="analytic-icon blue-bg-soft"><svg><use href="#i-goals"/></svg></div>'
        '<span class="section-kicker">Денежные потоки</span>'
        f'<div class="analytic-value">{fmt(contributed)} ₽</div><h3>Внесено за выбранный период</h3>'
        '<p>Пополнения минус выводы именно этого контура.</p><details><summary>Как пользоваться</summary>'
        '<p>Взносы показывают масштаб вложенных денег, но не считаются инвестиционной прибылью.</p></details></article>')
    principal_html = (
        '<article class="card coupon-chart-card"><div class="card-heading"><div>'
        '<span class="section-kicker">Ожидаемые поступления</span><h3>Купоны по месяцам</h3></div>'
        f'<div class="chart-total"><span>Среднее</span><strong>{fmt(cashflow["monthly_coupon"])} ₽/мес</strong></div></div>'
        f'<div class="coupon-layout"><div><div class="coupon-chart" aria-label="Ожидаемые купоны по месяцам">{bars}</div>'
        f'<div class="chart-baseline"><span>0 ₽</span><span>{fmt(max_coupon)} ₽ — максимум</span></div></div>'
        f'<aside class="chart-side"><span class="section-kicker">За 12 месяцев</span><strong>{fmt(cashflow["coupon_total"])} ₽</strong>'
        '<p>Суммы по текущему расписанию. Выплаты распределены неравномерно.</p>'
        f'<div class="average-note">Среднее {fmt(cashflow["monthly_coupon"])} ₽ не означает выплату каждый месяц.</div></aside></div>'
        '<div class="principal-return"><span class="principal-icon"><svg><use href="#i-refresh"/></svg></span>'
        f'<div><strong>Возврат номинала за 12 месяцев: {fmt(cashflow["principal_total"])} ₽</strong>'
        '<p>Погашения показаны отдельно и не входят в купонный доход или средний поток.</p></div>'
        '<span class="soft-badge">возврат тела</span></div></article>')

    return (
        f'<div class="iis-panel" data-iis-panel="{html_mod.escape(group["key"], quote=True)}"'
        + ('' if group["key"] == "all" else ' hidden') + '>'
        f'{summary}{xirr_html}{table}'
        f'<div class="metrics-grid auto-fit analytics-cards">{contribution_html}{ytm_html}{cashflow_html}</div>'
        f'{principal_html}</div>')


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
    info = iis_info((pf or {}).get("iis"), today)
    specific = groups[1:]
    opened_s = ""
    if specific and specific[0].get("meta", {}).get("openedDate"):
        opened_s = str(specific[0]["meta"]["openedDate"])
    elif info.get("opened_s"):
        opened_s = info["opened_s"]
    if len(specific) > 1:
        account_label = f"{len(specific)} счёта ИИС"
    elif info["type"]:
        account_label = info["name"]
    elif specific:
        account_label = specific[0]["label"]
    else:
        account_label = "ИИС"
    kicker = f"Отдельный счёт · {account_label}"
    if opened_s:
        try:
            kicker += f" · открыт в {parse_user_date(opened_s[:10]).year} году"
        except ValueError:
            pass
    if info["type"] and info.get("opened"):
        if info["days_left"] <= 0:
            term_note = f"Минимальный срок {info['term_years']} г. пройден"
        else:
            term_note = f"Минимальный срок до {date_ru(info['unlock'])}"
    else:
        term_note = "Срок и налоговые льготы проверьте в кабинете брокера"
    return (
        '<div class="page-intro"><div>'
        f'<span class="section-kicker amber-text">{html_mod.escape(kicker)}</span><h2 id="iis-title">Ваш ИИС</h2>'
        '<p>Здесь только бумаги, деньги и выплаты этого контура.</p></div>'
        '<button class="button secondary server-only" onclick="syncIISAccounts(this)"><svg><use href="#i-refresh"/></svg>Синхронизировать ИИС</button></div>'
        '<div class="account-context"><span class="status-dot amber-dot"></span>'
        f'<strong>{html_mod.escape(account_label)}</strong><span>Счёт выбран отдельно</span>'
        f'<span class="context-separator"></span><span>{html_mod.escape(term_note)}</span></div>'
        '<div class="iis-toolbar">'
        f'<div class="subtabs iis-tabs" role="group" aria-label="Счета ИИС">{tabs}</div>'
        f'<label class="muted">Период результата <select id="iisPeriod" onchange="saveIISPeriod(this.value)">{options}</select></label></div>'
        f'{panels}<details class="card details-block"><summary>Ручные параметры ИИС и налоговые правила</summary>'
        f'{legacy_iis_card}</details>')


MONTHS_RU = ["январь", "февраль", "март", "апрель", "май", "июнь",
             "июль", "август", "сентябрь", "октябрь", "ноябрь", "декабрь"]


def goal_settings(pf, liquid=0.0, passive_monthly=0.0, cushion_target=None):
    if cushion_target is None:
        cushion_target = profile_settings(pf).get("cushion_target", CUSHION_TARGET)
    defaults = [
        {"id": "machine", "name": "Машина", "type": "accumulation",
         "category": "Крупная покупка", "target": 700000.0, "current": 0.0,
         "monthly": 20000.0, "rate": 10.0},
        {"id": "cushion", "name": "Подушка", "type": "cushion",
         "category": "Финансовая безопасность", "target": float(cushion_target),
         "current": float(liquid), "monthly": 1500.0, "rate": 0.0},
        {"id": "income", "name": "Пассивный доход", "type": "income",
         "category": "Долгосрочная цель", "target": 25000.0,
         "current": float(passive_monthly), "monthly": 45000.0, "rate": 10.0},
    ]
    if "goals" not in (pf or {}):
        return defaults
    custom = []
    for raw in (pf or {}).get("goals") or []:
        if not isinstance(raw, dict):
            continue
        item = dict(raw)
        if item.get("type") == "cushion":
            item["current"] = float(liquid)
            item["target"] = float(cushion_target)
        elif item.get("type") == "income":
            item["current"] = float(passive_monthly)
        custom.append(item)
    return custom


def average_contour_flow(pf, contour, today):
    cutoff = (today - datetime.timedelta(days=92)).isoformat()
    flows = [f for f in flows_for_contour((pf or {}).get("flows") or [], contour, pf)
             if str(f.get("date", ""))[:10] >= cutoff]
    if not flows:
        return None
    average = sum(float(f.get("amount") or 0) for f in flows) / 3
    return average if average > 0 else None


def _month_after(today, months):
    year = today.year + (today.month - 1 + months) // 12
    month = (today.month - 1 + months) % 12 + 1
    return f"{MONTHS_RU[month - 1]} {year}"


def simulate_goal_date(goal, monthly, today):
    """Помесячная модель цели с ограничением 600 месяцев."""
    target = float(goal.get("target") or 0)
    current = float(goal.get("current") or 0)
    if target <= 0 or current >= target:
        return "Цель достигнута"
    if monthly <= 0:
        return "Задайте взнос"
    rate = float(goal.get("rate") or 0) / 100
    if goal.get("type") == "income":
        if rate <= 0:
            return "Ставка должна быть > 0"
        target_capital = target * 12 / rate
        capital = current * 12 / rate
    else:
        target_capital = target
        capital = current
    for month in range(1, 601):
        capital = capital * (1 + rate / 12) + monthly
        if capital >= target_capital:
            return _month_after(today, month)
    return "Более 50 лет"


def _goal_icon(goal):
    if goal.get("type") == "cushion":
        return "shield", "green-bg-soft"
    if goal.get("type") == "income":
        return "income", "amber-bg-soft"
    if goal.get("id") == "machine":
        return "car", "blue-bg-soft"
    return "goals", "blue-bg-soft"


def build_goal_card(goal, pace, today):
    target = float(goal.get("target") or 0)
    current = float(goal.get("current") or 0)
    monthly = float(goal.get("monthly") or 0)
    progress = min(100, current / target * 100) if target > 0 else 0
    remaining = max(0, target - current)
    achieved = target > 0 and current >= target
    icon, color = _goal_icon(goal)
    is_income = goal.get("type") == "income"
    suffix = "/мес" if is_income else ""
    progress_color = "var(--amber)" if is_income else (
        "var(--green)" if goal.get("type") == "cushion" else "var(--blue)")
    planned = simulate_goal_date(goal, monthly, today)
    paced = simulate_goal_date(goal, pace, today) if pace is not None else None
    percent_text = "Цель достигнута" if achieved else (
        f"не хватает {fmt(remaining)} ₽{suffix}" if is_income else f"осталось {fmt(remaining)} ₽")
    if pace is None:
        pace_html = '<strong>нет данных</strong><small>нет данных о потоках</small>'
    else:
        pace_html = f'<strong>{html_mod.escape(paced)}</strong><small>сейчас {fmt(pace)} ₽/мес</small>'
    if achieved:
        insight = "Цель достигнута — новые деньги можно направить на следующую цель."
    elif pace is None:
        insight = ("Добавьте пополнения контура в историю, чтобы сравнить плановый и фактический темп."
                   if is_income else "Пополняйте цель регулярно и проверяйте плановый взнос на месяц.")
    elif monthly > pace:
        insight = f"Добавьте {fmt(monthly - pace)} ₽ к ежемесячному взносу, чтобы выйти на плановый срок."
    else:
        insight = "Текущий темп не ниже планового. Проверяйте цель после следующего взноса."
    goal_id = html_mod.escape(str(goal.get("id")), quote=True)
    return f'''
<article class="card goal-card"><div class="goal-top"><span class="goal-icon {color}"><svg><use href="#i-{icon}"/></svg></span>
  <div class="goal-menu server-only"><button class="icon-button" type="button" aria-label="Действия с целью" onclick="toggleGoalMenu('{goal_id}')">•••</button>
    <div class="goal-actions" id="goal-actions-{goal_id}" hidden><button type="button" onclick="openGoalForm('{goal_id}')">Изменить цель</button><button type="button" class="danger" onclick="deleteGoal('{goal_id}')">Удалить цель</button></div></div></div>
  <span class="section-kicker">{html_mod.escape(str(goal.get("category") or "Личная цель"))}</span>
  <h3>{html_mod.escape(str(goal.get("name") or "Цель"))}</h3>
  <div class="goal-amount"><strong>{fmt(current)} ₽{suffix}</strong><span>{'цель' if is_income else 'из'} {fmt(target)} ₽{suffix}</span></div>
  <div class="progress goal-progress"><i style="width:{progress:.1f}%;background:{progress_color}"></i></div>
  <div class="goal-percent"><b>{progress:.0f}%</b><span class="{'positive' if achieved else ''}">{percent_text}</span></div>
  <div class="goal-dates"><div><span>По плану</span><strong>{html_mod.escape(planned)}</strong><small>взнос {fmt(monthly)} ₽/мес</small></div>
    <div><span>При текущем темпе взносов</span>{pace_html}</div></div>
  <div class="goal-insight{' green-insight' if goal.get('type') == 'cushion' else ''}">{html_mod.escape(insight)}</div></article>'''


def render_rebalance_result(result):
    if not result.get("ok"):
        return (f'<div class="warn" role="alert">{html_mod.escape(result.get("error", "Не удалось рассчитать распределение."))}</div>')

    def pct(value):
        return f"{value:.1f}%".replace(".", ",")

    labels = {"stock": "Акции", "bond": "Облигации", "cash": "Денежный фонд"}
    structure = []
    for cls in ("stock", "bond", "cash"):
        structure.append(
            f'<div><span>{labels[cls]}</span><strong>{pct(result["before_weights"][cls])} → '
            f'{pct(result["after_weights"][cls])}</strong><small>цель {pct(result["targets"][cls])}</small></div>')
    purchase_rows = []
    for item in result["purchases"]:
        qty = f'{item["qty"]} шт'
        if item["class_key"] == "stock" and item["lot"] > 1:
            qty += f' / {item["lots"]} лот.'
        purchase_rows.append(
            f'<tr><td><strong>{html_mod.escape(item["name"])}</strong><span>{html_mod.escape(item["secid"])}</span></td>'
            f'<td>{html_mod.escape(item["class"])}</td><td class="num">{qty}</td>'
            f'<td class="num"><strong>{fmt(item["cost"])} ₽</strong><span>с комиссией</span></td>'
            f'<td class="num">{pct(item["class_weight_after"])}</td>'
            f'<td>{html_mod.escape(item["reason"])}</td></tr>')
    purchases_html = (
        '<div class="muted scroll-hint">Таблицу можно прокрутить по горизонтали →</div>'
        '<div class="table-scroll"><table class="rebalance-table"><thead><tr><th>Бумага</th>'
        '<th>Класс</th><th class="num">Кол-во</th><th class="num">Сумма покупки</th>'
        '<th class="num">Доля класса после</th><th>Почему</th></tr></thead><tbody>'
        + "".join(purchase_rows) + '</tbody></table></div>' if purchase_rows else
        '<p class="muted">Подходящих покупок нет: посмотрите причины в блоке ниже.</p>')
    skipped_html = "".join(
        f'<li><div><strong>{html_mod.escape(item["name"])}</strong><span>{html_mod.escape(item["secid"])} · '
        f'{html_mod.escape(item["class"])}</span></div><p>{html_mod.escape(item["reason"])}</p></li>'
        for item in result["skipped"])
    if not skipped_html:
        skipped_html = '<li><p>Все кандидаты стратегии вошли в распределение.</p></li>'
    notes = "".join(f'<li>{html_mod.escape(note)}</li>' for note in result["notes"])
    deviation_word = "снизится" if result["deviation_after"] <= result["deviation_before"] else "изменится"
    return f'''
<div class="rebalance-summary"><span>Итог распределения</span><strong>Распределяем {fmt(result["available"])} ₽ → в покупки {fmt(result["purchase_total"])} ₽, остаток в денежный фонд {fmt(result["cash_fund_remainder"])} ₽</strong>
  <p>В покупки входят целевое распределение и подушка. Остаток по лотам направлен в LQDT или оставлен кэшем; все суммы покупок включают комиссию.</p></div>
<div class="rebalance-structure">{''.join(structure)}</div>
<p class="rebalance-deviation">Отклонение от цели {deviation_word} с <b>{pct(result["deviation_before"])} п.п.</b> до <b>{pct(result["deviation_after"])} п.п.</b> — сумма модулей отклонений по трём классам.</p>
{purchases_html}
<details class="details-block"><summary>Что было пропущено и почему</summary><ul class="rebalance-skipped">{skipped_html}</ul></details>
{f'<ul class="rebalance-notes">{notes}</ul>' if notes else ''}
<p class="card-footnote">Ребалансировка предлагает только покупки на новые деньги и не продаёт бумаги. Это помощь в дисциплине пополнений, а не индивидуальная инвестиционная рекомендация.</p>'''


def build_goals_section(pf, liquid, passive_monthly, amount, spent, fee_pct, plan_html,
                        rem_html, today, main_rows=None, cash=0.0):
    goals = goal_settings(pf, liquid, passive_monthly)
    cards = []
    for goal in goals:
        contour = "all" if goal.get("type") == "income" else "broker"
        cards.append(build_goal_card(goal, average_contour_flow(pf, contour, today), today))
    if not cards:
        cards.append('<p class="muted">Целей пока нет. Нажмите «Новая цель», чтобы добавить первую.</p>')
    goal_json = html_mod.escape(json.dumps(goals, ensure_ascii=False), quote=False)
    current_values, current_total, _, _ = allocation_snapshot(main_rows or [], cash)
    current_weights = ({cls: current_values[cls] / current_total * 100
                        for cls in ("stock", "bond", "cash")}
                       if current_total > 0 else None)
    default_targets = {cls: profile_settings(pf)["targets"][cls] * 100
                       for cls in ("stock", "bond", "cash")}
    rebalance_json = html_mod.escape(json.dumps({
        "cash": float(cash), "current": current_weights,
    }, ensure_ascii=False), quote=False)
    return f'''
<div class="page-intro"><div><span class="section-kicker">Цель → регулярный взнос → понятный срок</span><h2 id="goals-title">План и цели</h2><p>Крупные планы переведены в суммы и шаги на каждый месяц.</p></div>
  <button class="button primary server-only" id="add-goal" type="button" onclick="openGoalForm('')"><svg><use href="#i-plus"/></svg>Новая цель</button></div>
<div class="goals-grid">{''.join(cards)}</div>
<div class="model-note"><svg><use href="#i-info"/></svg><div><strong>Как читать прогноз</strong><p>«По плану» — помесячная симуляция с указанным взносом и ставкой цели. Для подушки ставка 0%, для остальных целей она редактируется. Для пассивного дохода целевой капитал = цель в месяц × 12 / ставка; текущий капитал оценивается так же по текущему потоку. «При текущем темпе» — средний чистый взнос контура за последние 3 месяца. Максимум 600 месяцев. <b>Это расчётная модель, а не гарантия доходности или даты.</b></p></div></div>
<article class="card monthly-plan allocation-plan"><div class="card-heading"><div><span class="section-kicker">Очередность важна</span><h3>Распределение новых денег</h3></div>
  <div class="subtabs plan-tabs" role="tablist" aria-label="Режим планирования">
    <button id="plan-tab-classic" class="active" type="button" role="tab" aria-selected="true" aria-controls="plan-classic" data-plan-mode="classic" onclick="selectPlanMode('classic')">Классический план</button>
    <button id="plan-tab-rebalance" type="button" role="tab" aria-selected="false" aria-controls="plan-rebalance" data-plan-mode="rebalance" onclick="selectPlanMode('rebalance')">Ребалансировка новыми деньгами</button></div></div>
  <section id="plan-classic" data-plan-panel="classic" role="tabpanel" aria-labelledby="plan-tab-classic">
    <div class="card-heading"><div><h4>Классический план покупок на месяц</h4><p class="muted">Прежняя очередность: ИИС в запланированные месяцы, подушка, лестница, акции и остаток.</p></div>
      <div class="plan-total"><span>Новые деньги</span><label><input id="amountInput" type="number" min="0" step="any" value="{amount:.0f}" aria-label="Новые деньги на месяц в рублях"> ₽</label><button class="button secondary small-button server-only" onclick="updateAmount()">Пересчитать</button></div></div>
    <div class="plan-total-summary"><span>К покупке по плану: <b>{fmt(spent)} ₽</b></span><label>Комиссия <input id="feeInput" type="number" step="0.01" min="0" max="10" value="{fee_pct:g}" aria-label="Комиссия брокера в процентах">% <button class="button secondary small-button server-only" onclick="updateFee()">Сохранить</button></label></div>
    <div class="plan">{plan_html}</div></section>
  <section id="plan-rebalance" data-plan-panel="rebalance" role="tabpanel" aria-labelledby="plan-tab-rebalance" hidden>
    <p class="table-explanation">Расчёт учитывает только основной портфель: обычные и ручные позиции broker. Позиции, кэш и потоки ИИС не входят ни в веса классов, ни в распределение.</p>
    <div class="rebalance-controls">
      <label>Новые деньги, ₽<input id="rebalanceAmount" type="number" min="0" step="any" value="{amount:.0f}" oninput="updateRebalanceAvailable()"></label>
      <div class="rebalance-formula" id="rebalanceAvailable" aria-live="polite"></div></div>
    <label class="rebalance-check"><input id="rebalanceIncludeCash" type="checkbox" onchange="updateRebalanceAvailable()"> <span>Учесть свободный кэш основного портфеля</span></label>
    <div class="rebalance-target-heading"><h4>Целевые доли по классам</h4><button class="button secondary small-button" type="button" onclick="fillRebalanceCurrent()">Взять текущие доли</button></div>
    <div class="rebalance-targets">
      <label>Акции, %<input id="rebalanceStock" type="number" min="0" max="100" step="0.01" value="{default_targets['stock']:.2f}"></label>
      <label>Облигации, %<input id="rebalanceBond" type="number" min="0" max="100" step="0.01" value="{default_targets['bond']:.2f}"></label>
      <label>Денежный фонд (LQDT + кэш), %<input id="rebalanceCash" type="number" min="0" max="100" step="0.01" value="{default_targets['cash']:.2f}"></label></div>
    <div class="warn rebalance-validation" id="rebalanceValidation" role="alert" hidden><span id="rebalanceValidationText"></span><button class="button secondary small-button" id="rebalanceNormalize" type="button" onclick="normalizeRebalanceTargets()">Нормировать до 100%</button></div>
    <label class="rebalance-check"><input id="rebalanceCushion" type="checkbox" checked> <span>Сначала пополнить подушку до цели</span></label>
    <p class="card-footnote">Правило подушки: если всей доступной суммы не хватает до цели, направляем 100% в LQDT; иначе — 50% доступной суммы, но не больше дефицита. Если подушка уже закрыта, эта настройка нейтрально игнорируется.</p>
    <details class="details-block"><summary>Как распределяются деньги</summary><p>После подушки каждый шаг закрывает самый большой недовес класса в рублях. Перевешенные классы не докупаем. Внутри акций и облигаций сначала выбирается бумага с наименьшей текущей суммой среди кандидатов стратегии, при равенстве — порядок списков BONDS/STOCKS: так облигации закрывают наименее заполненную ступень лестницы.</p><p>Покупки проверяются с учётом будущего веса эмитента, цены и YTM облигации, НКД, целых лотов и комиссии {fee_pct:g}%. ОФЗ и эмитент «Минфин» освобождены от лимита эмитента, как в контроле основной стратегии.</p></details>
    <div class="rebalance-actions server-only"><button class="button primary" id="rebalanceCalculate" type="button" onclick="calculateRebalance()">Рассчитать распределение</button></div>
    <div id="rebalanceResult" class="rebalance-result" aria-live="polite"><div class="info-box">Задайте параметры и нажмите «Рассчитать распределение». Результат появится здесь без изменения классического плана и снимков в БД.</div></div>
  </section>
  <script type="application/json" id="rebalanceData">{rebalance_json}</script></article>
<article class="card"><div class="card-heading"><div><span class="section-kicker">Полезная привычка</span><h3>Напоминания</h3></div></div><ul class="simple-checklist">{rem_html}</ul></article>
<script type="application/json" id="goalData">{goal_json}</script>
<dialog id="goal-dialog" aria-labelledby="goal-dialog-title"><form id="goal-form" onsubmit="saveGoal(event)">
  <div class="dialog-heading"><h2 id="goal-dialog-title">Новая цель</h2><button class="icon-button" type="button" onclick="closeGoalForm()" aria-label="Закрыть"><svg><use href="#i-close"/></svg></button></div>
  <input id="goal-id" type="hidden"><label>Название<input id="goal-name" required maxlength="40" placeholder="Например, отпуск"></label>
  <label>Тип цели<select id="goal-type"><option value="accumulation">Накопление</option><option value="cushion">Подушка</option><option value="income">Пассивный доход</option></select></label>
  <div class="form-row"><label>Уже есть, ₽<input id="goal-current" type="number" min="0" step="any" value="0"></label><label>Цель, ₽ или ₽/мес<input id="goal-target" type="number" min="1" step="any" required></label></div>
  <div class="form-row"><label>Взнос в месяц, ₽<input id="goal-monthly" type="number" min="0" step="any" value="10000"></label><label>Ставка годовых, %<input id="goal-rate" type="number" min="0" max="100" step="any" value="10"></label></div>
  <p class="card-footnote">Цель и взнос можно изменить позже. Текущая сумма подушки и потока обновляется автоматически.</p>
  <div class="dialog-actions"><button class="button secondary" type="button" onclick="closeGoalForm()">Отмена</button><button class="button primary" type="submit">Сохранить цель</button></div></form></dialog>'''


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
            '<article class="card metric"><div class="metric-top"><span>Ключевая ставка ЦБ</span>'
            '<svg class="amber-icon"><use href="#i-income"/></svg></div>'
            f'<strong>{key_rate["rate"]:.2f}%</strong><p>На {kr_date} · безрисковый ориентир '
            'для длинного горизонта.</p></article>')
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
            'необратимо.</div><div class="table-scroll"><table><tr><th>Дата и время</th>'
            '<th class="num">Стоимость</th><th class="num">Кэш</th>'
            '<th class="server-only"></th></tr>' + snapshot_rows + '</table></div></details>')
    rem_html = "".join(f"<li>{html_mod.escape(r)}</li>" for r in reminders)

    warn = ""
    oil = by_sector.get("нефтегаз", 0) / total if total else 0
    if oil > profile["max_sector_weight"]:
        warn = (f'<div class="warn">⚠ Нефтегаз занимает {oil:.1%} портфеля '
                f'при лимите {profile["max_sector_weight"]:.0%} — новыми деньгами '
                f'не докупать, разбавлять другими покупками.</div>')

    main_performance = modified_dietz_for_history(history, main_profile["flows"], today=today)
    main_xirr_data = calculate_xirr_periods(pf, history, total, today, "broker")
    main_xirr_html = build_xirr_card("xirr-main", main_xirr_data, main_performance)
    main_performance_html = xirr_metric_html(main_xirr_data)
    main_paper = total - cash
    main_dividends = [d for d in dividends or [] if not position_is_iis(
        {"account": d.get("account", "broker"), "is_iis": d.get("is_iis")}, pf)]
    main_bond_analysis = build_bond_analysis(
        active_rows, bond_schedules or {}, bond_schedule_errors or {}, main_dividends, today)
    main_duration = main_bond_analysis.get("weighted_duration")
    main_duration_html = f"{main_duration:.2f} года" if main_duration is not None else "—"
    history_note = (
        'Сравнение построено по единому основному контуру из run_items: старые позиции ИИС '
        'исключены задним числом, поэтому на дате перехода нет искусственного обвала. '
        'В старых снимках кэш относится к основному счёту; раздельный кэш ИИС доступен '
        'с первого снимка новой версии.')
    all_pnl_html = pnl_badge(pnl_summary(all_active_rows))
    main_pnl_html = pnl_badge(pnl_summary(active_rows))
    iis_pnl_html = pnl_badge(pnl_summary(
        [r for r in all_active_rows if position_is_iis(r["pos"], pf)]))
    hero_history = load_contour_history("all", pf)
    hero_chart = hero_sparkline_svg(hero_history)
    info = iis_info(iis_cfg, today)
    iis_accounts_count = len([a for a in (pf or {}).get("tinvest", {}).get("accounts", [])
                              if account_meta_is_iis(a)
                              and str(a.get("id")) in _selected_account_ids((pf or {}).get("tinvest", {}))])
    if iis_accounts_count > 1:
        iis_badge = f"{iis_accounts_count} ИИС"
        iis_heading = f"{iis_accounts_count} счёта ИИС"
    else:
        iis_badge = info["name"] if info["type"] else "ИИС"
        iis_heading = info["name"] if info["type"] else "ИИС"
    opened_badge = (f'<span class="soft-badge">открыт в {info["opened"].year}</span>'
                    if info["opened"] else "")
    passive_annual = 0.0
    upcoming_payments = []
    for row in all_active_rows:
        q = row.get("q")
        if not q or q.get("kind") != "bond":
            continue
        qty = float(row["pos"].get("qty") or 0)
        annual = float(q.get("coupon_yield_year") or 0) * qty
        passive_annual += annual * _income_tax_factor(row)
        if q.get("next_coupon") and float(q.get("coupon") or 0) > 0:
            upcoming_payments.append((q["next_coupon"], q["coupon"] * qty * _income_tax_factor(row),
                                      q.get("name") or row["pos"].get("query"),
                                      position_is_iis(row["pos"], pf)))
    passive_monthly = passive_annual / 12
    upcoming_payments.sort(key=lambda item: item[0])
    payment_preview = ""
    for date_s, value, name, is_iis in upcoming_payments[:3]:
        try:
            parsed = parse_user_date(date_s)
            day, month = parsed.day, parsed.strftime("%b").replace(".", "")
        except ValueError:
            day, month = "—", ""
        payment_preview += (
            f'<div><span class="date-box"><b>{day}</b>{html_mod.escape(str(month))}</span>'
            f'<span><strong>{html_mod.escape(str(name))}</strong>'
            f'<small>{"ИИС" if is_iis else "Основной счёт"}</small></span>'
            f'<b class="positive">+{fmt(value)} ₽</b></div>')
    if not payment_preview:
        payment_preview = '<p class="muted">Ближайшие купоны появятся после загрузки расписаний.</p>'
    attention_html = "".join(
        f'<li><span class="attention-mark blue-bg"></span><div><strong>{html_mod.escape(item)}</strong></div>'
        '<a href="#goals" aria-label="Перейти к плану"><svg><use href="#i-arrow"/></svg></a></li>'
        for item in advice[:3]) or '<li><span class="attention-mark green-bg"></span><div><strong>Данные обновлены. Дополнительных действий не требуется.</strong></div></li>'
    goals_html = build_goals_section(
        pf, liquid, passive_monthly, amount, spent, fee_pct, plan_html, rem_html, today,
        main_rows=main_rows, cash=cash)

    return f"""<!DOCTYPE html>
<html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="data:,">
<title>Инвест-дашборд · {today:%d-%m-%Y}</title>
<script>try{{document.documentElement.style.setProperty('--ui-scale',localStorage.getItem('invest_ui_scale')||'1')}}catch(e){{document.documentElement.style.setProperty('--ui-scale','1')}}</script>
<style>{CSS}</style></head>
<body>
<a class="skip-link" href="#content">К содержимому</a>
<svg class="svg-defs" aria-hidden="true">
  <symbol id="i-overview" viewBox="0 0 24 24"><path d="M4 13h6V4H4v9Zm0 7h6v-4H4v4Zm10 0h6v-9h-6v9Zm0-16v4h6V4h-6Z"/></symbol>
  <symbol id="i-portfolio" viewBox="0 0 24 24"><path d="M4 7h16v13H4V7Zm4-3h8v3h2V2H6v5h2V4Zm-3 8h14M10 12v3h4v-3"/></symbol>
  <symbol id="i-iis" viewBox="0 0 24 24"><path d="M12 3 4 7v5c0 5 3.4 8 8 9 4.6-1 8-4 8-9V7l-8-4Zm-3 9 2 2 4-5"/></symbol>
  <symbol id="i-goals" viewBox="0 0 24 24"><circle cx="12" cy="12" r="8"/><circle cx="12" cy="12" r="4"/><path d="m14 10 6-6m-4 0h4v4"/></symbol>
  <symbol id="i-payments" viewBox="0 0 24 24"><path d="M5 3v18M19 3v18M3 7h18M3 17h18M8 11h8"/></symbol>
  <symbol id="i-history" viewBox="0 0 24 24"><path d="M4 5v5h5M4.8 15a8 8 0 1 0 .5-7M12 7v5l3 2"/></symbol>
  <symbol id="i-menu" viewBox="0 0 24 24"><path d="M4 7h16M4 12h16M4 17h16"/></symbol>
  <symbol id="i-close" viewBox="0 0 24 24"><path d="m6 6 12 12M18 6 6 18"/></symbol>
  <symbol id="i-arrow" viewBox="0 0 24 24"><path d="M5 12h14m-5-5 5 5-5 5"/></symbol>
  <symbol id="i-info" viewBox="0 0 24 24"><circle cx="12" cy="12" r="9"/><path d="M12 11v6M12 7v.2"/></symbol>
  <symbol id="i-plus" viewBox="0 0 24 24"><path d="M12 5v14M5 12h14"/></symbol>
  <symbol id="i-refresh" viewBox="0 0 24 24"><path d="M20 7v5h-5M4 17v-5h5M6 8a7 7 0 0 1 12-1l2 3M4 14l2 3a7 7 0 0 0 12-1"/></symbol>
  <symbol id="i-car" viewBox="0 0 24 24"><path d="m5 11 2-5h10l2 5M4 11h16v7H4v-7Zm2 7v2m12-2v2M7 15h2m6 0h2"/></symbol>
  <symbol id="i-shield" viewBox="0 0 24 24"><path d="M12 3 5 6v5c0 5 3 8 7 10 4-2 7-5 7-10V6l-7-3Zm-3 9 2 2 4-4"/></symbol>
  <symbol id="i-income" viewBox="0 0 24 24"><path d="M12 3v18M17 7c0-2-2-3-5-3S7 5 7 8s2 3 5 4 5 2 5 5-2 4-5 4-5-1-5-3"/></symbol>
</svg>
<div class="overlay" id="overlay" hidden></div>
<aside class="sidebar" id="sidebar" aria-label="Основная навигация">
  <div class="brand"><div class="brand-mark" aria-hidden="true"><span></span><span></span><span></span></div>
    <div><strong>Мой капитал</strong><small>инвест-дашборд</small></div>
    <button class="icon-button close-menu" id="close-menu" aria-label="Закрыть меню"><svg><use href="#i-close"/></svg></button></div>
  <nav class="nav-list">
    <a class="nav-link" href="#overview" data-section="overview"><svg><use href="#i-overview"/></svg><span>Обзор</span></a>
    <a class="nav-link" href="#portfolio" data-section="portfolio"><svg><use href="#i-portfolio"/></svg><span>Основной портфель</span></a>
    <a class="nav-link" href="#iis" data-section="iis"><svg><use href="#i-iis"/></svg><span>ИИС</span><span class="nav-badge">{html_mod.escape(iis_badge)}</span></a>
    <a class="nav-link" href="#goals" data-section="goals"><svg><use href="#i-goals"/></svg><span>План и цели</span></a>
    <a class="nav-link" href="#payments" data-section="payments"><svg><use href="#i-payments"/></svg><span>Выплаты и лестница</span></a>
    <a class="nav-link" href="#history" data-section="history"><svg><use href="#i-history"/></svg><span>История и настройки</span></a>
  </nav>
  <div class="sidebar-bottom"><div class="discipline-note"><span class="status-dot"></span><div>
    <strong>План на месяц готов</strong><small>{fmt(spent)} ₽ из {fmt(amount)} ₽ · {len(plan)} шагов</small></div>
    <a href="#goals" aria-label="Открыть план на месяц"><svg><use href="#i-arrow"/></svg></a></div>
    <p>Спокойный учёт. Регулярные взносы. Понятные ограничения.</p></div>
</aside>
<main class="main" id="app">
<header class="topbar" id="content">
  <div class="topbar-title"><button class="icon-button menu-button" id="open-menu" aria-label="Открыть меню" aria-controls="sidebar" aria-expanded="false"><svg><use href="#i-menu"/></svg></button>
    <div><p class="eyebrow" id="section-eyebrow">Мои финансы</p><h1 id="section-title">Обзор</h1></div></div>
  <div class="topbar-actions server-only"><span class="demo-badge">MOEX ISS · {datetime.datetime.now():%H:%M}</span>
    <select id="autoSelect" onchange="setAutoRefresh(parseInt(this.value,10))" title="Автообновление данных">
      <option value="0">Авто: выкл</option><option value="60">Авто: 1 мин</option><option value="300">Авто: 5 мин</option><option value="900">Авто: 15 мин</option></select>
    <span class="scale-label">Масштаб:</span><div class="scale-control" role="group" aria-label="Масштаб интерфейса">
      <button type="button" data-ui-scale="1" aria-pressed="true" onclick="applyUiScale('1')" title="Стандартный масштаб 100%">100%</button>
      <button type="button" data-ui-scale="1.15" aria-pressed="false" onclick="applyUiScale('1.15')" title="Увеличенный масштаб 115%">115%</button>
      <button type="button" data-ui-scale="1.25" aria-pressed="false" onclick="applyUiScale('1.25')" title="Крупный масштаб 125%">125%</button></div>
    <button class="button secondary refresh-button" onclick="refreshQuotes(this)"><svg><use href="#i-refresh"/></svg><span>Обновить данные</span></button>
    <button class="button secondary snapshot-button" onclick="saveSnapshot(this)"><svg><use href="#i-history"/></svg><span>Снимок в БД</span></button>
  </div>
</header>
<div class="fixture-note"><svg><use href="#i-info"/></svg><span>Обновлено {datetime.datetime.now():%d-%m-%Y %H:%M:%S} · снимков в базе: {len(history)} · только локальные данные и MOEX ISS</span></div>

<section class="page" id="page-overview" data-title="Обзор" aria-labelledby="overview-title">
  <div class="page-intro"><div><h2 id="overview-title">Ваши деньги под контролем</h2><p>Главное по счетам — без смешения доходности и пополнений.</p></div><span class="as-of">{date_ru(today)}</span></div>
  <article class="hero-card"><div class="hero-main"><span class="label">Капитал на всех счетах</span>
    <div class="hero-value">{fmt(all_total)} <span>₽</span></div>{all_pnl_html}</div>
    <div class="hero-chart" aria-label="История стоимости портфеля">{hero_chart}
      <div class="chart-caption"><span>История стоимости всех счетов</span><span>{len(hero_history)} снимков</span></div></div></article>
  <div class="account-grid">
    <article class="card account-card"><div class="card-heading"><div><span class="account-kicker blue">Основной счёт</span><h3>Основной портфель</h3></div><a class="text-link" href="#portfolio">Подробнее <svg><use href="#i-arrow"/></svg></a></div>
      <div class="account-total">{fmt(total)} ₽</div>{main_pnl_html}
      <div class="account-split"><span>Бумаги <b>{fmt(main_paper)} ₽</b></span><span>Свободно <b>{fmt(cash)} ₽</b></span></div></article>
    <article class="card account-card iis-accent"><div class="card-heading"><div><span class="account-kicker amber">Индивидуальный инвестиционный счёт</span><h3>{html_mod.escape(iis_heading)} {opened_badge}</h3></div><a class="text-link" href="#iis">Подробнее <svg><use href="#i-arrow"/></svg></a></div>
      <div class="account-total">{fmt(iis_total)} ₽</div>{iis_pnl_html}
      <div class="account-split"><span>Бумаги <b>{fmt(iis_value)} ₽</b></span><span>Свободно <b>{fmt(iis_cash(pf))} ₽</b></span></div></article>
  </div>
  <div class="metrics-grid auto-fit">
    <article class="card metric"><div class="metric-top"><span>Подушка безопасности</span><svg class="green-icon"><use href="#i-shield"/></svg></div><strong>{fmt(liquid)} ₽</strong><div class="progress"><i style="width:{cushion_pct:.0f}%;background:var(--green)"></i></div><p>{cushion_pct:.0f}% от цели {fmt(cushion_target)} ₽ · основной контур</p></article>
    <article class="card metric"><div class="metric-top"><span>Пассивный доход</span><svg><use href="#i-income"/></svg></div><strong>{fmt(passive_monthly)} ₽<small>/мес</small></strong><p>Средний прогноз по купонам. Выплаты приходят неравномерно.</p></article>
    <article class="card metric"><div class="metric-top"><span>План на месяц</span><svg><use href="#i-goals"/></svg></div><strong>{fmt(spent)} ₽</strong><p>Из {fmt(amount)} ₽ · {len(plan)} шагов с учётом лимитов.</p><a href="#goals" class="metric-link">Посмотреть план <svg><use href="#i-arrow"/></svg></a></article>
    <article class="card metric"><div class="metric-top"><span>XIRR за 12 мес</span><svg><use href="#i-history"/></svg></div><strong>{main_performance_html}</strong><p>Основной портфель. Годовая доходность денег с учётом дат взносов.</p></article>
    {key_rate_card}
  </div>{warn}
  <div class="two-columns overview-bottom"><article class="card"><div class="card-heading"><div><span class="section-kicker">Дисциплина</span><h3>Что требует внимания</h3></div><span class="count-badge">{min(3, len(advice))}</span></div><ul class="attention-list">{attention_html}</ul></article>
    <article class="card"><div class="card-heading"><div><span class="section-kicker">Ближайшие выплаты</span><h3>Ожидаемые купоны</h3></div><a class="text-link" href="#payments">Календарь <svg><use href="#i-arrow"/></svg></a></div><div class="payment-preview">{payment_preview}</div><p class="card-footnote">Прогноз по текущему расписанию. Фактические суммы могут отличаться.</p></article></div>
</section>

<section class="page" id="page-portfolio" data-title="Основной портфель" hidden>
  <div class="page-intro"><div><span class="section-kicker">Брокерский счёт · без ИИС</span><h2>Основной портфель</h2>
    <p>Состав, риски и решения только по обычному контуру.</p></div></div>
  <div class="metrics-grid three compact-metrics">
    <article class="card metric"><span>Стоимость с кэшем</span><strong>{fmt(total)} ₽</strong>{main_pnl_html}</article>
    <article class="card metric"><span>Свободные деньги</span><strong>{fmt(cash)} ₽</strong>
      <div class="inline-form server-only"><input id="cashInput" type="number" step="any" min="0" value="{cash:.0f}">
      <button class="button secondary small-button" onclick="updateCash()">Сохранить</button></div></article>
    <article class="card metric"><span>Дюрация облигаций</span><strong>{main_duration_html}</strong><p>Чувствительность облигаций основного контура к изменению ставки.</p></article>
  </div>
  {main_xirr_html}
  <div class="two-columns structure-grid">
    <article class="card"><div class="card-heading"><div><span class="section-kicker">Распределение</span><h3>Структура портфеля</h3></div></div><div class="allocation-wrap">
      {donut_svg(class_items)}<div class="legend">{legend}</div></div></article>
    <article class="card"><div class="card-heading"><div><span class="section-kicker">Контроль риска</span><h3>Сектора</h3></div></div>{sec_bars}</article>
  </div>
  <article class="card table-card"><div class="card-heading"><div><span class="section-kicker">Только основной контур</span><h3>Позиции и результат</h3></div></div>{positions_table}
    <form class="inline-form server-only" onsubmit="addPos(event)">
      <input id="addQuery" placeholder="Тикер / ISIN (напр. SBER)" required>
      <input id="addQty" type="number" step="any" min="0" placeholder="Кол-во" required>
      <input id="addAvgPrice" type="number" step="any" min="0" placeholder="Ср. цена (₽)">
      <select id="addAccount"><option value="broker">Обычный счёт</option><option value="iis">Ручной ИИС</option></select>
      <input id="addNote" placeholder="Название (пусто = с MOEX)">
      <button type="submit" class="button primary">Добавить позицию</button></form></article>
  <article class="card table-card"><div class="card-heading"><div><span class="section-kicker">Следующий шаг</span><h3>Базовые рекомендации</h3></div></div><ul class="rem">{advice_html}</ul></article>
  {candles_html}{fundamentals_html}
</section>

<section class="page" id="page-iis" data-title="ИИС" hidden>{iis_section_html}</section>

<section class="page" id="page-goals" data-title="План и цели" hidden>{goals_html}</section>

<section class="page" id="page-payments" data-title="Выплаты и лестница" hidden>
  <div class="page-intro"><div><span class="section-kicker">Купоны · дивиденды · погашения</span><h2>Выплаты и лестница</h2>
    <p>Общий контур с подписями счетов и налоговым режимом по каждой позиции.</p></div></div>
  <article class="card table-card"><div class="card-heading"><div><span class="section-kicker">Прогноз по расписанию</span><h3>Купоны по облигациям</h3></div></div>{coupons_html}</article>
  <article class="card table-card"><div class="card-heading"><div><span class="section-kicker">Только объявленные события</span><h3>Дивиденды и общий пассивный доход</h3></div></div>{dividends_html}</article>
  {bond_planning_html}
</section>

<section class="page" id="page-history" data-title="История и настройки" hidden>
  <div class="page-intro"><div><span class="section-kicker">Данные, операции и параметры</span><h2>История и настройки</h2>
    <p>Результат основного контура, операции всех выбранных счетов и локальные данные.</p></div></div>
  <p class="muted">Сравнение учитывает только основной портфель и его пополнения.</p>
  <details class="details-block"><summary>Как считается сравнение с индексом (подробности)</summary><p>{history_note}</p></details>
  {benchmark_html}
  {deals_html}
  <div class="card"><h2>История стоимости основного портфеля</h2>{history_html}{history_management}</div>
  <details class="card settings-block" open><summary><h2>Синхронизация с брокером</h2></summary>{broker_html}</details>
  <details class="card settings-block"><summary><h2>Профиль, лимиты и автоматика</h2></summary>{profile_html}</details>
</section>

<div class="footer">Калькулятор дисциплины, а не индивидуальная
инвестрекомендация · котировки MOEX ISS · портфель.db</div>
</main>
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
        '<div class="table-scroll"><table><tr><th>Бумага</th><th class="num">3 мес</th><th class="num">6 мес</th>'
        '<th class="num">12 мес</th><th class="num">От макс. за год</th>'
        '<th class="num">Волатильность, год</th></tr>' + body + '</table></div>'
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
    "OPERATION_TYPE_DIV_EXT": "Выплата дивидендов на карту",
    "OPERATION_TYPE_DIVIDEND_TRANSFER": "Передача дивидендного дохода",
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


def cached_xirr_operations(pf):
    """Кэш XIRR доступен и без токена; устаревание не скрывает прошлые данные."""
    result = []
    for cache in (((pf or {}).get("tinvest") or {}).get("xirr_flow_cache") or {}).values():
        result.extend(dict(item) for item in cache.get("items") or [])
    return result


def _xirr_operation_batches(cfg, account_id, now):
    """Годовые батчи от открытия счёта; без даты — не менее десяти лет."""
    opened = str(_tinvest_account_meta(cfg, account_id).get("openedDate") or "")
    try:
        start = datetime.datetime.fromisoformat(opened.replace("Z", "+00:00"))
        if start.tzinfo is None:
            start = start.replace(tzinfo=datetime.timezone.utc)
    except (TypeError, ValueError):
        start = now - datetime.timedelta(days=3650)
    start = start.astimezone(datetime.timezone.utc)
    now = now.astimezone(datetime.timezone.utc)
    batches = []
    while start < now:
        end = min(now, start + datetime.timedelta(days=365))
        batches.append((start.isoformat(), end.isoformat()))
        start = end
    return batches


def _xirr_cache_item(op, account_id, meta):
    """Сохраняет только исполненные вводы/выводы и явные типы выплат.

    Официальный DIV_EXT однозначно означает дивиденды на карту. COUPON,
    DIVIDEND и DIVIDEND_TRANSFER не доказывают вывод из портфеля, поэтому
    сохраняются отдельно для проверки и не становятся внешними потоками.
    """
    otype = _tinvest_operation_type(op)
    external_types = {"OPERATION_TYPE_INPUT", "OPERATION_TYPE_OUTPUT", "OPERATION_TYPE_DIV_EXT"}
    payment_types = {"OPERATION_TYPE_COUPON", "OPERATION_TYPE_DIVIDEND",
                     "OPERATION_TYPE_DIVIDEND_TRANSFER"}
    if otype not in external_types | payment_types:
        return None
    try:
        raw_amount = _money(op.get("payment"))
        day = _xirr_date(str(op.get("date") or "")[:10])
    except (TypeError, ValueError, OverflowError):
        return None
    if not math.isfinite(raw_amount) or not raw_amount:
        return None
    is_payout = otype == "OPERATION_TYPE_DIV_EXT"
    if otype == "OPERATION_TYPE_INPUT":
        amount = abs(raw_amount)
    elif otype in ("OPERATION_TYPE_OUTPUT", "OPERATION_TYPE_DIV_EXT"):
        amount = -abs(raw_amount)
    else:
        amount = abs(raw_amount)
    return {
        "id": str(op.get("id") or ""), "date": day.isoformat(), "amount": round(amount, 2),
        "operation_type": otype, "category": "external" if otype in external_types else "issuer_payment",
        "payout_to_card": is_payout, "source": "tinvest",
        "account_key": f"tinvest:{account_id}", "account_id": str(account_id),
        "is_iis": bool(meta.get("is_iis")),
        "note": _tinvest_operation_label(otype),
        "instrumentUid": str(op.get("instrumentUid") or ""),
    }


def tinvest_xirr_flow_history(pf, account_id, token=None, force=False):
    """Вся история внешних потоков счёта с кэшем JSON на один час."""
    cfg = pf.setdefault("tinvest", {})
    caches = cfg.setdefault("xirr_flow_cache", {})
    cached = caches.get(str(account_id)) or {}
    token = token or cfg.get("token") or os.environ.get("TINVEST_TOKEN")
    if not token:
        return list(cached.get("items") or []), cached.get("warning")
    cached_at = None
    try:
        cached_at = datetime.datetime.fromisoformat(str(cached.get("cached_at") or ""))
    except (TypeError, ValueError):
        pass
    if (not force and cached_at
            and datetime.datetime.now() - cached_at < datetime.timedelta(hours=1)):
        return list(cached.get("items") or []), cached.get("warning")

    now = datetime.datetime.now(datetime.timezone.utc)
    meta = _tinvest_account_meta(cfg, account_id)
    items = []
    warnings = []
    seen_ids = set()
    seen_fallback = set()
    for from_dt, to_dt in _xirr_operation_batches(cfg, account_id, now):
        operations, warning = _tinvest_operations_by_cursor(account_id, token, from_dt, to_dt)
        if warning:
            warnings.append(warning)
        for op in operations:
            item = _xirr_cache_item(op, account_id, meta)
            if not item:
                continue
            fallback = (item["category"], item["date"], item["amount"], item["operation_type"])
            if item["id"] and item["id"] in seen_ids:
                continue
            if not item["id"] and fallback in seen_fallback:
                continue
            if item["id"]:
                seen_ids.add(item["id"])
            seen_fallback.add(fallback)
            items.append(item)
    items.sort(key=lambda item: (item["date"], item["id"]))
    warning = " ".join(dict.fromkeys(warnings)) or None
    caches[str(account_id)] = {
        "cached_at": datetime.datetime.now().isoformat(timespec="seconds"),
        "items": items, "warning": warning,
    }
    return items, warning


def update_xirr_flow_cache(pf):
    """Обновляет раздельные кэши выбранных счетов и сохраняет их в JSON."""
    cfg = pf.setdefault("tinvest", {})
    token = cfg.get("token") or os.environ.get("TINVEST_TOKEN")
    if not token:
        return []
    before = json.dumps(cfg.get("xirr_flow_cache") or {}, ensure_ascii=False, sort_keys=True)
    old_warning = cfg.get("xirr_flow_warning")
    warnings = []
    for account_id in _selected_account_ids(cfg):
        try:
            _, warning = tinvest_xirr_flow_history(pf, account_id, token)
            if warning:
                warnings.append(f"{_tinvest_account_meta(cfg, account_id).get('name')}: {warning}")
        except Exception as exc:
            warnings.append(f"{_tinvest_account_meta(cfg, account_id).get('name')}: "
                            f"история потоков недоступна: {str(exc)[:160]}")
    if warnings:
        cfg["xirr_flow_warning"] = " ".join(warnings)
    else:
        cfg.pop("xirr_flow_warning", None)
    after = json.dumps(cfg.get("xirr_flow_cache") or {}, ensure_ascii=False, sort_keys=True)
    if before != after or old_warning != cfg.get("xirr_flow_warning"):
        save_portfolio(pf)
    return warnings


def _tinvest_average_price(raw, kind):
    if kind == "bond":
        avg_pct = _money(raw.get("averagePositionPricePt"))
        if avg_pct > 0:
            return {"avg_price_pct": round(avg_pct, 6)}
    for field in ("averagePositionPrice", "averagePositionPriceFifo"):
        avg = _money(raw.get(field))
        if avg > 0:
            return {"avg_price": round(avg, 4), "avg_price_source": field}
    return {}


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
            item.update(_tinvest_average_price(raw, ins["kind"]))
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
        '<div class="table-scroll"><table><tr><th>Эмитент / отчёт</th><th class="num">Долг/активы</th>'
        '<th class="num">Чистый долг/прибыль</th><th class="num">ROE</th>'
        '<th class="num">Прибыль 3 года</th><th class="num">Оценка</th></tr>'
        + body + '</table></div>'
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
            f'<input type="checkbox" name="tinvestAccount" value="{html_mod.escape(account_id, quote=True)}"'
            f' data-is-iis="{str(account_meta_is_iis(account)).lower()}"{checked}>'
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
            update_xirr_flow_cache(pf)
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

                if self.path == "/api/rebalance":
                    with state.lock:
                        result = build_rebalance_plan(
                            data.get("amount", 0),
                            rows_for_contour(state.rows, "broker", state.pf),
                            state.cache, state.cash, fee_pct=state.fee_pct, pf=state.pf,
                            targets=data.get("targets"),
                            include_cash=bool(data.get("include_cash", False)),
                            cushion_first=bool(data.get("cushion_first", True)))
                    return self._send_json(200, {"html": render_rebalance_result(result)})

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
                    elif action == "goal_save":
                        goal_type = str(data.get("type") or "accumulation")
                        if goal_type not in ("accumulation", "cushion", "income"):
                            raise ValueError("Неизвестный тип цели")
                        name = str(data.get("name") or "").strip()
                        if not name:
                            raise ValueError("Название цели не должно быть пустым")
                        target = float(data.get("target") or 0)
                        current = float(data.get("current") or 0)
                        monthly = float(data.get("monthly") or 0)
                        rate = float(data.get("rate") or 0)
                        if not (target > 0 and current >= 0 and monthly >= 0 and 0 <= rate <= 100):
                            raise ValueError("Проверьте сумму, взнос и ставку цели")
                        goal_id = str(data.get("id") or "").strip()
                        if not goal_id:
                            goal_id = f"goal-{int(datetime.datetime.now().timestamp() * 1000)}"
                        if not re.fullmatch(r"[A-Za-z0-9_-]{1,60}", goal_id):
                            raise ValueError("Некорректный идентификатор цели")
                        goals = goal_settings(pf)
                        categories = {g["id"]: g.get("category", "Личная цель") for g in goals}
                        item = {"id": goal_id, "name": name, "type": goal_type,
                                "category": categories.get(goal_id, "Личная цель"),
                                "target": target, "current": current,
                                "monthly": monthly, "rate": rate}
                        replaced = False
                        for idx, old in enumerate(goals):
                            if old.get("id") == goal_id:
                                goals[idx] = item
                                replaced = True
                                break
                        if not replaced:
                            goals.append(item)
                        pf["goals"] = goals
                        if goal_type == "cushion":
                            pf["cushion_target"] = target
                        msg = f"Цель «{name}» сохранена"
                    elif action == "goal_delete":
                        goal_id = str(data.get("id") or "")
                        pf["goals"] = [g for g in goal_settings(pf) if g.get("id") != goal_id]
                        msg = "Цель удалена"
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
