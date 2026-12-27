import copy
import datetime
import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import invest


EXECUTED = "OPERATION_STATE_EXECUTED"
CANCELLED = "OPERATION_STATE_CANCELLED"
CURSOR_METHOD = "tinkoff.public.invest.api.contract.v1.OperationsService/GetOperationsByCursor"
ACCOUNTS_METHOD = "tinkoff.public.invest.api.contract.v1.UsersService/GetAccounts"


def money(value):
    return {"units": str(value), "nano": 0}


def operation(op_id, op_type, amount, state=EXECUTED, uid=""):
    return {
        "id": op_id, "type": op_type, "state": state,
        "date": "2026-12-20T12:00:00Z", "payment": money(amount),
        "instrumentUid": uid, "quantity": 1 if uid else 0,
    }


class TwoAccountsApi:
    def __init__(self):
        self.calls = []
        self.broker_qty = 10
        self.iis_qty = 5
        self.accounts = [
            {"id": "broker-1", "name": "Основной", "type": "ACCOUNT_TYPE_BROKER",
             "openedDate": "2020-01-01T00:00:00Z"},
            {"id": "iis-3", "name": "Долгосрочный", "type": "ACCOUNT_TYPE_IIS",
             "openedDate": "2026-12-01T00:00:00Z"},
        ]

    def _operations(self, account_id, cursor):
        if cursor == "page-2":
            return {"items": [
                operation(f"{account_id}-output", "OPERATION_TYPE_OUTPUT", -100),
                operation(f"{account_id}-dividend", "OPERATION_TYPE_DIVIDEND", 40,
                          uid="uid-dividend"),
            ], "nextCursor": ""}
        if cursor:
            raise AssertionError(f"Неизвестный cursor: {cursor}")
        return {"items": [
            operation(f"{account_id}-input", "OPERATION_TYPE_INPUT", 5000),
            operation(f"{account_id}-cancelled", "OPERATION_TYPE_INPUT", 9000,
                      state=CANCELLED),
            operation(f"{account_id}-coupon", "OPERATION_TYPE_COUPON", 70,
                      uid="uid-bond"),
            operation(f"{account_id}-coupon-cancelled", "OPERATION_TYPE_COUPON", 700,
                      state=CANCELLED, uid="uid-bond"),
        ], "nextCursor": "page-2"}

    def __call__(self, method, payload, token):
        self.calls.append((method, copy.deepcopy(payload)))
        if method == ACCOUNTS_METHOD:
            return {"accounts": copy.deepcopy(self.accounts)}
        if method == CURSOR_METHOD:
            return self._operations(payload["accountId"], payload.get("cursor", ""))
        if method.endswith("OperationsService/GetPortfolio"):
            if payload["accountId"] == "broker-1":
                return {"positions": [{
                    "instrumentUid": "uid-share", "quantity": money(self.broker_qty),
                    "averagePositionPrice": money(90),
                }]}
            return {"positions": [{
                "instrumentUid": "uid-bond", "quantity": money(self.iis_qty),
                "averagePositionPricePt": money(99),
            }]}
        if method.endswith("OperationsService/GetPositions"):
            cash = 1000 if payload["accountId"] == "broker-1" else 2000
            return {"money": [{"currency": "rub", **money(cash)}]}
        raise AssertionError(f"Неожиданный запрос: {method}")


def fixture_portfolio():
    api = TwoAccountsApi()
    pf = {
        "cash_rub": 300,
        "positions": [
            {"query": "A-STOCK", "qty": 2, "avg_price": 77, "account": "broker",
             "note": "Ручной дубль"},
            {"query": "MANUAL-IIS", "qty": 3, "avg_price": 11, "account": "iis",
             "note": "Ручной ИИС"},
            {"query": "OTHER", "qty": 4, "account": "tinvest:other",
             "account_id": "other", "source": "tinvest", "note": "Другой счёт"},
            {"query": "A-STOCK", "qty": 8, "avg_price": 80, "account": "broker",
             "source": "tinvest", "note": "Старая синхронизация"},
        ],
        "flows": [{"date": "2026-12-01", "amount": 123, "account_key": "broker",
                   "note": "Ручной поток"}],
        "tinvest": {
            "token": "fixture-token", "account_id": "broker-1",
            "accounts": copy.deepcopy(api.accounts),
            "selected_account_ids": ["broker-1", "iis-3"],
            "sync_payments": False,
        },
    }
    return pf, api


def instrument(uid, token):
    if uid == "uid-share":
        return {"query": "A-STOCK", "name": "Акция A", "kind": "stock", "figi": "figi-a"}
    if uid == "uid-bond":
        return {"query": "B-BOND", "name": "Облигация B", "kind": "bond", "figi": "figi-b"}
    return {"query": uid, "name": uid, "kind": "stock", "figi": ""}


class MultiAccountSyncTest(unittest.TestCase):
    def test_independent_positions_cash_flows_and_repeat_sync(self):
        pf, api = fixture_portfolio()
        with mock.patch.object(invest, "_tinvest_request", side_effect=api), \
                mock.patch.object(invest, "tinvest_instrument", side_effect=instrument):
            first = invest.tinvest_sync(pf)

        self.assertEqual(first["positions"], 2)
        self.assertEqual(first["flows_added"], 4)
        positions = pf["positions"]
        self.assertEqual(sum(p.get("account_id") == "broker-1" for p in positions), 1)
        self.assertEqual(sum(p.get("account_id") == "iis-3" for p in positions), 1)
        self.assertEqual(sum(p.get("account_id") == "other" for p in positions), 1)
        self.assertTrue(any(p.get("account") == "iis" and p.get("source") != "tinvest"
                            for p in positions))
        self.assertFalse(any(p.get("note") == "Ручной дубль" for p in positions))
        broker = next(p for p in positions if p.get("account_id") == "broker-1")
        iis = next(p for p in positions if p.get("account_id") == "iis-3")
        self.assertEqual(broker["avg_price"], 90)
        self.assertEqual(broker["account"], "tinvest:broker-1")
        self.assertFalse(broker["is_iis"])
        self.assertEqual(iis["avg_price_pct"], 99)
        self.assertTrue(iis["is_iis"])
        self.assertEqual(iis["account_name"], "Долгосрочный")
        self.assertEqual(pf["tinvest"]["cash_by_account"],
                         {"broker-1": 1000, "iis-3": 2000})
        self.assertEqual(invest.main_cash(pf), 1000)
        self.assertEqual(invest.account_cash(pf, "tinvest:iis-3"), 2000)

        main_flows = invest.flows_for_contour(pf["flows"], "broker", pf)
        iis_flows = invest.flows_for_contour(pf["flows"], "iis", pf)
        self.assertEqual([f["amount"] for f in main_flows], [123, 5000, -100])
        self.assertEqual([f["amount"] for f in iis_flows], [5000, -100])
        self.assertFalse(any(f.get("account_key") == "tinvest:iis-3" for f in main_flows))
        self.assertTrue(all(f["amount"] != 9000 for f in pf["flows"]))
        for method, payload in api.calls:
            if method == CURSOR_METHOD:
                self.assertEqual(payload["state"], EXECUTED)

        before = copy.deepcopy(pf)
        with mock.patch.object(invest, "_tinvest_request", side_effect=api), \
                mock.patch.object(invest, "tinvest_instrument", side_effect=instrument):
            second = invest.tinvest_sync(pf)
        self.assertEqual(second["flows_added"], 0)
        self.assertEqual(pf["positions"], before["positions"])
        self.assertEqual(pf["flows"], before["flows"])

        api.iis_qty = 7
        pf["tinvest"]["selected_account_ids"] = ["iis-3"]
        with mock.patch.object(invest, "_tinvest_request", side_effect=api), \
                mock.patch.object(invest, "tinvest_instrument", side_effect=instrument):
            invest.tinvest_sync(pf)
        broker_after = next(p for p in pf["positions"] if p.get("account_id") == "broker-1")
        iis_after = next(p for p in pf["positions"] if p.get("account_id") == "iis-3")
        self.assertEqual(broker_after["qty"], 10)
        self.assertEqual(iis_after["qty"], 7)
        self.assertTrue(any(p.get("account_id") == "other" for p in pf["positions"]))
        self.assertTrue(any(p.get("account") == "iis" and p.get("source") != "tinvest"
                            for p in pf["positions"]))

    def test_bond_average_price_falls_back_to_rubles(self):
        preferred = invest._tinvest_average_price({
            "averagePositionPricePt": money(99),
            "averagePositionPrice": money(1000),
        }, "bond")
        self.assertEqual(preferred, {"avg_price_pct": 99})
        fallback = invest._tinvest_average_price({
            "averagePositionPrice": money(950),
        }, "bond")
        self.assertEqual(fallback["avg_price"], 950)
        self.assertEqual(fallback["avg_price_source"], "averagePositionPrice")
        fifo = invest._tinvest_average_price({
            "averagePositionPriceFifo": money(900),
        }, "bond")
        self.assertEqual(fifo["avg_price"], 900)
        self.assertEqual(invest._tinvest_average_price({}, "bond"), {})

    def test_payment_history_filters_paginates_and_uses_cache(self):
        pf, api = fixture_portfolio()
        pf["tinvest"]["selected_account_ids"] = ["iis-3"]
        with mock.patch.object(invest, "_tinvest_request", side_effect=api):
            payments, warning = invest.tinvest_payment_history(pf, "iis-3")
            calls_after_first = len(api.calls)
            cached, _ = invest.tinvest_payment_history(pf, "iis-3")
        self.assertIsNone(warning)
        self.assertEqual(len(api.calls), calls_after_first)
        self.assertEqual(payments, cached)
        self.assertEqual([(p["type"], p["amount"]) for p in payments],
                         [("OPERATION_TYPE_COUPON", 70),
                          ("OPERATION_TYPE_DIVIDEND", 40)])
        self.assertTrue(all(p["account_key"] == "tinvest:iis-3" for p in payments))
        self.assertTrue(any(payload.get("cursor") == "page-2"
                            for method, payload in api.calls if method == CURSOR_METHOD))


class ContourMetricsTest(unittest.TestCase):
    def test_weighted_ytm_and_coverage(self):
        rows = [
            {"value": 100, "q": {"kind": "bond", "ytm": 10}},
            {"value": 300, "q": {"kind": "bond", "ytm": 20}},
            {"value": 100, "q": {"kind": "bond", "ytm": None}},
            {"value": 900, "q": {"kind": "stock"}},
        ]
        result = invest.weighted_bond_ytm(rows)
        self.assertAlmostEqual(result["ytm"], 17.5)
        self.assertAlmostEqual(result["coverage"], 0.8)
        self.assertEqual(result["bond_value"], 500)

    def test_modified_dietz_does_not_treat_deposit_as_income(self):
        history = [
            ("2025-12-26T12:00:00", 100000),
            ("2026-06-26T12:00:00", 150000),
            ("2026-12-26T12:00:00", 150000),
        ]
        flows = [{"date": "2026-06-26", "amount": 50000,
                  "account_key": "tinvest:iis-3"}]
        result = invest.modified_dietz_for_history(
            history, flows, today=datetime.date(2026, 12, 26))
        self.assertTrue(result["ok"])
        self.assertAlmostEqual(result["portfolio_total"], 0.0)
        self.assertEqual(result["flows_count"], 1)
        self.assertTrue(result["full_period"])

    def test_schema_and_contour_history_survive_old_to_new_transition(self):
        old_db = invest.DB_FILE
        try:
            with tempfile.TemporaryDirectory() as tmp:
                invest.DB_FILE = Path(tmp) / "fixture.db"
                conn = invest.init_db()
                before = conn.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
                conn.close()
                pf = {"tinvest": {"accounts": [
                    {"id": "iis-3", "is_iis": True, "type": "ACCOUNT_TYPE_IIS"},
                ]}}
                rows = [
                    {"zero": False, "value": 9000, "q": None,
                     "pos": {"query": "A", "account": "broker", "qty": 1}},
                    {"zero": False, "value": 5000, "q": None,
                     "pos": {"query": "B", "account": "tinvest:iis-3", "qty": 1}},
                ]
                invest.save_run(0, 15000, 1000, rows, [])
                invest.save_run(0, 10000, 1000, rows, [],
                                cash_by_account={"broker": 1000, "tinvest:iis-3": 2000})
                self.assertEqual([v for _, v in invest.load_contour_history("broker", pf)],
                                 [10000, 10000])
                self.assertEqual([v for _, v in invest.load_contour_history("iis", pf)],
                                 [5000, 7000])
                conn = sqlite3.connect(invest.DB_FILE)
                after = conn.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
                cash_accounts = conn.execute(
                    "SELECT account FROM run_items WHERE kind='cash'"
                ).fetchall()
                conn.close()
                self.assertEqual(after, before)
                self.assertEqual(cash_accounts, [("broker",), ("tinvest:iis-3",)])
        finally:
            invest.DB_FILE = old_db


class BondRegressionTest(unittest.TestCase):
    def test_bondization_uses_limit_and_start_for_all_pages(self):
        first = {
            "coupons": {"columns": ["coupondate"], "data": [["2027-01-01"]] * 100},
            "amortizations": {"columns": ["amortdate"], "data": []},
        }
        second = {
            "coupons": {"columns": ["coupondate"], "data": []},
            "amortizations": {"columns": ["amortdate"], "data": [["2028-01-01"]]},
        }
        with mock.patch.object(invest, "http_get_json", side_effect=[first, second]) as request:
            result = invest._fetch_full_bondization("FIXTURE-BOND")
        self.assertEqual(len(result["coupons"]["data"]), 100)
        self.assertEqual(result["amortizations"]["data"], [["2028-01-01"]])
        self.assertEqual([call.args[1]["start"] for call in request.call_args_list], [0, 100])
        self.assertTrue(all(call.args[1]["limit"] == 100 for call in request.call_args_list))

    def test_yield_bisection_and_duration_still_work(self):
        today = datetime.date(2026, 12, 27)
        maturity = datetime.date(2027, 12, 27)
        annual_yield = invest._solve_effective_yield([(maturity, 1100)], 1000, today)
        self.assertAlmostEqual(annual_yield, 0.10, places=3)
        row = {"value": 1000, "pos": {"qty": 1, "note": "Фикстура"},
               "q": {"secid": "FIXTURE-BOND"}}
        item = invest._duration_for_position(
            row, [{"date": maturity.isoformat(), "kind": "principal",
                   "amount": 1100, "currency": "RUB"}], today)
        self.assertIsNotNone(item)
        self.assertAlmostEqual(item["macaulay"], 1.0, places=2)
        self.assertAlmostEqual(item["modified"], 1 / 1.1, places=2)


class GoalAndChartTest(unittest.TestCase):
    def test_round_ruble_grid_and_history_without_permanent_dots(self):
        self.assertEqual(invest.nice_grid_values(148314, 160646),
                         [150000, 155000, 160000])
        html = invest.line_svg([
            ("2026-11-20T12:00:00", 148314),
            ("2026-12-27T12:00:00", 160646),
        ])
        self.assertIn("150 000 ₽", html)
        self.assertIn("160 000 ₽", html)
        self.assertNotIn("k</text>", html)
        self.assertNotIn('r="3.4"', html)
        self.assertIn('viewBox="0 0 1200 260"', html)
        self.assertIn('text-anchor="start">20.11</text>', html)
        self.assertIn('text-anchor="end">27.12</text>', html)

    def test_duration_scenarios_color_all_signed_values(self):
        item = {"secid": "BOND", "name": "Облигация", "value": 100,
                "yield": 0.1, "macaulay": 3.2, "modified": 3.1,
                "scenarios": {-0.01: 1, 0.01: -2, 0.02: -4}}
        analysis = {"duration_items": [item], "covered": 100, "bond_value": 100,
                    "weighted_duration": 3.1, "duration_skipped": [],
                    "scenarios": [{"shift": -0.01, "delta": 1},
                                  {"shift": 0.01, "delta": -2},
                                  {"shift": 0.02, "delta": -4}]}
        html = invest.build_duration_card(analysis, 100)
        self.assertIn('class="analysis-value down">−2 ₽</div>', html)
        self.assertIn('class="analysis-value down">−2.00%</div>', html)
        self.assertIn('<td class="num down">-2.00%</td>', html)
        self.assertIn('<td class="num up">+1.00%</td>', html)

    def test_goal_defaults_and_flow_average_are_contour_aware(self):
        pf = {
            "flows": [
                {"date": "2026-12-01", "amount": 100, "account_key": "broker"},
                {"date": "2026-11-01", "amount": 200, "account_key": "broker"},
                {"date": "2026-10-01", "amount": 300, "account_key": "broker"},
                {"date": "2026-12-02", "amount": 900, "account_key": "iis"},
            ]
        }
        today = datetime.date(2026, 12, 27)
        self.assertEqual(invest.average_contour_flow(pf, "broker", today), 200)
        self.assertEqual(invest.average_contour_flow(pf, "all", today), 500)
        self.assertIsNone(invest.average_contour_flow({"flows": []}, "broker", today))
        goals = invest.goal_settings(pf, liquid=3000, passive_monthly=500)
        self.assertEqual(goals[0]["target"], 700000)
        self.assertEqual(goals[0]["current"], 0)
        self.assertEqual(goals[1]["current"], 3000)
        self.assertEqual(goals[2]["current"], 500)
        self.assertEqual(invest.goal_settings({"goals": []}), [])

    def test_goal_simulation_is_transparent_and_honest(self):
        today = datetime.date(2026, 12, 27)
        goal = {"type": "accumulation", "target": 3000, "current": 0,
                "monthly": 1000, "rate": 0}
        self.assertEqual(invest.simulate_goal_date(goal, 1000, today), "март 2027")
        self.assertEqual(invest.simulate_goal_date(goal, 0, today), "Задайте взнос")
        achieved = dict(goal, current=3000)
        self.assertEqual(invest.simulate_goal_date(achieved, 1000, today), "Цель достигнута")
        income = {"type": "income", "target": 1000, "current": 100,
                  "monthly": 100, "rate": 12}
        self.assertNotIn(invest.simulate_goal_date(income, 100, today),
                         {"Задайте взнос", "Ставка должна быть > 0"})


class DashboardSectionsTest(unittest.TestCase):
    def test_principal_is_not_coupon_income(self):
        months = [{"coupon": 100, "principal": 0} for _ in range(12)]
        months[0]["principal"] = 50000
        result = invest.iis_cashflow_metrics({"months": months})
        self.assertEqual(result["coupon_total"], 1200)
        self.assertEqual(result["monthly_coupon"], 100)
        self.assertEqual(result["principal_total"], 50000)

    def test_all_iis_sums_without_deduplicating_accounts(self):
        rows = [
            {"idx": 1, "value": 100, "zero": False, "q": {"kind": "bond"},
             "pos": {"account": "tinvest:iis-a", "is_iis": True, "query": "SAME"}},
            {"idx": 2, "value": 200, "zero": False, "q": {"kind": "bond"},
             "pos": {"account": "tinvest:iis-b", "is_iis": True, "query": "SAME"}},
            {"idx": 3, "value": 50, "zero": False, "q": {"kind": "stock"},
             "pos": {"account": "iis", "query": "MANUAL"}},
            {"idx": 4, "value": 900, "zero": False, "q": {"kind": "stock"},
             "pos": {"account": "broker", "query": "MAIN"}},
        ]
        pf = {"tinvest": {
            "selected_account_ids": ["iis-a", "iis-b"],
            "accounts": [
                {"id": "iis-a", "name": "Первый ИИС", "type": "ACCOUNT_TYPE_IIS"},
                {"id": "iis-b", "name": "Второй ИИС", "type": "ACCOUNT_TYPE_IIS"},
            ],
            "cash_by_account": {"iis-a": 10, "iis-b": 20},
        }}
        groups = invest._iis_account_groups(rows, pf)
        self.assertEqual(groups[0]["key"], "all")
        self.assertEqual(len(groups[0]["rows"]), 3)
        self.assertEqual(groups[0]["cash"], 30)
        self.assertEqual([g["label"] for g in groups[1:]],
                         ["Первый ИИС", "Второй ИИС", "Ручной учёт ИИС"])
        self.assertNotEqual(groups[1]["rows"][0], groups[2]["rows"][0])

    def test_iis_table_uses_quote_name_clean_fallback_and_separate_percentage(self):
        row = {
            "idx": 1, "zero": False, "value": 5000, "pnl_rub": -37,
            "pnl_pct": -0.7, "cost_basis": 5000,
            "q": {"kind": "bond", "secid": "SU26238RMFS4", "name": "ОФЗ 26238",
                  "full_price": 1000, "nkd": 10, "ytm": 12.5},
            "pos": {"query": "SU26238RMFS4", "note": "Минфин", "qty": 5,
                    "account": "iis"},
        }
        group = {"key": "manual", "account_key": "iis", "label": "Ручной ИИС",
                 "rows": [row], "cash": 0, "meta": {}}
        pf = {"flows": [], "iis": {"type": 1, "opened": "2020-01-01"}, "tinvest": {}}
        old_db = invest.DB_FILE
        try:
            with tempfile.TemporaryDirectory() as tmp:
                invest.DB_FILE = Path(tmp) / "fixture.db"
                html = invest.build_iis_account_panel(
                    group, pf, datetime.date(2026, 12, 27), {}, {}, [], 365)
        finally:
            invest.DB_FILE = old_db
        self.assertIn("<strong>ОФЗ 26238</strong>", html)
        self.assertIn("SU26238RMFS4 · облигация", html)
        self.assertNotIn("МинфинSU26238RMFS4", html)
        self.assertIn("<strong>4 950 ₽</strong><span>НКД: 50 ₽</span>", html)
        self.assertIn('<strong>−37 ₽</strong><span>−0,7%</span>', html)
        self.assertIn("<tfoot>", html)
        self.assertNotIn('<th class="num">НКД</th>', html)

    def test_hero_sparkline_has_gradient_and_only_one_endpoint(self):
        points = [(f"2026-12-{day:02d}T12:00:00", 100 + day) for day in range(1, 21)]
        html = invest.hero_sparkline_svg(points)
        self.assertIn('class="hero-sparkline"', html)
        self.assertIn('id="hero-sparkline-fill"', html)
        self.assertEqual(html.count("<circle"), 2)
        self.assertEqual(html.count('class="chart-hover-dot"'), 1)
        self.assertIn('class="chart-hover-line"', html)
        self.assertNotIn("max-width", html)
        self.assertIn("01.12.2026", html)
        self.assertIn("20.12.2026", html)

    def test_navigation_and_all_legacy_blocks_render(self):
        old_db = invest.DB_FILE
        try:
            with tempfile.TemporaryDirectory() as tmp:
                invest.DB_FILE = Path(tmp) / "fixture.db"
                conn = invest.init_db()
                before = conn.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
                conn.close()
                pf = copy.deepcopy(invest.PORTFOLIO_TEMPLATE)
                html = invest.build_html_content(
                    datetime.date(2026, 12, 26), 10000, [], 0, 0.3, [], [], [],
                    pf=pf, imoex={}, operations=[], dividends=[], bond_schedules={})
                conn = sqlite3.connect(invest.DB_FILE)
                after = conn.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
                conn.close()
        finally:
            invest.DB_FILE = old_db
        self.assertEqual(after, before)
        for section in ("overview", "portfolio", "iis", "goals", "payments", "history"):
            self.assertIn(f'id="page-{section}"', html)
            self.assertIn(f'href="#{section}"', html)
        for block in ("Портфель vs IMOEX", "Операции", "Профиль и стратегия",
                      "Купоны по облигациям", "Дивиденды и общий пассивный доход",
                      "Облигационная лестница", "Напоминания"):
            self.assertIn(block, html)
        self.assertIn("localStorage.setItem('invest_section'", html)
        self.assertIn("showSection(activeSection, false, false)", html)
        self.assertIn('<aside class="sidebar" id="sidebar"', html)
        self.assertIn('class="nav-link"', html)
        self.assertIn('class="svg-defs"', html)
        self.assertIn("document.body.classList.add('menu-open')", html)
        self.assertIn("--surface-raised: #1b222c", html)
        self.assertIn("max-width: calc(1840px / var(--ui-scale))", html)
        self.assertIn("font-size: 13.5px", html)
        self.assertIn("font-size: 11.5px", html)
        self.assertIn('class="scale-control"', html)
        self.assertIn("const onLeft = px > rect.width * 0.65", html)
        self.assertIn("onLeft ? pointX - tw - gap : pointX + gap", html)
        self.assertIn("font-size: 14.5px", html)
        self.assertIn('class="card goal-card"', html)
        self.assertIn('id="goal-dialog"', html)
        self.assertIn("нет данных о потоках", html)
        self.assertIn('class="model-note"', html)
        self.assertIn("applyUiScale(localStorage.getItem('invest_ui_scale')", html)
        self.assertLess(html.index("Структура портфеля"), html.index("Позиции и результат"))
        self.assertNotIn('class="section-nav"', html)
        self.assertNotIn("https://cdn", html)
        self.assertNotIn("<script src=", html)


if __name__ == "__main__":
    unittest.main()
