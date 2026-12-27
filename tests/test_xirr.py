import copy
import datetime
import json
import math
import re
import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import invest


TODAY = datetime.date(2026, 12, 27)
EXECUTED = "OPERATION_STATE_EXECUTED"
CANCELLED = "OPERATION_STATE_CANCELLED"
CURSOR_METHOD = "tinkoff.public.invest.api.contract.v1.OperationsService/GetOperationsByCursor"


def money(value):
    return {"units": str(value), "nano": 0}


def operation(op_id, op_type, amount, date="2026-06-27T12:00:00Z", state=EXECUTED):
    return {"id": op_id, "type": op_type, "payment": money(amount),
            "date": date, "state": state}


def contour_fixture():
    pf = {
        "cash_rub": 120000,
        "flows": [
            {"date": "2026-06-27", "amount": 50000, "source": "tinvest",
             "id": "main-input", "account_key": "tinvest:broker-1"},
            {"date": "2026-06-27", "amount": 50000, "source": "manual",
             "account_key": "tinvest:broker-1", "note": "Ручной дубль"},
            {"date": "2026-07-10", "amount": 2000, "source": "manual",
             "note": "Старый ручной поток без контура"},
            {"date": "2025-12-27", "amount": 777, "source": "manual",
             "note": "Взнос в день стартового снимка"},
            {"date": "2026-06-27", "amount": 900000, "source": "manual",
             "account_key": "iis", "note": "Деньги ИИС"},
        ],
        "tinvest": {
            "account_id": "broker-1",
            "selected_account_ids": ["broker-1", "iis-1"],
            "accounts": [
                {"id": "broker-1", "name": "Основной", "type": "ACCOUNT_TYPE_BROKER",
                 "openedDate": "2020-01-01T00:00:00Z"},
                {"id": "iis-1", "name": "ИИС", "type": "ACCOUNT_TYPE_IIS",
                 "openedDate": "2020-01-01T00:00:00Z"},
            ],
            "xirr_flow_cache": {
                "broker-1": {"items": [
                    {"id": "main-input", "date": "2026-06-27", "amount": 50000,
                     "source": "tinvest", "account_key": "tinvest:broker-1",
                     "operation_type": "OPERATION_TYPE_INPUT", "category": "external"},
                    {"id": "main-div-ext", "date": "2026-08-01", "amount": -1000,
                     "source": "tinvest", "account_key": "tinvest:broker-1",
                     "operation_type": "OPERATION_TYPE_DIV_EXT", "category": "external",
                     "payout_to_card": True, "note": "Выплата дивидендов на карту"},
                    {"id": "main-coupon", "date": "2026-09-01", "amount": 70,
                     "source": "tinvest", "account_key": "tinvest:broker-1",
                     "operation_type": "OPERATION_TYPE_COUPON",
                     "category": "issuer_payment", "note": "Купон"},
                ]},
                "iis-1": {"items": [
                    {"id": "iis-input", "date": "2026-06-27", "amount": 700000,
                     "source": "tinvest", "account_key": "tinvest:iis-1",
                     "operation_type": "OPERATION_TYPE_INPUT", "category": "external"},
                ]},
            },
        },
    }
    history = [
        ("2024-01-01T12:00:00", 40000),
        ("2025-12-27T12:00:00", 100000),
        ("2026-01-01T12:00:00", 102000),
        ("2026-06-27T12:00:00", 150000),
        ("2026-12-26T12:00:00", 120000),
    ]
    return pf, history


class XirrMathTest(unittest.TestCase):
    def test_control_year_is_ten_percent(self):
        result = invest.compute_xirr([], 100000, "2025-12-27", 110000, TODAY)
        self.assertTrue(result["ok"])
        self.assertAlmostEqual(result["rate"], 0.10, delta=1e-6)
        self.assertEqual(result["profit_rub"], 10000)
        self.assertEqual(result["days"], 365)
        self.assertEqual([flow["cf"] for flow in result["flows_used"]], [-100000, 110000])

    def test_midyear_deposit_is_not_profit(self):
        result = invest.compute_xirr(
            [{"date": datetime.date(2026, 6, 27), "cf": -50000}],
            50000, "2025-12-27", 120000, TODAY)
        self.assertTrue(result["ok"])
        self.assertEqual(result["profit_rub"], 20000)
        self.assertLess(abs(result["npv"]), 0.01)

    def test_withdrawal_has_positive_investor_cashflow_and_zero_npv(self):
        result = invest.compute_xirr(
            [{"date": "2026-06-27", "cf": 30000}],
            100000, "2025-12-27", 80000, TODAY)
        self.assertTrue(result["ok"])
        self.assertEqual(result["profit_rub"], 10000)
        npv = sum(flow["cf"] * math.pow(
            1 + result["rate"],
            -((datetime.date.fromisoformat(flow["date"]) - datetime.date(2025, 12, 27)).days / 365))
            for flow in result["flows_used"])
        self.assertLess(abs(npv), 0.01)
        self.assertEqual(result["flows_used"][1]["cf"], 30000)

    def test_large_withdrawal_is_finite(self):
        result = invest.compute_xirr(
            [{"date": "2026-06-27", "cf": 95000}],
            100000, "2025-12-27", 10000, TODAY)
        self.assertIsInstance(result, dict)
        if result["ok"]:
            self.assertTrue(math.isfinite(result["rate"]))
            self.assertTrue(math.isfinite(result["profit_rub"]))
            self.assertLess(abs(result["npv"]), 0.01)
        else:
            self.assertTrue(result["reason"])
        json.dumps(result, allow_nan=False)

    def test_invalid_and_extreme_inputs_never_raise(self):
        cases = [
            ([], 0, "2026-01-01", 0, "2026-12-27"),
            ([], 100, "2026-01-01", 110, "2026-01-01"),
            ([{"date": "2026-06-01", "cf": -100}], 0, "2026-01-01", 0, "2026-12-27"),
            ([], 100, "2026-01-01", -1, "2026-12-27"),
            ([], -100, "2026-01-01", 100, "2026-12-27"),
            ([{"date": "bad", "cf": -100}], 100, "2026-01-01", 100, "2026-12-27"),
            ([{"date": "2026-01-01", "cf": -100}], 100, "2026-01-01", 200, "2026-12-27"),
            ([{"date": "2026-06-01", "cf": float("nan")}], 100, "2026-01-01", 200, "2026-12-27"),
            ([], 100, "2026-01-01", 0.01, "2026-12-27"),
            ([], 100, "2026-01-01", 1010000, "2026-12-27"),
            ([], 100, "2026-01-01", 1e300, "2026-12-27"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = invest.compute_xirr(*args)
                self.assertIsInstance(result, dict)
                self.assertIsInstance(result["ok"], bool)
                if result["ok"]:
                    self.assertTrue(math.isfinite(result["rate"]))
                    self.assertGreaterEqual(result["rate"], -0.9999)
                else:
                    self.assertTrue(result["reason"])
                json.dumps(result, allow_nan=False)


class XirrSnapshotTest(unittest.TestCase):
    def test_nearest_window_tie_and_later_fallback(self):
        desired = datetime.date(2026, 1, 10)
        history = [("2026-01-03T12:00:00", 103), ("2026-01-17T12:00:00", 117)]
        selected = invest.select_xirr_start(history, desired)
        self.assertEqual(selected["date"], datetime.date(2026, 1, 3))
        later = invest.select_xirr_start([("2026-02-09T12:00:00", 200)], desired)
        self.assertEqual(later["date"], datetime.date(2026, 2, 9))
        self.assertIsNone(invest.select_xirr_start([("2026-02-10T12:00:00", 200)], desired))
        self.assertIsNone(invest.select_xirr_start([("2026-01-02T12:00:00", 100)], desired))
        first = invest.select_xirr_start(history, desired, all_time=True)
        self.assertEqual(first["date"], datetime.date(2026, 1, 3))

    def test_missing_period_does_not_replace_snapshot_with_zero(self):
        data = invest.calculate_xirr_periods(
            {"flows": [], "tinvest": {}}, [("2026-06-01T12:00:00", 100000)],
            110000, TODAY)
        self.assertTrue(data["variants"]["without"]["12m"]["missing_history"])
        self.assertTrue(data["variants"]["without"]["ytd"]["missing_history"])
        self.assertTrue(data["variants"]["without"]["all"]["ok"])
        self.assertNotEqual(data["variants"]["without"]["all"]["start_value"], 0)


class XirrContourFlowTest(unittest.TestCase):
    def test_duplicates_contours_boundary_and_payout_variants(self):
        pf, history = contour_fixture()
        operations = invest.xirr_contour_operations(pf, "broker")
        self.assertEqual(len(operations["external"]), 2)
        self.assertFalse(any(flow.get("account_key") == "tinvest:iis-1"
                             for flow in operations["external"]))
        data = invest.calculate_xirr_periods(pf, history, 120000, TODAY)
        without = data["variants"]["without"]["12m"]
        included = [flow for flow in without["table_flows"] if flow["included"]]
        self.assertEqual([flow["cf"] for flow in included], [-100000, -50000, -2000, 120000])
        self.assertTrue(any(flow["status"] == "duplicate" for flow in without["table_flows"]))
        self.assertTrue(any(flow["status"] == "boundary" for flow in without["table_flows"]))
        self.assertTrue(any(flow["status"] == "payout_off" for flow in without["table_flows"]))
        self.assertEqual(len(without["excluded_payments"]), 1)
        with_payouts = data["variants"]["with"]["12m"]
        self.assertIn(1000, [flow["cf"] for flow in with_payouts["table_flows"] if flow["included"]])
        self.assertEqual(with_payouts["profit_rub"] - without["profit_rub"], 1000)
        iis = invest.xirr_contour_operations(pf, "iis")
        self.assertEqual([flow["amount"] for flow in iis["external"]], [700000])
        self.assertEqual([flow["amount"] for flow in iis["manual"]], [900000])

    def test_all_iis_uses_only_iis_values_and_specific_account_stays_separate(self):
        pf, _ = contour_fixture()
        history = [("2025-12-27T12:00:00", 800000)]
        combined = invest.calculate_xirr_periods(pf, history, 900000, TODAY, "iis")
        flows = combined["variants"]["without"]["12m"]["table_flows"]
        self.assertEqual([flow["cf"] for flow in flows if flow["included"]],
                         [-800000, -700000, -900000, 900000])
        specific = invest.calculate_xirr_periods(
            pf, history, 900000, TODAY, "iis", account_key="tinvest:iis-1")
        specific_flows = specific["variants"]["without"]["12m"]["table_flows"]
        self.assertEqual([flow["cf"] for flow in specific_flows if flow["included"]],
                         [-800000, -700000, 900000])

    def test_short_period_has_visible_warning(self):
        data = invest.calculate_xirr_periods(
            {"flows": [], "tinvest": {}}, [("2026-12-01T12:00:00", 100000)],
            101000, TODAY)
        card = invest.build_xirr_card("xirr-short", data)
        panel = re.search(r'<section[^>]*data-period="all" data-payouts="without"[^>]*>(.*?)</section>',
                          card, re.S).group(1)
        self.assertIn("Период короче 3 месяцев", panel)
        self.assertIn("с первого сохранённого снимка", panel)

    def test_card_marks_duplicates_and_explains_excel_order(self):
        pf, history = contour_fixture()
        data = invest.calculate_xirr_periods(pf, history, 120000, TODAY)
        card = invest.build_xirr_card("xirr-test", data)
        self.assertIn("учтён один раз (совпадает с брокерским)", card)
        self.assertIn("Поток в день стартового снимка не добавляется повторно", card)
        self.assertIn("=ЧИСТВНДОХ(A:A;B:B)", card)
        self.assertIn("Операции выплат эмитента за период", card)
        self.assertIn("data-xirr-payout-toggle", card)
        self.assertNotIn("checked>", card)
        self.assertNotIn("NaN", card)
        self.assertNotIn("Infinity", card)
        self.assertNotIn("None", card)
        js = invest.CLIENT_JS[invest.CLIENT_JS.index("function applyXirrCard"):
                              invest.CLIENT_JS.index("function selectPlanMode")]
        self.assertNotIn("fetch", js)
        self.assertIn("localStorage.setItem('invest_xirr_period'", js)


class FakeXirrApi:
    def __init__(self):
        self.calls = []

    def __call__(self, method, payload, token):
        self.assert_method(method)
        self.calls.append(copy.deepcopy(payload))
        if payload.get("cursor") == "second":
            return {"items": [operation("output", "OPERATION_TYPE_OUTPUT", -3000)]}
        return {
            "items": [
                operation("input", "OPERATION_TYPE_INPUT", 5000),
                operation("cancelled", "OPERATION_TYPE_INPUT", 9000, state=CANCELLED),
                operation("div-ext", "OPERATION_TYPE_DIV_EXT", 100),
                operation("coupon", "OPERATION_TYPE_COUPON", 70),
                operation("dividend", "OPERATION_TYPE_DIVIDEND", 40),
                operation("transfer", "OPERATION_TYPE_DIVIDEND_TRANSFER", 20),
                operation("buy", "OPERATION_TYPE_BUY", -1000),
            ],
            "nextCursor": "second" if payload["from"].startswith("2020-01-01") else "",
        }

    @staticmethod
    def assert_method(method):
        if method != CURSOR_METHOD:
            raise AssertionError(method)


class XirrApiTest(unittest.TestCase):
    def test_full_history_executed_types_cache_and_payout_classification(self):
        pf, _ = contour_fixture()
        pf["tinvest"]["token"] = "fixture-token"
        pf["tinvest"]["xirr_flow_cache"] = {}
        fake = FakeXirrApi()
        with mock.patch.object(invest, "_tinvest_request", side_effect=fake):
            items, warning = invest.tinvest_xirr_flow_history(pf, "broker-1")
            calls_after_first = len(fake.calls)
            cached, _ = invest.tinvest_xirr_flow_history(pf, "broker-1")
        self.assertIsNone(warning)
        self.assertEqual(items, cached)
        self.assertEqual(len(fake.calls), calls_after_first)
        self.assertGreaterEqual(calls_after_first, 7)
        self.assertTrue(any(call.get("cursor") == "second" for call in fake.calls))
        self.assertTrue(all(call["state"] == EXECUTED for call in fake.calls))
        self.assertTrue(all(call["limit"] == 1000 for call in fake.calls))
        self.assertFalse(any(item["id"] in {"cancelled", "buy"} for item in items))
        payout = next(item for item in items if item["id"] == "div-ext")
        self.assertTrue(payout["payout_to_card"])
        self.assertEqual(payout["amount"], -100)
        self.assertEqual({item["id"] for item in items if item["category"] == "issuer_payment"},
                         {"coupon", "dividend", "transfer"})
        self.assertIn("broker-1", pf["tinvest"]["xirr_flow_cache"])

    def test_unknown_opened_date_uses_ten_years(self):
        now = datetime.datetime(2026, 12, 27, tzinfo=datetime.timezone.utc)
        batches = invest._xirr_operation_batches({}, "unknown", now)
        first = datetime.datetime.fromisoformat(batches[0][0])
        self.assertLessEqual(first, now - datetime.timedelta(days=3650))
        self.assertGreaterEqual(len(batches), 10)


class XirrHtmlRoundTripTest(unittest.TestCase):
    def test_html_excel_flows_reproduce_displayed_rate_and_schema_stays_fixed(self):
        pf, history = contour_fixture()
        old_db = invest.DB_FILE
        try:
            with tempfile.TemporaryDirectory() as tmp:
                invest.DB_FILE = Path(tmp) / "fixture.db"
                conn = invest.init_db()
                before = conn.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
                for ts, total in history:
                    cursor = conn.execute(
                        "INSERT INTO runs(ts, amount, total, cash) VALUES(?,?,?,?)",
                        (ts, 0, total, 0))
                    conn.execute(
                        "INSERT INTO run_items VALUES(?,?,?,?,?,?,?,?)",
                        (cursor.lastrowid, "FIXTURE", "Фикстура", 1, total, total,
                         "stock", "broker"))
                conn.commit()
                conn.close()
                page = invest.build_html_content(
                    TODAY, 10000, [], 120000, 0.3, [], [],
                    invest.load_contour_history("broker", pf), pf=pf,
                    imoex={}, operations=[], dividends=[], bond_schedules={})
                conn = sqlite3.connect(invest.DB_FILE)
                after = conn.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
                conn.close()
        finally:
            invest.DB_FILE = old_db
        self.assertEqual(after, before)
        card_pos = page.index('id="xirr-main"')
        card_start = page.rfind("<article", 0, card_pos)
        card = page[card_start:page.index("</article>", card_pos)]
        panel = re.search(
            r'<section class="xirr-period-content" data-xirr-panel data-period="12m" '
            r'data-payouts="without">(.*?)</section>', card, re.S).group(1)
        shown_rate = float(re.search(r'data-xirr-rate="([^"]+)"', panel).group(1))
        flows = [(date, float(cf)) for date, cf in re.findall(
            r'<tr class="xirr-flow-included" data-xirr-flow="included" '
            r'data-date="([^"]+)" data-cf="([^"]+)"', panel)]
        self.assertEqual(flows[0], ("2025-12-27", -100000))
        self.assertEqual(flows[-1], ("2026-12-27", 120000))
        self.assertEqual([cf for _, cf in flows], [-100000, -50000, -2000, 120000])
        self.assertEqual([date for date, _ in flows], sorted(date for date, _ in flows))
        recalculated = invest.compute_xirr(
            [{"date": date, "cf": cf} for date, cf in flows[1:-1]],
            -flows[0][1], flows[0][0], flows[-1][1], flows[-1][0])
        self.assertTrue(recalculated["ok"])
        self.assertAlmostEqual(recalculated["rate"], shown_rate, delta=1e-12)
        self.assertLess(abs(recalculated["npv"]), 0.01)
        self.assertIn(invest.signed_ru(shown_rate * 100, 1) + "%", panel)
        self.assertIn('data-xirr-excluded="true"', panel)


if __name__ == "__main__":
    unittest.main()
