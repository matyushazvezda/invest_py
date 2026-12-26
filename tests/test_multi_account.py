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


if __name__ == "__main__":
    unittest.main()
