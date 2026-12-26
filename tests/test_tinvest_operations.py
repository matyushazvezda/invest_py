import copy
import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import invest


EXECUTED = "OPERATION_STATE_EXECUTED"
CANCELLED = "OPERATION_STATE_CANCELLED"
PROGRESS = "OPERATION_STATE_PROGRESS"
UNSPECIFIED = "OPERATION_STATE_UNSPECIFIED"
CURSOR_METHOD = "tinkoff.public.invest.api.contract.v1.OperationsService/GetOperationsByCursor"


def money(units, nano=0):
    return {"units": str(units), "nano": nano}


def operation(op_id, op_type, amount, state=EXECUTED, date="2026-12-20T12:00:00Z",
              uid="", legacy=False):
    item = {
        "id": op_id,
        "type": op_type,
        "state": state,
        "date": date,
        "payment": money(amount),
        "quantity": 1 if uid else 0,
        "instrumentUid": uid,
    }
    if legacy:
        item["operationType"] = item.pop("type")
    return item


class FakeTinvest:
    def __init__(self, pages):
        self.pages = {page.get("cursor", ""): page for page in pages}
        self.calls = []

    def __call__(self, method, payload, token):
        if method == CURSOR_METHOD:
            self.calls.append((method, copy.deepcopy(payload)))
            page = self.pages[payload.get("cursor", "")]
            return {"items": copy.deepcopy(page["items"]),
                    "nextCursor": page.get("nextCursor", "")}
        if method.endswith("OperationsService/GetPortfolio"):
            return {"positions": []}
        if method.endswith("OperationsService/GetPositions"):
            return {"money": []}
        raise AssertionError(f"Неожиданный запрос: {method}")


def operation_pages(input_id="input-new", output_id="output-new"):
    return [
        {
            "items": [
                operation("buy-executed", "OPERATION_TYPE_BUY", -2018, uid="share-1"),
                operation("buy-cancelled", "OPERATION_TYPE_BUY", 2018,
                          state=CANCELLED, uid="cancelled-1"),
                operation("buy-cancelled-number", "OPERATION_TYPE_BUY", 2019,
                          state=2, uid="cancelled-2"),
                operation("coupon-progress", "OPERATION_TYPE_COUPON", 700,
                          state=PROGRESS),
            ],
            "nextCursor": "page-2",
        },
        {
            "cursor": "page-2",
            "items": [
                operation(input_id, "OPERATION_TYPE_INPUT", 5000),
                operation("input-cancelled", "OPERATION_TYPE_INPUT", 9000,
                          state=CANCELLED),
                operation("dividend", "OPERATION_TYPE_DIVIDEND", 300, state=1),
                operation("coupon", "OPERATION_TYPE_COUPON", 100, state=1),
                operation("broker-fee", "OPERATION_TYPE_BROKER_FEE", -7),
                operation("service-fee", "OPERATION_TYPE_SERVICE_FEE", -3),
                operation("dividend-tax", "OPERATION_TYPE_DIV_TAX", -39),
                operation(output_id, "OPERATION_TYPE_OUTPUT", -1000),
                operation("unknown-state", "OPERATION_TYPE_INPUT", 50,
                          state=UNSPECIFIED),
                operation("unknown-type", "OPERATION_TYPE_MARGIN_CALL", -10,
                          legacy=True),
                operation("sell", "OPERATION_TYPE_SELL", -500, uid="share-2"),
            ],
            "nextCursor": "",
        },
    ]


def portfolio_fixture():
    return {
        "positions": [],
        "flows": [],
        "tinvest": {"token": "fixture-token", "account_id": "fixture-account"},
    }


class TinvestOperationsTest(unittest.TestCase):
    def test_operations_filter_state_paginate_and_normalize_signs(self):
        fake = FakeTinvest(operation_pages())
        pf = portfolio_fixture()
        with mock.patch.object(invest, "_tinvest_request", side_effect=fake), \
                mock.patch.object(invest, "tinvest_instrument",
                                  return_value={"name": "Тестовая бумага"}) as instrument:
            operations, warning = invest.tinvest_operations(pf, days=90)

        self.assertIsNone(warning)
        self.assertEqual(len(fake.calls), 2)
        self.assertEqual(fake.calls[1][1].get("cursor"), "page-2")
        for _, payload in fake.calls:
            self.assertEqual(payload["limit"], 1000)
            self.assertEqual(payload["state"], EXECUTED)
        self.assertEqual(len(operations), 10)
        by_type = {}
        for op in operations:
            by_type.setdefault(op["type"], []).append(op)
        self.assertEqual(len(by_type["OPERATION_TYPE_BUY"]), 1)
        self.assertEqual(by_type["OPERATION_TYPE_BUY"][0]["amount"], -2018)
        self.assertEqual(by_type["OPERATION_TYPE_SELL"][0]["amount"], 500)
        self.assertEqual(len(by_type["OPERATION_TYPE_INPUT"]), 1)
        self.assertEqual(len(by_type["OPERATION_TYPE_COUPON"]), 1)
        self.assertEqual(by_type["OPERATION_TYPE_COUPON"][0]["amount"], 100)
        self.assertEqual(by_type["OPERATION_TYPE_DIVIDEND"][0]["label"], "Дивиденды")
        self.assertEqual(by_type["OPERATION_TYPE_BROKER_FEE"][0]["label"],
                         "Комиссия брокера")
        self.assertEqual(by_type["OPERATION_TYPE_SERVICE_FEE"][0]["label"],
                         "Комиссия сервиса")
        self.assertEqual(by_type["OPERATION_TYPE_DIV_TAX"][0]["label"],
                         "Налог с дивидендов")
        self.assertEqual(by_type["OPERATION_TYPE_MARGIN_CALL"][0]["label"],
                         "Margin call")
        html = invest.build_deals_card(operations, [])
        self.assertIn("покупки 2 018 ₽", html)
        self.assertIn("комиссии/налоги 49 ₽", html)
        self.assertIn("прочие расходы 10 ₽", html)
        self.assertEqual(instrument.call_count, 2)
        called_uids = {call.args[0] for call in instrument.call_args_list}
        self.assertEqual(called_uids, {"share-1", "share-2"})

    def test_sync_deduplicates_changed_ids_and_cleans_only_tinvest_duplicates(self):
        manual = {"date": "2026-12-20", "amount": 5000,
                  "note": "Ручное пополнение", "source": "manual"}
        old_1 = {"date": "2026-12-20", "amount": 5000,
                 "source": "tinvest", "id": "input-old-1"}
        old_2 = {"date": "2026-12-20", "amount": 5000,
                 "source": "tinvest", "id": "input-old-2"}
        pf = portfolio_fixture()
        pf["flows"] = [copy.deepcopy(manual), old_1, old_2]

        with mock.patch.object(invest, "_tinvest_request",
                               side_effect=FakeTinvest(operation_pages())):
            first = invest.tinvest_sync(pf)
        self.assertEqual(first["flows_added"], 1)
        self.assertEqual(first["flows_duplicates_removed"], 1)
        self.assertIn(manual, pf["flows"])
        tinvest_flows = [f for f in pf["flows"] if f.get("source") == "tinvest"]
        self.assertEqual(len(tinvest_flows), 2)
        self.assertEqual(sum(1 for f in tinvest_flows if f["amount"] == 5000), 1)
        self.assertEqual(sum(1 for f in tinvest_flows if f["amount"] == -1000), 1)

        before = copy.deepcopy(pf["flows"])
        changed_pages = operation_pages(input_id="input-changed",
                                        output_id="output-changed")
        with mock.patch.object(invest, "_tinvest_request",
                               side_effect=FakeTinvest(changed_pages)):
            second = invest.tinvest_sync(pf)
        self.assertEqual(second["flows_added"], 0)
        self.assertEqual(second["flows_duplicates_removed"], 0)
        self.assertEqual(pf["flows"], before)
        self.assertIn(manual, pf["flows"])

    def test_page_limit_returns_warning_instead_of_silent_truncation(self):
        pages = [{"cursor": "" if i == 0 else str(i),
                  "items": [], "nextCursor": str(i + 1)}
                 for i in range(100)]
        fake = FakeTinvest(pages)
        with mock.patch.object(invest, "_tinvest_request", side_effect=fake), \
                mock.patch("builtins.print") as log:
            operations, warning = invest._tinvest_operations_by_cursor(
                "fixture-account", "fixture-token", "2026-01-01", "2026-12-26")
        self.assertEqual(operations, [])
        self.assertEqual(len(fake.calls), 100)
        self.assertIn("100", warning)
        self.assertTrue(log.called)

    def test_ui_labels_signs_and_executed_operations_hint(self):
        operations = [
            {"date": "2026-12-20", "label": "Покупка", "amount": 2018},
            {"date": "2026-12-20", "label": "Продажа", "amount": -500},
            {"date": "2026-12-20", "label": "Комиссия брокера", "amount": -7},
            {"date": "2026-12-20", "label": "Комиссия сервиса", "amount": -3},
            {"date": "2026-12-20", "label": "Налог с дивидендов", "amount": -39},
        ]
        html = invest.build_deals_card(operations, [])
        self.assertIn("<h2>Операции</h2>", html)
        self.assertNotIn("Сделки и операции", html)
        self.assertIn("Показаны только исполненные операции.", html)
        self.assertIn("это не пополнения", html)
        self.assertIn("-2 018 ₽", html)
        self.assertIn("+500 ₽", html)
        self.assertIn("Комиссия брокера", html)
        self.assertIn("Комиссия сервиса", html)
        self.assertIn("Налог с дивидендов", html)

    def test_database_schema_is_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            invest.DB_FILE = Path(tmp) / "fixture.db"
            conn = invest.init_db()
            before = conn.execute(
                "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
            ).fetchall()
            conn.close()
            invest.save_run(1000, 1000, 1000, [], [])
            conn = sqlite3.connect(invest.DB_FILE)
            after = conn.execute(
                "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
            ).fetchall()
            conn.close()
        self.assertEqual(after, before)


if __name__ == "__main__":
    unittest.main()
