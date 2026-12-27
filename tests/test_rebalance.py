import copy
import json
import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import invest


class RebalancePlanTest(unittest.TestCase):
    def setUp(self):
        self.bonds = [
            {"secid": "BOND-A", "name": "Облигация А", "issuer": "Эмитент А"},
            {"secid": "BOND-B", "name": "Облигация Б", "issuer": "Эмитент Б"},
        ]
        self.stocks = [
            {"secid": "STOCK-A", "name": "Акция А", "issuer": "Эмитент А"},
            {"secid": "STOCK-B", "name": "Акция Б", "issuer": "Эмитент Б"},
        ]
        self.cache = {
            "BOND-A": self.bond_quote("BOND-A"),
            "BOND-B": self.bond_quote("BOND-B"),
            "STOCK-A": self.stock_quote("STOCK-A", 100, 10),
            "STOCK-B": self.stock_quote("STOCK-B", 50, 10),
            "LQDT": self.stock_quote("LQDT", 100, 1),
        }
        self.universe = [
            mock.patch.object(invest, "BONDS", self.bonds),
            mock.patch.object(invest, "STOCKS", self.stocks),
        ]
        for patcher in self.universe:
            patcher.start()

    def tearDown(self):
        for patcher in reversed(self.universe):
            patcher.stop()

    @staticmethod
    def stock_quote(secid, price, lot):
        return {"kind": "stock", "secid": secid, "name": secid,
                "price": price, "lot": lot}

    @staticmethod
    def bond_quote(secid, ytm=15, price_pct=100, full_price=1000):
        return {"kind": "bond", "secid": secid, "name": secid,
                "ytm": ytm, "price_pct": price_pct, "full_price": full_price,
                "price_rub": full_price, "nkd": 0, "lot": 1}

    def row(self, secid, qty, issuer, account="broker", kind=None):
        q = self.cache[secid]
        kind = kind or q["kind"]
        unit = q["full_price"] if kind == "bond" else q["price"]
        return {
            "idx": 0, "zero": False, "value": unit * qty, "q": q,
            "issuer": issuer, "sector": "финансы",
            "pos": {"query": secid, "qty": qty, "account": account, "note": issuer},
        }

    def calculate(self, amount=10000, rows=None, cash=0, targets=None, **kwargs):
        return invest.build_rebalance_plan(
            amount, list(rows or []), self.cache, cash, fee_pct=kwargs.pop("fee_pct", 0),
            pf=kwargs.pop("pf", {"cushion_target": 0, "max_issuer_weight": 20}),
            targets=targets or {"stock": 40, "bond": 40, "cash": 20}, **kwargs)

    def test_lots_budget_no_sales_and_no_buys_in_overweight_class(self):
        rows = [self.row("STOCK-A", 60, "Эмитент А"),
                self.row("BOND-A", 2, "Эмитент А")]
        result = self.calculate(rows=rows, cash=2000, fee_pct=0.3,
                                targets={"stock": 20, "bond": 40, "cash": 40},
                                cushion_first=False)
        self.assertTrue(result["ok"])
        self.assertTrue(result["purchases"])
        self.assertLessEqual(result["spent_total"], result["available"] + 1e-7)
        self.assertTrue(all(p["qty"] > 0 for p in result["purchases"]))
        self.assertFalse(any(p["class_key"] == "stock" for p in result["purchases"]))
        for purchase in result["purchases"]:
            if purchase["class_key"] == "stock":
                self.assertEqual(purchase["qty"] % purchase["lot"], 0)
            else:
                self.assertEqual(purchase["qty"], int(purchase["qty"]))
        self.assertTrue(all("Перевес" in item["reason"] for item in result["skipped"]
                            if item["secid"] in {"STOCK-A", "STOCK-B"}))

    def test_issuer_limits_include_future_purchases(self):
        rows = [self.row("STOCK-A", 10, "Эмитент А"),
                self.row("BOND-A", 1, "Эмитент А")]
        result = self.calculate(rows=rows, cash=8000, cushion_first=False,
                                targets={"stock": 50, "bond": 40, "cash": 10})
        issuers = {item["secid"]: item["issuer"] for item in self.stocks + self.bonds}
        current = {"Эмитент А": 2000.0}
        for purchase in result["purchases"]:
            issuer = issuers.get(purchase["secid"])
            if issuer:
                current[issuer] = current.get(issuer, 0) + purchase["cost"]
        for issuer, value in current.items():
            self.assertLessEqual(value / result["after_total"], 0.20 + 1e-7, issuer)

    def test_lot_at_19_8_percent_does_not_cross_20_percent_limit(self):
        self.cache["STOCK-A"] = self.stock_quote("STOCK-A", 10, 10)
        rows = [self.row("STOCK-A", 198, "Эмитент А"),
                self.row("BOND-A", 7, "Эмитент А")]
        with mock.patch.object(invest, "STOCKS", self.stocks[:1]):
            result = self.calculate(amount=200, rows=rows, cash=820,
                                    cushion_first=False)
        self.assertFalse(any(p["secid"] == "STOCK-A" for p in result["purchases"]))
        skipped = next(item for item in result["skipped"] if item["secid"] == "STOCK-A")
        self.assertIn("лимит 20%", skipped["reason"])
        self.assertIn("Лот", skipped["reason"])

    def test_bond_thresholds_and_missing_ytm_are_explained(self):
        self.cache["BOND-A"] = self.bond_quote("BOND-A", ytm=13)
        self.cache["BOND-B"] = self.bond_quote("BOND-B", price_pct=102)
        result = self.calculate(rows=[], targets={"stock": 0, "bond": 100, "cash": 0},
                                cushion_first=False)
        reasons = {item["secid"]: item["reason"] for item in result["skipped"]}
        self.assertIn("ниже порога 14%", reasons["BOND-A"])
        self.assertIn("выше лимита 101%", reasons["BOND-B"])

        self.cache["BOND-A"] = self.bond_quote("BOND-A", ytm=None)
        result = self.calculate(rows=[], targets={"stock": 0, "bond": 100, "cash": 0},
                                cushion_first=False)
        reasons = {item["secid"]: item["reason"] for item in result["skipped"]}
        self.assertIn("Нет доходности", reasons["BOND-A"])

    def test_cushion_priority_and_closed_cushion(self):
        rows = [self.row("STOCK-A", 50, "Эмитент А"),
                self.row("BOND-A", 5, "Эмитент А")]
        result = self.calculate(rows=rows, targets={"stock": 50, "bond": 50, "cash": 0},
                                pf={"cushion_target": 10000, "max_issuer_weight": 20})
        cushion = [p for p in result["purchases"] if p["purpose"] == "cushion"]
        self.assertEqual(len(cushion), 1)
        self.assertEqual(cushion[0]["secid"], "LQDT")
        self.assertAlmostEqual(cushion[0]["cost"], 10000)
        self.assertFalse(any(p["class_key"] in {"stock", "bond"}
                             for p in result["purchases"]))

        closed_rows = rows + [self.row("LQDT", 100, "Денежный рынок")]
        closed = self.calculate(rows=closed_rows,
                                targets={"stock": 50, "bond": 50, "cash": 0},
                                pf={"cushion_target": 10000, "max_issuer_weight": 20})
        self.assertFalse(any(p["purpose"] == "cushion" for p in closed["purchases"]))
        self.assertTrue(any(p["class_key"] in {"stock", "bond"}
                            for p in closed["purchases"]))
        self.assertTrue(any("Подушка уже закрыта" in note for note in closed["notes"]))

    def test_iis_positions_do_not_change_weights_or_purchases(self):
        main = [self.row("STOCK-A", 10, "Эмитент А"),
                self.row("BOND-A", 10, "Эмитент А")]
        baseline = self.calculate(rows=main, cash=1000, cushion_first=False)
        with_iis = copy.deepcopy(main)
        with_iis.append(self.row("STOCK-B", 100000, "Огромный ИИС", account="iis"))
        pf = {"cushion_target": 0, "max_issuer_weight": 20,
              "flows": [{"date": "2026-12-01", "amount": 999999999,
                         "account_key": "iis"}]}
        result = self.calculate(rows=with_iis, cash=1000, cushion_first=False, pf=pf)
        self.assertEqual(result, baseline)

    def test_invalid_input_is_safe_and_json_has_no_nan(self):
        cases = [
            {"amount": -1},
            {"targets": {"stock": 50, "bond": 40, "cash": 0}},
            {"targets": {"stock": -10, "bond": 60, "cash": 50}},
            {"amount": float("nan")},
            {"fee_pct": -0.1},
        ]
        for kwargs in cases:
            with self.subTest(kwargs=kwargs):
                result = self.calculate(cushion_first=False, **kwargs)
                self.assertFalse(result["ok"])
                self.assertIn("error", result)
                json.dumps(result, allow_nan=False)
        empty = self.calculate(amount=0, cushion_first=False)
        self.assertTrue(empty["ok"])
        json.dumps(empty, allow_nan=False)
        self.assertEqual(empty["spent_total"], 0)

    def test_skipped_list_never_duplicates_purchases(self):
        rows = [self.row("STOCK-A", 50, "Эмитент А"),
                self.row("BOND-A", 5, "Эмитент А")]
        result = self.calculate(rows=rows, targets={"stock": 50, "bond": 50, "cash": 0},
                                pf={"cushion_target": 10000, "max_issuer_weight": 20})
        purchased = {item["secid"] for item in result["purchases"]}
        skipped = {item["secid"] for item in result["skipped"]}
        self.assertIn("LQDT", purchased)
        self.assertFalse(purchased & skipped)
        self.assertTrue(skipped <= {item["secid"] for item in self.stocks + self.bonds})

    def test_snapshot_schema_and_run_plans_stay_classic(self):
        old_db = invest.DB_FILE
        try:
            with tempfile.TemporaryDirectory() as tmp:
                invest.DB_FILE = Path(tmp) / "fixture.db"
                conn = invest.init_db()
                before = conn.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
                conn.close()
                classic = [("Подушка", "Классический шаг", 123),
                           ("Остаток", "Классический остаток", 0)]
                invest.save_run(1000, 1000, 1000, [], classic)
                self.calculate(cushion_first=False)
                conn = sqlite3.connect(invest.DB_FILE)
                after = conn.execute(
                    "SELECT name, sql FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
                saved_plan = conn.execute(
                    "SELECT step, text, cost FROM run_plans ORDER BY rowid"
                ).fetchall()
                conn.close()
                self.assertEqual(after, before)
                self.assertEqual(saved_plan, classic)
        finally:
            invest.DB_FILE = old_db


if __name__ == "__main__":
    unittest.main()
