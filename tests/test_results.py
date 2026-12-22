"""Tests for the results registry checker (scripts/results.py)."""
import copy
import importlib.util
import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("results", ROOT / "scripts" / "results.py")
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
RESULTS = json.loads((ROOT / "research" / "results.json").read_text())["results"]


class TestRegistry(unittest.TestCase):
    def test_registry_valid(self):
        self.assertEqual(R.validate(RESULTS), [])

    def test_tables_up_to_date(self):
        table = R.render(RESULTS)
        for t in R.TARGETS:
            text = t.read_text()
            self.assertEqual(R.splice(text, table), text, t.name)

    def test_unchecked_lean_declaration_rejected(self):
        bad = copy.deepcopy(RESULTS)
        bad[1]["lean"].append("K0.doesNotExist")
        self.assertTrue(any("not checked in CI" in e for e in R.validate(bad)))

    def test_inconsistent_lean_status_rejected(self):
        bad = copy.deepcopy(RESULTS)
        i = next(k for k, r in enumerate(bad) if not r["lean"])
        bad[i]["lean_note"] = "compiled"
        self.assertTrue(any("no declaration" in e for e in R.validate(bad)))

    def test_paper_table_up_to_date(self):
        text = R.PAPER.read_text()
        i, j = text.index(R.TEX_BEGIN), text.index(R.TEX_END) + len(R.TEX_END)
        self.assertEqual(text[i:j], R.render_tex(RESULTS))

    def test_missing_file_rejected(self):
        bad = copy.deepcopy(RESULTS)
        bad[0]["file"] = "research/nope.md"
        self.assertTrue(any("does not exist" in e for e in R.validate(bad)))

    def test_duplicate_rejected(self):
        bad = copy.deepcopy(RESULTS) + [copy.deepcopy(RESULTS[1])]
        self.assertTrue(any("duplicate" in e for e in R.validate(bad)))


if __name__ == "__main__":
    unittest.main()
