"""Local completion follows published evidence, independently of public dispositions."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_defect_ledger
import build_review as review


class EvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        ledger = build_defect_ledger.build_ledger(include_source_proofs=True)
        cls.items = {item["primary_id"]: item for item in ledger["items"]}
        with patch.object(build_defect_ledger, "build_ledger", return_value=ledger):
            cls.data = review.collect()
        cls.rows = {r["id"]: r for group in cls.data["groups"] for r in group}

    def test_live_ledger_includes_proofs_without_separate_cards(self):
        self.assertEqual({rid for rid, row in self.rows.items() if "evidence" in row}, self.items.keys() | {"361dfe5b9568"})
        for rid, item in self.items.items():
            row = self.rows[rid]
            self.assertEqual({k: row["evidence"][k] for k in ("files", "theorems", "sources")}, dict(
                files=sorted(item["lean_files"]), theorems=sorted(item["lean_theorems"]),
                sources=sorted([s["channel"], s["id"]] for s in item["source_ids"])))
            material = review.evidence_material(row)
            self.assertEqual(row["key"], review.digest(review.canonical(material))[:24])
            parts = {p["id"]: p for p in [material["primary"], *material["other"]]}
            self.assertEqual(parts.keys(), {s["id"] for s in item["source_ids"]})
            for sid, refs in item["_source_proofs"].items():
                part = parts[sid]
                self.assertEqual(part["proof"] or "", refs["lean_file"], sid)
                names = [part["theorem"]] if part["theorem"] else []
                self.assertCountEqual([*names, *part["support"]], refs["lean_theorems"], sid)
        row = next(r for r in self.rows.values() if "evidence" in r and r["evidence"]["theorems"]
                   and not any(s.get("theorems") for s in [r, *r["other"]]))
        for field in ("files", "theorems", "sources"):
            evidence = row["evidence"]
            self.assertTrue(evidence[field])
            self.assertNotEqual(review.question_key(dict(row, evidence={**evidence, field: []})), row["key"])

    def _changed_input(self, path, doc, expected):
        original = Path.read_text
        replacement = json.dumps(doc, ensure_ascii=False)

        def read(file, *args, **kwargs):
            return replacement if file == path else original(file, *args, **kwargs)

        with patch.object(Path, "read_text", read), patch.object(review, "pair_records", return_value=[]):
            data = review.collect()
        rows = {r["id"]: r for group in data["groups"] for r in group if "evidence" in r}
        self.assertEqual(rows.keys(), self.items.keys() | {"361dfe5b9568"})
        self.assertEqual({rid for rid, r in rows.items() if r["key"] != self.rows[rid]["key"]}, expected)
        for rid, row in rows.items():
            previous = self.rows[rid]
            for field in ("status", "claimed", "links"):
                self.assertEqual(row.get(field), previous.get(field), rid)
            self.assertEqual(row["evidence"], previous["evidence"], rid)
            self.assertEqual(review.evidence_material(row) != review.evidence_material(previous), rid in expected, rid)
        return rows

    def test_resolved_z3_references_are_unordered_and_independent_of_the_primary(self):
        path = review.ROOT / "results/national_300_semantic_audit/proof_index_part_a.json"
        doc = json.loads(review.read(path))
        zid, rid = "5ae7d687730c", "454e82e54474"
        entry = next(x for x in doc["z3_unproved_resolved"] if x["z3_finding_id"] == zid)
        names = entry["theorems"]
        secondary = next(x for x in self.rows[rid]["other"] if x["id"] == zid)
        self.assertIsNone(review.source_material(secondary)["theorem"])
        self.assertCountEqual(secondary["support"], names)
        names.reverse()
        self._changed_input(path, doc, set())
        names.remove("CnLaw.Findings.NationalAudit.CivilCommercial.securities_art210_inversion_band")
        changed = self._changed_input(path, doc, {rid})[rid]
        self.assertEqual(changed["theorems"], self.rows[rid]["theorems"])

    def test_confirmed_primary_does_not_inherit_a_shared_theorem_from_its_aliases(self):
        path = review.ROOT / "results/faults.json"
        doc = json.loads(review.read(path))
        rid = "abea91320860"
        entry = next(x for x in doc if x["id"] == rid)
        theorem = entry["lean_decl"]
        self.assertTrue(theorem.endswith(".severance_non_monotone_cliff"))
        entry["lean_decl"] = ""
        changed = self._changed_input(path, doc, {rid})[rid]
        material = review.evidence_material(changed)
        self.assertNotIn(theorem, material["primary"]["support"])
        self.assertIn(theorem, material["theorems"])
        self.assertEqual(changed["status"], "confirmed")
        self.assertFalse(review.available(changed))

    def test_numeric_versions_and_shared_declarations_are_bound_per_source(self):
        scans = review.scan_inputs(review.ROOT, self.data["edition"])
        skeleton = json.loads(review.read(review.ROOT / "reports/national_300_skeleton_index.json"))
        dates = {x["law_id"]: x["effective_date"] for x in skeleton["statutes"]}
        parts = {p["id"]: p for row in self.rows.values() for p in [row, *row.get("other", [])]}
        for finding in scans["admin_regs_z3"]:
            self.assertEqual(parts[finding["id"]]["date"], finding["effective_date"])
        for finding in scans["national_300_z3"]:
            part = parts[finding["id"]]
            self.assertEqual(part["date"], dates[finding["law_id"]])
            self.assertEqual(part["theorems"], [finding["lean_decl"]] if finding["lean_decl"] else [])
        row = self.rows["8674cd574d94"]
        by_id = {part["id"]: part for part in row["other"]}
        first, second = by_id["0299aca4205a"], by_id["ce39d9c0fa3a"]
        self.assertTrue(first["theorems"])
        self.assertEqual(first["theorems"], second["theorems"])
        self.assertIn(first["theorems"][0], row["evidence"]["theorems"])
        # Removing one reference must matter even when the ledger union stays identical.
        changed = dict(row, other=[dict(p, theorems=[]) if p is first else p for p in row["other"]])
        self.assertNotEqual(review.question_key(changed), row["key"])

    def test_mixed_scan_editions_are_rejected(self):
        for folder in ("national_310", "ji_static_audit", "admin_regs", "national_300_z3", "admin_regs_z3"):
            def read(path):
                summary = {"pinned_mirror_commit": "stale" if path.parent.name == folder else "current"}
                return json.dumps(summary if path.name == "summary.json" else dict(summary=summary, findings=[]))

            with patch.object(review, "read", read), self.assertRaisesRegex(ValueError, folder):
                review.scan_inputs(review.ROOT, "current")

    def test_witness_object_order_is_not_a_new_example(self):
        row = self.rows["69e5573bbb0e"]
        self.assertTrue(row["example"].startswith("反例情景："))
        self.assertNotIn('{"', row["example"])
        self.assertNotEqual(review.question_key(dict(row, example="反例情景：不同算例。")), row["key"])

        # Preserve backward-compatible key-order canonicalization for legacy JSON-witness strings.
        witness = {"base_x_fen": 1000000, "threshold_fen": 1000000, "floor_inversion": True}
        rev_witness = dict(reversed(witness.items()))
        legacy_a = dict(row, example="Z3 边界见证：" + json.dumps(witness))
        legacy_b = dict(row, example="Z3 边界见证：" + json.dumps(rev_witness, indent=2))
        key_a = review.question_key(legacy_a)
        self.assertEqual(review.question_key(legacy_b), key_a)
        changed = dict(witness, base_x_fen=witness["base_x_fen"] + 1)
        self.assertNotEqual(review.question_key(dict(row, example="Z3 边界见证：" + json.dumps(changed))), key_a)
        for text in ("{free text", "different scenario"):
            self.assertNotEqual(review.question_key(dict(row, example="Z3 边界见证：" + text)), key_a)

    def test_primary_proof_role_and_unordered_support(self):
        row = self.rows["896a74238945"]
        first, *rest = row["theorems"]
        self.assertGreaterEqual(len(rest), 2)
        for names in (rest, [*rest, first], [first], [], [first, *rest, "New.support"]):
            self.assertNotEqual(review.question_key(dict(row, theorems=names)), row["key"])
        reordered = dict(row, theorems=[first, *reversed(rest), first, *rest], line=0, number=99)
        self.assertEqual(review.question_key(reordered), row["key"])
        self.assertNotEqual(review.question_key(dict(row, date="2008-01-01")), row["key"])

    def test_primary_and_merged_material(self):
        row = self.rows["7656e5a94321"]
        source, *rest = row["other"]
        self.assertTrue(source["theorems"])
        for field in ("date", "proof", "title", "headline", "quote", "example", "objection", "summary"):
            self.assertNotEqual(review.question_key({**row, field: "changed"}), row["key"], field)
            other = [{**source, field: "changed"}, *rest]
            self.assertNotEqual(review.question_key(dict(row, other=other)), row["key"], field)
        for other in (rest, [dict(source, theorems=[]), *rest], [dict(source, id="added"), *row["other"]]):
            self.assertNotEqual(review.question_key(dict(row, other=other)), row["key"])
        self.assertNotEqual(review.question_key(dict(row, aliases=row["aliases"][:-1])), row["key"])
        self.assertNotEqual(review.question_key(dict(row, edition="next")), row["key"])
        moved = dict(source, line=123456, url=source["url"].split("#")[0] + "#L999", number=17, high=True)
        self.assertEqual(review.question_key(dict(row, other=[moved, *rest])), row["key"])
        self.assertEqual(row["status"], "confirmed")
        self.assertFalse(review.available(row))

    def test_primary_and_secondary_source_links(self):
        row = self.rows["7656e5a94321"]
        source = dict(id="z3", url="https://example.org/text#L8", related=["a", "b"])
        for primary in (True, False):
            def key(**changes):
                part = dict(source, **changes)
                candidate = {**row, **part} if primary else dict(row, other=[part])
                return review.question_key(candidate)

            self.assertEqual(key(), key(url="https://example.org/text#L3-L5", related=["b", "a", "a"]))
            self.assertNotEqual(key(), key(url="https://example.org/text#article8"))
            self.assertNotEqual(key(), key(url="https://example.org/new#L8"))
            self.assertNotEqual(key(), key(related=["a"]))

    def test_order_and_navigation_are_not_evidence(self):
        row = next(r for r in self.rows.values() if len(r.get("other", [])) > 1)
        reordered = dict(row, other=row["other"][::-1], aliases=row["aliases"][::-1],
                         evidence={k: v[::-1] for k, v in row["evidence"].items()})
        self.assertEqual(review.question_key(reordered), row["key"])
        sources = [[channel + "_changed", rid] for channel, rid in row["evidence"]["sources"]]
        changed = dict(row, evidence=dict(row["evidence"], sources=sources))
        self.assertNotEqual(review.question_key(changed), row["key"])

    def test_review_requests_but_not_public_status_change_the_key(self):
        row = self.rows["896a74238945"]
        for kind in ("revision", "reopened", "claim", "opinion", "decision"):
            links = [*row.get("links", []), dict(kind=kind, source="issues/1", note="review")]
            changed = dict(row, links=links, status="decision", claimed=True)
            self.assertEqual(review.question_key(changed) != row["key"], kind in {"revision", "reopened"})

    def test_reopening_batch_order_does_not_change_material_or_history(self):
        row = self.rows["7656e5a94321"]
        ids = [row["id"], *row["aliases"]]
        link = dict(kind="reopened", ids=ids, source="issues/1")
        key = review.question_key(dict(row, links=[link]))
        self.assertNotEqual(key, row["key"])
        self.assertEqual(key, review.question_key(dict(row, links=[dict(link, ids=ids[::-1])])))
        self.assertEqual(ids, [row["id"], *row["aliases"]])

    def test_pairs_and_extra_static_questions_keep_their_keys(self):
        fields = ("id", "edition", "title", "headline", "actor", "sides", "quote", "example",
                  "summary", "objection", "other")
        for row in self.rows.values():
            if row["id"] in self.items or row["id"] == "361dfe5b9568":
                continue
            changes = [x for x in row.get("links", []) if x["kind"] in {"revision", "reopened"}]
            old = review.digest(review.canonical([[row.get(k) for k in fields], changes]))[:24]
            self.assertEqual(row["key"], old)
