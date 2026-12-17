"""Unit tests: real project imports/codecs; compiled process results are fixtures.

Run: python -m unittest discover -s scripts/tests -p test_review_bindings.py -v
No test invokes Lake, edits project data, or proves a fixture was compiled.
"""

from __future__ import annotations

from contextlib import contextmanager, redirect_stderr, redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import review_bindings as rb


HEAD = "d" * 40


def source(article):
    return {
        "registration": "registered", "law": "fixture-law", "title": "",
        "edition": "fixture-edition", "article": article, "suffix": 0,
        "paragraph": " 第一款\r\n保留 ",
        "quotation": f' 原文{article}：“引号” \\ 路径\r\n第二行\t e\u0301 ≠ é ',
    }


def discovered(name="Fixture.Models.binding", module="Fixture.Modules.Z"):
    return {
        "module": module, "declaration": name, "kind": "scope", **source(1),
        "reading": "declared", "models": ["Fixture.modelZ", "Fixture.modelA"],
        "modelTypes": ["Fixture.TypeZ", "Fixture.TypeA"],
        "supporting": [{**source(3), "module": module}, {**source(2), "module": module}],
        "directModel": True, "enumerationMappings": ["not projected"],
        "enumerationProjections": ["not projected"],
    }


def edition_family():
    return {
        "module": "Fixture.Modules.Editions", "declaration": "Fixture.Editions.family",
        "kind": "edition_family", "names": [
            {"law": "fixture-law", "edition": "older", "title": " 原题名\r\n版本一 "},
            {"law": "fixture-law", "edition": "newer", "title": "版本二"},
        ],
    }


def historical_projection():
    return {
        "module": "Fixture.Modules.History", "declaration": "Fixture.History.projection",
        "kind": "historical_projection", "sources": [source("91.03"), source(0)],
    }


def reading():
    return {
        "methods": ["Method.Z", "Method.A", "Method.Z"],
        "conclusion": " 解释甲\r\n原样保留\u0085\u2028\u2029 ", "scopeNote": " 范围甲 ",
        "assumptions": ["假设乙", "假设甲", "假设乙"],
        "externalFacts": ["事实乙", "事实甲"],
        "supports": [
            {"role": "Role.ForThree", "scopeNote": "来源三的范围"},
            {"role": "Role.ForTwo", "scopeNote": "来源二的范围"},
        ],
    }


def assembled(raw=None, detail=None):
    raw = deepcopy(discovered() if raw is None else raw)
    detail = deepcopy(reading() if detail is None else detail)
    result = {k: raw[k] for k in rb.BINDING_FIELDS}
    result["supporting"] = [{k: s[k] for k in rb.SOURCE_FIELDS} for s in raw["supporting"]]
    detail["supports"] = [
        {**support, "source": deepcopy(src)}
        for src, support in zip(result["supporting"], detail["supports"], strict=True)
    ]
    result["readingDetail"] = detail
    return result


def protocol(raw=None, detail=None):
    raw = discovered() if raw is None else raw
    return rb.PREFIX + json.dumps({
        "declaration": raw["declaration"], "readingDetail": reading() if detail is None else detail,
    }, ensure_ascii=False) + "\n"


def resign(document):
    document = deepcopy(document)
    document.pop("sha256", None)
    document["sha256"] = rb.build_review.digest(rb.build_review.canonical(document))
    return json.dumps(document, ensure_ascii=False)


class BindingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Obtain the real old-format shape without Lean. Declaration summaries
        # below are explicitly synthetic, not evidence from a real compiler.
        impact = rb.review_impact.snapshot(rb.build_review.collect(), HEAD, lean=False)
        impact["questions"] = dict(list(impact["questions"].items())[:1])
        roots = {name for q in impact["questions"].values() for name in rb.review_impact.roots(q)}
        impact["declarations"] = {
            name: {"type": rb.build_review.digest("fixture type"), "value": None, "deps": []}
            for name in sorted(roots)
        }
        cls.impact = rb.review_impact.decode(rb.review_impact.encode(impact))

    def setUp(self):
        self.out, self.err = io.StringIO(), io.StringIO()
        self.stdout = redirect_stdout(self.out)
        self.stderr = redirect_stderr(self.err)
        self.stdout.__enter__()
        self.stderr.__enter__()
        self.addCleanup(self.stdout.__exit__, None, None, None)
        self.addCleanup(self.stderr.__exit__, None, None, None)

    def test_roundtrip_validates_impact_and_keeps_text(self):
        original = assembled()
        encoded = rb.encode(self.impact, [original])
        impact, rows = rb.decode(encoded)
        self.assertEqual(impact, self.impact)
        self.assertEqual(rows[0]["quotation"], original["quotation"])
        self.assertEqual(rows[0]["paragraph"], original["paragraph"])
        self.assertEqual(rows[0]["readingDetail"]["conclusion"], original["readingDetail"]["conclusion"])
        self.assertIn("解释甲", encoded)
        self.assertNotIn("\r", encoded)
        self.assertTrue(encoded.endswith("\n"))
        self.assertIn("independent Norm verification remain unverified", json.loads(encoded)["notice"])

    def test_projects_only_shared_fields_without_mutation_or_early_source_sort(self):
        raw = discovered()
        original = deepcopy(raw)
        projected = rb._bindings([raw], discovered=True)[0]
        self.assertEqual(raw, original)
        self.assertNotIn("directModel", projected)
        self.assertNotIn("enumerationMappings", projected)
        self.assertNotIn("enumerationProjections", projected)
        self.assertNotIn("module", projected["supporting"][0])
        self.assertEqual([s["article"] for s in projected["supporting"]], [3, 2])
        self.assertNotIn("readingDetail", projected)

    def test_auxiliary_entities_preserve_kind_complete_fields_order_and_duplicates(self):
        for raw, field in ((edition_family(), "names"), (historical_projection(), "sources")):
            raw[field].append(deepcopy(raw[field][0]))
            original = deepcopy(raw)
            with self.subTest(kind=raw["kind"]):
                self.assertEqual(rb._bindings([raw], discovered=True), [original])
                encoded = rb.encode(self.impact, [raw])
                decoded = rb.decode(encoded)[1][0]
                self.assertEqual(decoded, original)
                self.assertEqual(set(decoded), {"module", "declaration", "kind", field})
                self.assertNotIn("readingDetail", decoded)
                self.assertEqual(raw, original)
                reordered = deepcopy(raw)
                reordered[field][0], reordered[field][1] = reordered[field][1], reordered[field][0]
                self.assertNotEqual(encoded, rb.encode(self.impact, [reordered]))

    def test_auxiliary_schema_is_strict_for_discovery_and_stored_evidence(self):
        invalid = []
        for factory, field in ((edition_family, "names"), (historical_projection, "sources")):
            original = factory()
            for key in original:
                row = deepcopy(original)
                del row[key]
                invalid.append(row)
            for value in (None, {}, "not a list", [None], [{}]):
                invalid.append({**original, field: value})
            invalid.append({**original, "reading": "declared"})
            for key in original[field][0]:
                row = deepcopy(original)
                del row[field][0][key]
                invalid.append(row)
            row = deepcopy(original)
            row[field][0]["unknown"] = "must not disappear"
            invalid.append(row)
        for key in ("law", "edition", "title"):
            row = edition_family()
            row["names"][0][key] = None
            invalid.append(row)
        for article, suffix in ((True, 0), ("1", 0), (0, 1), ("91.03", 1), ("91.03", False)):
            row = historical_projection()
            row["sources"][0].update(article=article, suffix=suffix)
            invalid.append(row)
        baseline = json.loads(rb.encode(self.impact, [assembled()]))
        for index, row in enumerate(invalid):
            with self.subTest(case=index), self.assertRaises(ValueError):
                rb._bindings([row], discovered=True)
            document = deepcopy(baseline)
            document["bindings"] = [row]
            with self.subTest(stored_case=index), self.assertRaises(ValueError):
                rb.decode(resign(document))

    def test_auxiliary_records_cannot_hide_unknown_or_duplicate_entities(self):
        for kind in ("versioned_lineage", "source", "model", "unknown"):
            row = {**edition_family(), "kind": kind}
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "invalid kind"):
                rb._bindings([row], discovered=True)
        row = edition_family()
        row["declaration"] = discovered()["declaration"]
        with self.assertRaisesRegex(ValueError, "duplicate declaration"):
            rb._bindings([discovered(), row], discovered=True)
        with self.assertRaises(ValueError):
            rb._bindings([{**edition_family(), "kind": "value"}], discovered=True)

    def test_mixed_entities_extract_readings_only_for_models(self):
        raw = [edition_family(), discovered(), historical_projection()]
        rows = rb._bindings(raw, discovered=True)
        with patch.object(rb, "_run", side_effect=["", protocol()]) as run:
            assembled_rows = rb._readings(rows)
        code = run.call_args.kwargs["input"]
        self.assertEqual(code.count("#eval "), 1)
        self.assertNotIn("Fixture.Editions.family", code)
        self.assertNotIn("Fixture.History.projection", code)
        encoded = rb.encode(self.impact, assembled_rows)
        self.assertEqual(encoded, rb.encode(self.impact, list(reversed(assembled_rows))))
        by_kind = {r["kind"]: r for r in rb.decode(encoded)[1]}
        self.assertEqual(by_kind["edition_family"], edition_family())
        self.assertEqual(by_kind["historical_projection"], historical_projection())
        self.assertIn("readingDetail", by_kind["scope"])
        with patch.object(rb, "_run", side_effect=["", protocol() + protocol(edition_family())]):
            with self.assertRaisesRegex(ValueError, "unexpected or duplicate"):
                rb._readings(rows)

    def test_auxiliary_only_input_is_preserved_without_fabricated_readings(self):
        rows = rb._bindings([edition_family(), historical_projection()], discovered=True)
        with patch.object(rb, "_run") as run:
            self.assertEqual(rb._readings(rows), rows)
            run.assert_not_called()
        self.assertEqual(rb.decode(rb.encode(self.impact, rows))[1], rows)

    def test_coverage_is_recomputed_and_exposes_non_model_and_missing_anchors(self):
        rows = [assembled(), edition_family(), historical_projection()]
        impact, decoded = rb.decode(rb.encode(self.impact, rows))
        report = rb.coverage(impact, decoded)
        self.assertEqual(report["kinds"], {"scope": 1, "value": 0, "edition_family": 1, "historical_projection": 1})
        self.assertEqual(report["without_reading_detail"], [
            {"declaration": "Fixture.Editions.family", "kind": "edition_family"},
            {"declaration": "Fixture.History.projection", "kind": "historical_projection"},
        ])
        self.assertEqual(report["unresolved_anchors"], [
            "Fixture.Editions.family", "Fixture.History.projection", "Fixture.Models.binding",
            "Fixture.modelA", "Fixture.modelZ",
        ])
        self.assertEqual(report["independent_norm"], "unverified")
        self.assertEqual(report, rb.coverage(impact, list(reversed(decoded))))
        # A present anchor is not an independent Norm or Reading verification.
        impact["declarations"]["Fixture.Editions.family"] = {"type": "a" * 64, "value": None, "deps": []}
        present = rb.coverage(impact, decoded)
        self.assertNotIn("Fixture.Editions.family", present["unresolved_anchors"])
        self.assertEqual(present["without_reading_detail"], report["without_reading_detail"])
        self.assertEqual(present["independent_norm"], "unverified")

    def test_set_order_is_reproducible_without_losing_duplicates(self):
        rows = [assembled(), assembled(discovered("Fixture.Models.other", "Fixture.Modules.A"))]
        rows[0]["models"].append("Fixture.modelZ")
        alternate = deepcopy(rows[::-1])
        for row in alternate:
            for key in ("models", "modelTypes", "supporting"):
                row[key].reverse()
            row["readingDetail"]["supports"].reverse()
        self.assertEqual(rb.encode(self.impact, rows), rb.encode(self.impact, alternate))
        decoded = rb.decode(rb.encode(self.impact, rows))[1]
        self.assertEqual(decoded[0]["models"].count("Fixture.modelZ"), 2)

    def test_registered_empty_and_null_title_and_pending_title(self):
        for title in ("", None):
            row = assembled()
            row["title"] = title
            self.assertEqual(rb.decode(rb.encode(self.impact, [row]))[1][0]["title"], title)
        for title in ("", None, "  "):
            row = assembled()
            row.update(registration="pending", title=title)
            with self.subTest(title=title), self.assertRaises(ValueError):
                rb.encode(self.impact, [row])

    def test_body_numbered_and_dotted_sources_roundtrip_without_coercion(self):
        for article, suffix in ((0, 0), (1, 0), (17, 1), ("91.03", 0), ("91.3", 0), ("91.003", 0)):
            with self.subTest(article=article, suffix=suffix):
                raw = discovered()
                raw.update(article=article, suffix=suffix)
                raw["supporting"][0].update(article=article, suffix=suffix)
                original = deepcopy(raw)
                projected = rb._bindings([raw], discovered=True)[0]
                row = rb.decode(rb.encode(self.impact, [assembled(raw)]))[1][0]
                paired = next(s["source"] for s in row["readingDetail"]["supports"]
                              if s["role"] == "Role.ForThree")
                for actual in (projected, projected["supporting"][0], row, paired):
                    self.assertIs(type(actual["article"]), type(article))
                    self.assertEqual((actual["article"], actual["suffix"]), (article, suffix))
                self.assertEqual(raw, original)
                self.assertEqual(row["quotation"], original["quotation"])

    def test_dotted_leading_zero_and_inserted_suffix_remain_distinct(self):
        raw, detail = discovered(), reading()
        identities = (("91.03", 0), ("91.3", 0), (91, 3))
        raw["supporting"] = [{**source(a), "suffix": s} for a, s in identities]
        detail["supports"] = [{"role": f"Role.Source{i}", "scopeNote": f"scope {i}"} for i in range(3)]
        before = rb.encode(self.impact, [assembled(raw, detail)])
        paired = rb.decode(before)[1][0]["readingDetail"]["supports"]
        self.assertEqual({(s["source"]["article"], s["source"]["suffix"]): s["role"] for s in paired},
                         {identity: f"Role.Source{i}" for i, identity in enumerate(identities)})
        raw["supporting"].reverse()
        detail["supports"].reverse()
        self.assertEqual(before, rb.encode(self.impact, [assembled(raw, detail)]))

    def test_invalid_article_or_suffix_is_rejected_at_every_source_position(self):
        invalid = [
            (a, 0) for a in (True, False, -1, 0.0, 1.0, 91.03, None, [], {}, "0", "1", "91",
                            "91_3", "", "91.", ".03", "91..03", "91.3.1", "-91.03",
                            "+91.03", " 91.03", "91.03 ", "91.03\n", "９１.03", "91.٣")
        ] + [(0, 1), ("91.03", 1)] + [
            (a, s) for a in (0, 17, "91.03") for s in (True, False, -1, 0.0, 1.0, "0", "1", None)
        ]
        baseline = json.loads(rb.encode(self.impact, [assembled()]))
        for article, suffix in invalid:
            for position in ("primary", "supporting", "readingDetail"):
                with self.subTest(article=article, suffix=suffix, position=position):
                    document = deepcopy(baseline)
                    row = document["bindings"][0]
                    target = (row if position == "primary" else row["supporting"][0]
                              if position == "supporting" else row["readingDetail"]["supports"][0]["source"])
                    target.update(article=article, suffix=suffix)
                    # A recomputed envelope must not bypass the source schema.
                    with self.assertRaisesRegex(ValueError, "source:"):
                        rb.decode(resign(document))
                    if position != "readingDetail":
                        raw = discovered()
                        target = raw if position == "primary" else raw["supporting"][0]
                        target.update(article=article, suffix=suffix)
                        with self.assertRaisesRegex(ValueError, "source:"):
                            rb._bindings([raw], discovered=True)

    def test_same_status_different_interpretation_is_visible(self):
        before = assembled()
        changes = {
            "methods": ["Method.New"], "conclusion": "解释乙",
            "scopeNote": "范围乙", "assumptions": ["新假设"],
            "externalFacts": ["新外部事实"],
        }
        baseline = rb.encode(self.impact, [before])
        for field, value in changes.items():
            after = deepcopy(before)
            after["readingDetail"][field] = value
            with self.subTest(field=field):
                new_text = rb.encode(self.impact, [after])
                old_impact, old_rows = rb.decode(baseline)
                new_impact, new_rows = rb.decode(new_text)
                self.assertEqual(old_impact, new_impact)
                self.assertEqual(old_rows[0]["reading"], new_rows[0]["reading"])
                self.assertNotEqual(old_rows[0]["readingDetail"], new_rows[0]["readingDetail"])
                self.assertNotEqual(baseline, new_text)
        for field in ("role", "scopeNote"):
            after = deepcopy(before)
            after["readingDetail"]["supports"][0][field] = "changed"
            self.assertNotEqual(baseline, rb.encode(self.impact, [after]))

    def test_interpretation_lists_keep_order_and_repetition(self):
        before = assembled()
        for field in ("methods", "assumptions", "externalFacts"):
            decoded = rb.decode(rb.encode(self.impact, [before]))[1][0]
            self.assertEqual(decoded["readingDetail"][field], before["readingDetail"][field])
            after = deepcopy(before)
            after["readingDetail"][field] = after["readingDetail"][field][1:] + after["readingDetail"][field][:1]
            self.assertNotEqual(rb.encode(self.impact, [before]), rb.encode(self.impact, [after]))

    def test_same_source_with_distinct_roles_is_not_collapsed(self):
        raw = discovered()
        raw["supporting"][1] = deepcopy(raw["supporting"][0])
        row = rb.decode(rb.encode(self.impact, [assembled(raw)]))[1][0]
        self.assertEqual(len(row["supporting"]), 2)
        self.assertEqual(len(row["readingDetail"]["supports"]), 2)
        self.assertEqual({s["role"] for s in row["readingDetail"]["supports"]}, {"Role.ForThree", "Role.ForTwo"})

    def test_missing_fields_are_rejected(self):
        for field in (*rb.BINDING_FIELDS, "readingDetail"):
            row = assembled()
            del row[field]
            with self.subTest(field=field), self.assertRaises(ValueError):
                rb.encode(self.impact, [row])
        for field in rb.SOURCE_FIELDS:
            raw = discovered()
            del raw["supporting"][0][field]
            with self.subTest(source_field=field), self.assertRaises(ValueError):
                rb._bindings([raw], discovered=True)
        for field in rb.READING_FIELDS:
            row = assembled()
            del row["readingDetail"][field]
            with self.subTest(reading_field=field), self.assertRaises(ValueError):
                rb.encode(self.impact, [row])

    def test_invalid_shapes_types_and_enums(self):
        bad = {
            "module": [None, ""], "declaration": [None, "  "], "kind": ["theorem", []],
            "registration": ["verified", {}], "article": [True, -1, 1.0, "1"],
            "suffix": [False, -1, 0.0], "edition": [None, 2021], "quotation": [None],
            "paragraph": [[]], "reading": ["passed", None], "title": [123],
            "models": [None, "name", [1]], "modelTypes": [{}], "supporting": [None, {}],
        }
        for field, values in bad.items():
            for value in values:
                row = assembled()
                row[field] = value
                with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                    rb.encode(self.impact, [row])
        for field, value in (("methods", [1]), ("conclusion", None), ("scopeNote", 1),
                             ("assumptions", "text"), ("externalFacts", {}), ("supports", None)):
            row = assembled()
            row["readingDetail"][field] = value
            with self.subTest(detail=field), self.assertRaises(ValueError):
                rb.encode(self.impact, [row])

    def test_discovery_must_be_nonempty_list_and_declarations_unique(self):
        for value in ([], {}, None, "", iter([discovered()])):
            with self.subTest(value=type(value).__name__), self.assertRaises(ValueError):
                rb._bindings(value, discovered=True)
        raw = discovered()
        with self.assertRaisesRegex(ValueError, "duplicate declaration"):
            rb._bindings([raw, deepcopy(raw)], discovered=True)
        with self.assertRaises(ValueError):
            rb.encode(self.impact, [assembled(), assembled()])

    def test_unlinked_binding_and_missing_reading_status_remain_visible(self):
        row = assembled()
        self.assertNotIn(row["declaration"], self.impact["declarations"])
        for status in ("declared", "incomplete", "missing"):
            row["reading"] = status
            decoded = rb.decode(rb.encode(self.impact, [row]))[1][0]
            self.assertEqual(decoded["reading"], status)
            self.assertIn("readingDetail", decoded)

    def test_compiled_snapshot_is_required(self):
        impact = deepcopy(self.impact)
        impact["declarations"] = None
        with self.assertRaises(ValueError):
            rb.encode(impact, [assembled()])
        document = json.loads(rb.encode(self.impact, [assembled()]))
        document["impact"] = impact
        with self.assertRaises(ValueError):
            rb.decode(resign(document))

    def test_outer_checksum_covers_binding_and_interpretation(self):
        document = json.loads(rb.encode(self.impact, [assembled()]))
        for field in ("quotation", "readingDetail"):
            changed = deepcopy(document)
            if field == "quotation":
                changed["bindings"][0][field] += "篡改"
            else:
                changed["bindings"][0][field]["conclusion"] += "篡改"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "checksum"):
                rb.decode(json.dumps(changed))

    def test_impact_integrity_and_structure_are_both_checked(self):
        document = json.loads(rb.encode(self.impact, [assembled()]))
        document["impact"]["head"] = "e" * 40
        with self.assertRaisesRegex(ValueError, "checksum"):
            rb.decode(json.dumps(document))
        document["impact"]["questions"] = {}
        with self.assertRaises(ValueError):
            rb.decode(resign(document))

    def test_json_duplicate_keys_nonfinite_and_envelope_errors(self):
        text = rb.encode(self.impact, [assembled()])
        for bad in ('{"format":"duplicate",' + text[1:], text.replace('"article": 1', '"article": NaN', 1)):
            with self.subTest(text=bad[:40]), self.assertRaises(ValueError):
                rb.decode(bad)
        for field in ("notice", "format", "sha256"):
            document = json.loads(text)
            document[field] = "wrong"
            with self.subTest(field=field), self.assertRaises(ValueError):
                rb.decode(json.dumps(document))
        document = json.loads(text)
        document["bindings"][0]["unknown"] = "not allowed in stored projection"
        with self.assertRaises(ValueError):
            rb.decode(resign(document))

    def test_support_source_count_and_identity_are_checked(self):
        row = assembled()
        row["readingDetail"]["supports"].pop()
        with self.assertRaisesRegex(ValueError, "count mismatch"):
            rb.encode(self.impact, [row])
        row = assembled()
        row["readingDetail"]["supports"][0]["source"]["quotation"] += "other"
        with self.assertRaisesRegex(ValueError, "multiset mismatch"):
            rb.encode(self.impact, [row])

    def test_module_private_binding_keeps_its_compiled_identity(self):
        module = "Fixture.Modules.Z"
        name = f"_private.{module}.0.Fixture.Models.binding"
        raw = discovered(name, module)
        with patch.object(rb, "_run", side_effect=["", protocol(raw)]) as run:
            result = rb._readings(rb._bindings([raw], discovered=True))
        code = run.call_args_list[1].kwargs["input"]
        self.assertIn(f'emit "{name}" (bindingPrivate% "{module}" "Fixture.Models.binding")', code)
        self.assertEqual(result[0]["declaration"], name)
        for bad in (name.replace(module, "Other.Module"), name.replace(".0.", ".1."),
                    name.replace(".0.", "."), name + '"', name + "\n#check True"):
            with self.subTest(bad=bad), patch.object(rb, "_run") as run:
                with self.assertRaises(ValueError):
                    rb._readings(rb._bindings([discovered(bad, module)], discovered=True))
                run.assert_not_called()

    def test_readings_uses_validated_names_and_pure_declaration_calls(self):
        raw = discovered()
        rows = rb._bindings([raw], discovered=True)
        module_token = rb.nv.lean_name(raw["module"])
        declaration_token = rb.nv.lean_name(raw["declaration"])
        with patch.object(rb.nv, "lean_name", wraps=rb.nv.lean_name) as validator, \
             patch.object(rb, "_run", side_effect=["build diagnostic", protocol(raw)]) as run:
            result = rb._readings(rows)
        self.assertEqual(run.call_args_list[0].args[0], ["lake", "build", "CnLawNormVerify.ReviewReadings"])
        self.assertEqual(run.call_args_list[1].args[0], ["lake", "env", "lean", "--stdin"])
        code = run.call_args_list[1].kwargs["input"]
        self.assertIn(f"import {module_token}\n", code)
        self.assertIn(f'emit "Fixture.Models.binding" (_root_.{declaration_token})', code)
        self.assertNotIn(raw["quotation"], code)
        self.assertNotIn("#check", code)
        self.assertEqual(validator.call_count, 2)
        roles = {s["source"]["article"]: s["role"] for s in result[0]["readingDetail"]["supports"]}
        self.assertEqual(roles, {3: "Role.ForThree", 2: "Role.ForTwo"})

    def test_reverse_sources_and_roles_together_produces_same_evidence(self):
        raw, detail = discovered(), reading()
        with patch.object(rb, "_run", side_effect=["", protocol(raw, detail)]):
            first = rb._readings(rb._bindings([raw], discovered=True))
        raw["supporting"].reverse()
        detail["supports"].reverse()
        with patch.object(rb, "_run", side_effect=["", protocol(raw, detail)]):
            second = rb._readings(rb._bindings([raw], discovered=True))
        self.assertEqual(rb.encode(self.impact, first), rb.encode(self.impact, second))

    def test_validator_rejection_prevents_lake(self):
        native_validator = rb.nv.lean_name
        for field in ("module", "declaration"):
            row = discovered()
            row[field] = 'Bad\n#eval IO.println "injected"'

            def reject(name):
                if name == row[field]:
                    raise ValueError("simulated upstream name rejection")
                return native_validator(name)

            with self.subTest(field=field), patch.object(rb.nv, "lean_name", side_effect=reject), \
                 patch.object(rb, "_run") as run:
                with self.assertRaisesRegex(ValueError, "upstream name rejection"):
                    rb._readings(rb._bindings([row], discovered=True))
                run.assert_not_called()
        for invalid in (None, False, ""):
            with patch.object(rb.nv, "lean_name", return_value=invalid), patch.object(rb, "_run") as run:
                with self.assertRaises(ValueError):
                    rb._readings(rb._bindings([discovered()], discovered=True))
                run.assert_not_called()

    def test_name_renderer_is_used_without_changing_protocol_identity(self):
        def render(name):
            return ".".join(f"«{part}»" for part in name.split("."))

        with patch.object(rb.nv, "lean_name", side_effect=render), \
             patch.object(rb, "_run", side_effect=["", protocol()]) as run:
            rows = rb._readings(rb._bindings([discovered()], discovered=True))
        code = run.call_args.kwargs["input"]
        self.assertIn("import «Fixture».«Modules».«Z»", code)
        self.assertIn('emit "Fixture.Models.binding" (_root_.«Fixture».«Models».«binding»)', code)
        self.assertEqual(rows[0]["declaration"], "Fixture.Models.binding")

    def test_incomplete_duplicate_unknown_or_invalid_lean_output_fails(self):
        missing_support = reading()
        missing_support["supports"].pop()
        extra_field = reading()
        extra_field["guess"] = "not allowed"
        duplicate_key = protocol().replace('"declaration":', '"declaration":"duplicate","declaration":', 1)
        outputs = (
            "", "a diagnostic only\n", protocol() + protocol(),
            protocol(discovered("Fixture.unknown")), rb.PREFIX + "{bad json}\n",
            duplicate_key, protocol(detail=missing_support), protocol(detail=extra_field),
        )
        for output in outputs:
            with self.subTest(output=output[:70]), patch.object(rb, "_run", side_effect=["", output]):
                with self.assertRaises(ValueError):
                    rb._readings(rb._bindings([discovered()], discovered=True))

    def test_nonzero_process_with_complete_output_is_still_failure(self):
        failure = subprocess.CalledProcessError(1, ["lake"], output=protocol(), stderr="compile failure")
        with patch.object(rb, "_run", side_effect=["", failure]):
            with self.assertRaises(subprocess.CalledProcessError):
                rb._readings(rb._bindings([discovered()], discovered=True))

    def test_multi_binding_extraction_imports_sorted_unique_modules(self):
        raw = [discovered("Fixture.z", "Fixture.Modules.Z"), discovered("Fixture.a", "Fixture.Modules.A"),
               discovered("Fixture.b", "Fixture.Modules.A")]
        with patch.object(rb, "_run", side_effect=["", "".join(protocol(r) for r in raw)]) as run:
            result = rb._readings(rb._bindings(raw, discovered=True))
        code = run.call_args.kwargs["input"]
        import_a = "import " + rb.nv.lean_name("Fixture.Modules.A")
        import_z = "import " + rb.nv.lean_name("Fixture.Modules.Z")
        self.assertLess(code.index(import_a), code.index(import_z))
        self.assertEqual(code.count(import_a), 1)
        self.assertEqual(len(result), 3)

    def test_subprocess_arguments_and_git_local_inputs(self):
        completed = subprocess.CompletedProcess(["git"], 0, "output", "visible diagnostic\n")
        with patch.object(rb.subprocess, "run", return_value=completed) as run:
            self.assertEqual(rb._run(["git", "rev-parse", "HEAD"]), "output")
        self.assertEqual(run.call_args.kwargs["cwd"], rb.ROOT)
        self.assertTrue(run.call_args.kwargs["check"])
        self.assertNotIn("shell", run.call_args.kwargs)
        self.assertIn("visible diagnostic", self.err.getvalue())
        with patch.object(rb, "_run", side_effect=[HEAD + "\n", " M scripts/example.py\n"]) as run:
            self.assertEqual(rb._git_state(), (HEAD, " M scripts/example.py\n"))
        self.assertEqual([c.args[0] for c in run.call_args_list], [
            ["git", "rev-parse", "HEAD"], ["git", "status", "--porcelain"],
        ])

    @contextmanager
    def capture_fixture(self, *, status="", after=None):
        with tempfile.TemporaryDirectory() as directory:
            registrations = Path(directory) / "registrations.json"
            registrations.write_text('{"fixture":"registrations"}', encoding="utf-8")
            raw = [discovered("Fixture.z", "Fixture.Modules.Z"), discovered("Fixture.a", "Fixture.Modules.A")]
            impact = deepcopy(self.impact)
            impact["head"] = HEAD + ("+local" if status else "")
            events = []

            def discover(data, *, all_models):
                self.assertEqual(data, {"fixture": "registrations"})
                self.assertIs(all_models, True)
                events.append("discover")
                return deepcopy(raw)

            def snapshot(data, head, *, lean, modules, anchors):
                self.assertEqual(data, {"fixture": "questions"})
                self.assertEqual(head, impact["head"])
                self.assertIs(lean, True)
                self.assertEqual(modules, ["Fixture.Modules.A", "Fixture.Modules.Z"])
                self.assertEqual(anchors, ["Fixture.a", "Fixture.modelA", "Fixture.modelZ", "Fixture.z"])
                events.append("snapshot")
                return deepcopy(impact)

            with (
                patch.object(rb.nv, "REGISTRATIONS", registrations),
                patch.object(rb.nv, "discover_bindings", side_effect=discover) as discovery,
                patch.object(rb, "_git_state", side_effect=[(HEAD, status), after or (HEAD, status)]),
                patch.object(rb, "_run", side_effect=["", "".join(protocol(r) for r in raw)]),
                patch.object(rb.build_review, "collect", return_value={"fixture": "questions"}),
                patch.object(rb.review_impact, "snapshot", side_effect=snapshot) as snap,
            ):
                yield events, discovery, snap, registrations

    def test_collection_discovers_before_extended_snapshot_and_marks_local(self):
        for status in ("", " M fixture.py\n"):
            with self.subTest(status=status), self.capture_fixture(status=status) as (events, discovery, snap, _):
                impact, rows = rb.collect()
                self.assertEqual(impact["head"], HEAD + ("+local" if status else ""))
                self.assertEqual(events, ["discover", "snapshot"])
                self.assertEqual(len(rows), 2)
                discovery.assert_called_once()
                snap.assert_called_once()

    def test_collection_preserves_auxiliary_entities_and_requests_their_exact_anchors(self):
        raw_models = [discovered("Fixture.z", "Fixture.Modules.Z"), discovered("Fixture.a", "Fixture.Modules.A")]
        with self.capture_fixture() as (_, discovery, snap, _):
            discovery.side_effect = None
            discovery.return_value = raw_models + [edition_family(), historical_projection()]
            snap.side_effect = None
            snap.return_value = deepcopy(self.impact)
            with tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "mixed.json"
                self.assertEqual(rb.main(["-o", str(output)]), 0)
                impact, rows = rb.decode(output.read_text(encoding="utf-8"))
            self.assertEqual(len(rows), 4)
            self.assertEqual(snap.call_args.kwargs["modules"], [
                "Fixture.Modules.A", "Fixture.Modules.Editions", "Fixture.Modules.History", "Fixture.Modules.Z",
            ])
            self.assertEqual(snap.call_args.kwargs["anchors"], [
                "Fixture.Editions.family", "Fixture.History.projection", "Fixture.a",
                "Fixture.modelA", "Fixture.modelZ", "Fixture.z",
            ])
            self.assertEqual(rb.coverage(impact, rows)["kinds"],
                             {"scope": 2, "value": 0, "edition_family": 1, "historical_projection": 1})
            self.assertIn("Without LegalModel readingDetail: 2", self.err.getvalue())
            self.assertIn('"edition_family": 1', self.err.getvalue())
            self.assertIn("remain unverified", self.err.getvalue())

    def test_collection_observed_head_or_status_change_is_failure(self):
        for after in (("e" * 40, ""), (HEAD, " M changed\n")):
            with self.subTest(after=after), self.capture_fixture(after=after):
                with self.assertRaisesRegex(ValueError, "changed"):
                    rb.collect()

    def test_old_snapshot_signature_has_no_fallback(self):
        with self.capture_fixture(), patch.object(rb.review_impact, "snapshot", side_effect=TypeError("modules unsupported")) as snap:
            with self.assertRaisesRegex(TypeError, "modules unsupported"):
                rb.collect()
            snap.assert_called_once()
            self.assertIn("modules", snap.call_args.kwargs)

    def test_registration_or_discovery_failure_does_not_reach_snapshot(self):
        for problem in ("bad json", "empty", "exception", "missing file"):
            with self.subTest(problem=problem), self.capture_fixture() as (_, discovery, snap, registrations):
                if problem == "bad json":
                    registrations.write_text("{", encoding="utf-8")
                elif problem == "missing file":
                    registrations.unlink()
                elif problem == "empty":
                    discovery.side_effect = None
                    discovery.return_value = []
                else:
                    discovery.side_effect = RuntimeError("discovery failed")
                with self.assertRaises((ValueError, RuntimeError, FileNotFoundError)):
                    rb.collect()
                snap.assert_not_called()

    def test_cli_writes_new_readable_file_and_warns_about_zero_exact_intersection(self):
        with tempfile.TemporaryDirectory() as directory, self.capture_fixture():
            output = Path(directory) / "bindings.json"
            self.assertEqual(rb.main(["-o", str(output)]), 0)
            data = output.read_bytes()
            self.assertFalse(data.startswith(b"\xef\xbb\xbf"))
            self.assertNotIn(b"\r", data)
            impact, rows = rb.decode(data.decode("utf-8"))
            self.assertEqual(impact["head"], HEAD)
            self.assertEqual(len(rows), 2)
            self.assertIn("Created", self.out.getvalue())
            self.assertIn("not evidence of no impact", self.err.getvalue())
            self.assertIn("remain unverified", self.err.getvalue())

    def test_existing_file_and_dangling_symlink_are_never_overwritten(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "bindings.json"
            output.write_bytes(b"keep exactly\r\n")
            with patch.object(rb, "collect") as collect:
                self.assertEqual(rb.main(["-o", str(output)]), 1)
                collect.assert_not_called()
            self.assertEqual(output.read_bytes(), b"keep exactly\r\n")
            link = Path(directory) / "dangling.json"
            link.symlink_to(Path(directory) / "absent.json")
            with patch.object(rb, "collect") as collect:
                self.assertEqual(rb.main(["-o", str(link)]), 1)
                collect.assert_not_called()
            self.assertTrue(link.is_symlink())

    def test_exclusive_create_handles_file_appearing_during_collection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "bindings.json"

            def collect():
                output.write_text("another writer", encoding="utf-8")
                return self.impact, [assembled()]

            with patch.object(rb, "collect", side_effect=collect):
                self.assertEqual(rb.main(["-o", str(output)]), 1)
            self.assertEqual(output.read_text(encoding="utf-8"), "another writer")

    def test_failure_never_creates_success_file_even_system_exit_zero(self):
        failures = (
            RuntimeError("discovery failed"), ValueError("bad evidence"), SystemExit(0),
            subprocess.CalledProcessError(1, ["lake"], output=protocol(), stderr="compile failed"),
        )
        with tempfile.TemporaryDirectory() as directory:
            for i, failure in enumerate(failures):
                output = Path(directory) / f"failure-{i}.json"
                with self.subTest(failure=type(failure).__name__), patch.object(rb, "collect", side_effect=failure):
                    self.assertEqual(rb.main(["-o", str(output)]), 1)
                    self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
