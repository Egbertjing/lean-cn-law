#!/usr/bin/env python3
"""Unit and tamper-resistance regression tests for scripts/cross_level_cascade_audit.py."""

from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import cross_level_cascade_audit as clca  # noqa: E402


def _make_isolated_workspace(tmp_dir: Path) -> Path:
    """Create a lightweight temp repo with pinned upstream inputs + committed Phase 4 outputs."""
    for rel in clca.UPSTREAM_INPUT_PATHS.values():
        src = ROOT / rel
        dst = tmp_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)

    payload = clca.build_exports_payload(ROOT)
    for rel in payload:
        src = ROOT / rel
        dst = tmp_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    return tmp_dir


class CrossLevelCascadeAuditTests(unittest.TestCase):
    def test_committed_artifacts_offline_check_passes(self) -> None:
        clca.verify_committed_artifacts(ROOT)

    def test_deterministic_regeneration_byte_identical_and_clean_encoding(self) -> None:
        first = clca.build_exports_payload(ROOT)
        second = clca.build_exports_payload(ROOT)
        self.assertEqual(first, second)
        self.assertEqual(len(first), 16)
        for rel, exp_bytes in first.items():
            actual = (ROOT / rel).read_bytes()
            self.assertFalse(actual.startswith(b"\xef\xbb\xbf"), f"BOM found in {rel}")
            self.assertNotIn(b"\r\n", actual, f"CRLF found in {rel}")
            self.assertEqual(actual, exp_bytes, f"Mismatch in {rel}")

    def test_b1_repealed_source_jis_reclassified_out_of_active_cascade(self) -> None:
        """B1 regression: officially repealed source JIs (3322cdf6b3ef, f7b5b9df53ed, 23381085d8bf)
        must never be counted as active repeal_cascade_lag or amendment_dangling_ref."""
        items, timeline, summary = clca.synthesize_cross_level_cascade(ROOT)
        repeal_items = [it for it in items if it["category"] == "repeal_cascade_lag"]
        dangling_items = [it for it in items if it["category"] == "amendment_dangling_ref"]
        hist_items = [it for it in items if it["category"] == "repealed_source_historical_ref"]
        frozen_items = [it for it in items if it["category"] == "frozen_baseline_status_lag"]

        # Exact adjusted counts & raw reconciliation
        self.assertEqual(len(repeal_items), 90)
        self.assertEqual(len(dangling_items), 50)
        self.assertEqual(len(hist_items), 8)
        self.assertEqual(len(frozen_items), 5)

        src_adj = timeline["reconciliations"]["source_status_adjustment"]
        self.assertEqual(src_adj["raw_repeal_cascade_total"], 97)
        self.assertEqual(src_adj["adjusted_repeal_cascade_total"], 90)
        self.assertEqual(src_adj["reclassified_repealed_source_ref_to_inactive"], 7)
        self.assertEqual(src_adj["raw_dangling_ref_total"], 51)
        self.assertEqual(src_adj["adjusted_dangling_ref_total"], 50)
        self.assertEqual(src_adj["reclassified_repealed_source_dangling_ref"], 1)
        self.assertEqual(src_adj["raw_enacting_basis_repealed_total"], 17)
        self.assertEqual(src_adj["adjusted_enacting_basis_repealed_total"], 15)
        self.assertEqual(src_adj["reclassified_repealed_source_enacting_basis"], 2)

        # Verify the 6 citations from 3322cdf6b3ef (法释〔2015〕12号), 1 from f7b5b9df53ed, 1 from 23381085d8bf
        hist_by_rec: dict[str, list[dict]] = {}
        for it in hist_items:
            self.assertLess(it["source_repealed_int"], it["reference_day_int"])
            hist_by_rec.setdefault(it["source_record_id"], []).append(it)
        self.assertEqual(len(hist_by_rec["3322cdf6b3ef"]), 6)
        self.assertEqual(len(hist_by_rec["f7b5b9df53ed"]), 1)
        self.assertEqual(len(hist_by_rec["23381085d8bf"]), 1)
        # Specifically verify the 6 upstream IDs from 3322cdf6b3ef are not in active repeal_cascade_lag
        expected_env_tort_src_ids = {
            "bac4c01a3ded",
            "74b6f4018558",
            "b76773a1b92b",
            "d0a030b320e3",
            "72a94c0d9dad",
            "72d348423827",
        }
        self.assertEqual(
            {it["source_id"] for it in hist_by_rec["3322cdf6b3ef"]},
            expected_env_tort_src_ids,
        )
        active_src_ids = {it["source_id"] for it in repeal_items + dangling_items}
        self.assertTrue(expected_env_tort_src_ids.isdisjoint(active_src_ids))
        self.assertNotIn("4cb73f63aadd", active_src_ids)  # f7b5b9df53ed
        self.assertNotIn("87a083fa1a9d", active_src_ids)  # 23381085d8bf

        # Verify all 5 known officially repealed JIs are tracked in frozen_baseline_status_lag
        self.assertEqual(
            {it["source_id"] for it in frozen_items},
            {"eda1324300e6", "a1f065e3ab64", "3322cdf6b3ef", "f7b5b9df53ed", "23381085d8bf"},
        )
        self.assertEqual(summary["enacting_basis_repealed_totals"]["adjusted_total"], 15)
        self.assertEqual(summary["enacting_basis_repealed_totals"]["raw_total"], 17)
        self.assertEqual(sum(summary["repeal_anchor_totals"].values()), 90)
        self.assertEqual(sum(summary["repeal_anchor_raw_totals"].values()), 97)

    def test_b2_school_hygiene_art37_and_six_months_boundary(self) -> None:
        """B2 regression: limitation clashes must scope `proved` strictly to arithmetic inputs,
        distinguish statutory six months from conservative 180-day lower bound, and keep
        《学校卫生工作条例》第37条 legal applicability pending review."""
        items, _, _ = clca.synthesize_cross_level_cascade(ROOT)
        clashes = [it for it in items if it["category"] == "period_limitation_clash"]
        self.assertEqual(len(clashes), 35)
        for it in clashes:
            self.assertEqual(it["proof_scope"], "arithmetic_bound_given_inputs")
            self.assertEqual(it["legal_applicability_status"], "pending_legal_review")
            if it["z3_kind"] == "litigation-limitation-clash":
                self.assertIn("六个月", it["statutory_upper_period_text"])
                self.assertIn("保守算术下界", it["statutory_upper_period_text"])

        school_hygiene = next(
            (it for it in clashes if it["source_id"] == "c1642adc6afb"),
            None,
        )
        self.assertIsNotNone(school_hygiene)
        assert school_hygiene is not None
        self.assertEqual(school_hygiene["source_instrument"], "学校卫生工作条例")
        self.assertIn("保守算术下界", school_hygiene["explanation"])
        self.assertIn("并列规定", school_hygiene["explanation"])
        self.assertIn("独立法学复核", school_hygiene["explanation"])
        self.assertIn("待法学专家复核", school_hygiene["evidence_boundary"])
        self.assertNotIn("在上位法下合法有效", school_hygiene["explanation"])

        proc_packet = (ROOT / "reports/expert_review_packets/cross_level/09_procedural.md").read_text(
            encoding="utf-8"
        )
        self.assertIn("保守算术下界", proc_packet)
        self.assertIn("六个月", proc_packet)
        self.assertNotIn("在上位法下合法有效", proc_packet)
        report_text = (ROOT / "reports/cross_level_cascade_audit.md").read_text(encoding="utf-8")
        self.assertIn("180 日仅为保守算术下界", report_text)
        self.assertNotIn("6个月/180日起诉期限下限", report_text)

    def test_b3_unresolved_parent_laws_routed_to_unassigned(self) -> None:
        """B3 regression: JIs/regs with any unresolved explicit parent law must NOT be claimed
        as `enacting_basis_unique_dept`; specifically Beijing Financial Court Jurisdiction Rules."""
        items, _, summary = clca.synthesize_cross_level_cascade(ROOT)
        self.assertEqual(sum(summary["counts_by_department"].values()), summary["total_cascade_items"])

        bj_fin_items = [
            it
            for it in items
            if it["category"] == "stale_institution_residual"
            and it["source_id"] in {"e2bd5d7c4b3c", "d7063115406e"}
        ]
        self.assertEqual(len(bj_fin_items), 2)
        for it in bj_fin_items:
            self.assertEqual(it["department"], clca.UNASSIGNED_DEPT)
            self.assertEqual(it["department_routing_basis"], "unassigned_unresolved_parent_laws")
            self.assertIn(
                "全国人民代表大会常务委员会关于设立北京金融法院的决定",
                it["unresolved_parent_laws"],
            )

        for it in items:
            if it["category"] == "stale_institution_residual":
                if it["department_routing_basis"] == "enacting_basis_unique_dept":
                    self.assertEqual(it["unresolved_parent_laws"], [])
                    self.assertNotEqual(it["department"], clca.UNASSIGNED_DEPT)
            if it["department"] == clca.UNASSIGNED_DEPT:
                self.assertEqual(it["category"], "stale_institution_residual")
                self.assertIn(
                    it["department_routing_basis"],
                    {
                        "unassigned_no_national_parent_law",
                        "unassigned_multi_dept_parent_laws",
                        "unassigned_unresolved_parent_laws",
                    },
                )

    def test_n3_known_substring_false_positive_annotated(self) -> None:
        """N3 regression: 1983 海洋石油勘探开发环境保护管理条例第4条 城乡建设环境保护部
        must be explicitly flagged as a known mechanical substring false positive."""
        items, _, summary = clca.synthesize_cross_level_cascade(ROOT)
        self.assertEqual(summary["known_stale_mechanical_false_positives"], 1)
        fp_item = next(
            (it for it in items if it["source_id"] == "50c469f885fb"),
            None,
        )
        self.assertIsNotNone(fp_item)
        assert fp_item is not None
        self.assertTrue(fp_item["known_mechanical_false_positive"])
        self.assertIn("城乡建设环境保护部", fp_item["false_positive_note"])
        eco_pkt = (
            ROOT / "reports/expert_review_packets/cross_level/07_ecological_environment.md"
        ).read_text(encoding="utf-8")
        self.assertIn("城乡建设环境保护部", eco_pkt)
        self.assertIn("已知机械子串误报", eco_pkt)

    def test_judicial_links_97_retired_reconciliation(self) -> None:
        _, timeline, _ = clca.synthesize_cross_level_cascade(ROOT)
        jl_sum = json.loads((ROOT / "results/judicial_links/summary.json").read_text(encoding="utf-8"))
        rec = timeline["reconciliations"]["judicial_links_retired_title_vs_ji_static_ref_to_inactive"]
        self.assertEqual(
            rec["judicial_links_mirror_active_retired_title_total"],
            jl_sum["retired_title_in_active"],
        )
        self.assertEqual(rec["judicial_links_mirror_active_retired_title_total"], 97)
        self.assertEqual(rec["in_1769_override_repealed_or_superseded"], 58)
        self.assertEqual(rec["in_frozen_576_live_active"], 39)
        self.assertEqual(rec["ji_static_raw_ref_to_inactive_total"], 17)
        self.assertEqual(rec["ji_static_adjusted_ref_to_inactive_total"], 10)
        self.assertEqual(rec["ji_static_reclassified_repealed_source_ref_to_inactive"], 7)

    def test_expert_packets_zero_lean_code_and_valid_relative_links(self) -> None:
        md_paths = [ROOT / "reports/cross_level_cascade_audit.md"] + sorted(
            (ROOT / "reports/expert_review_packets/cross_level").glob("*.md")
        )
        link_re = re.compile(r"\[[^\]]+\]\(([^)#]+)\)")
        for md_path in md_paths:
            text = md_path.read_text(encoding="utf-8")
            if md_path.parent.name == "cross_level":
                self.assertNotIn("import CnLaw", text, f"Lean import leaked into {md_path}")
                self.assertNotIn("theorem ", text, f"Lean theorem leaked into {md_path}")
            for match in link_re.finditer(text):
                target = match.group(1)
                if target.startswith(("http://", "https://", "mailto:")):
                    continue
                resolved = (md_path.parent / target).resolve()
                self.assertTrue(
                    resolved.exists(),
                    f"Broken relative link {target!r} in {md_path.relative_to(ROOT)}",
                )

    def test_tampered_upstream_sha256_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            sum_path = ws / "results/cross_level_cascade/summary.json"
            data = json.loads(sum_path.read_text(encoding="utf-8"))
            data["upstream_input_sha256"]["results/national_310/summary.json"] = "0" * 64
            sum_path.write_bytes(clca._encode_json_bytes(data))
            with self.assertRaisesRegex(ValueError, "upstream SHA-256 mismatch"):
                clca.verify_committed_artifacts(ws)

    def test_missing_upstream_pin_key_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            sum_path = ws / "results/cross_level_cascade/summary.json"
            data = json.loads(sum_path.read_text(encoding="utf-8"))
            del data["upstream_input_sha256"]["results/edition_links/alignments.jsonl"]
            sum_path.write_bytes(clca._encode_json_bytes(data))
            with self.assertRaisesRegex(ValueError, "upstream_input_sha256 key mismatch"):
                clca.verify_committed_artifacts(ws)

    def test_duplicate_json_key_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            sum_path = ws / "results/cross_level_cascade/summary.json"
            raw = sum_path.read_text(encoding="utf-8")
            tampered = raw.replace(
                '"total_cascade_items": 786,',
                '"total_cascade_items": 1,\n  "total_cascade_items": 786,',
                1,
            )
            self.assertNotEqual(raw, tampered)
            sum_path.write_text(tampered, encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "Duplicate JSON object key"):
                clca.verify_committed_artifacts(ws)

    def test_bool_for_int_type_confusion_rejected(self) -> None:
        items = clca._load_strict_jsonl(ROOT / "results/cross_level_cascade/cascade_items.jsonl")
        for it in items:
            if it["category"] == "amendment_dangling_ref":
                it["cited_paragraph"] = True
                break
        with self.assertRaisesRegex(ValueError, "expected exact type int, got bool"):
            clca.validate_item_schema_and_types(items)

    def test_non_canonical_json_formatting_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            tl_path = ws / "results/cross_level_cascade/anchor_timeline.json"
            tl_path.write_bytes(tl_path.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "out of sync"):
                clca.verify_committed_artifacts(ws)

    def test_tampered_cascade_item_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            items_path = ws / "results/cross_level_cascade/cascade_items.jsonl"
            rows = clca._load_strict_jsonl(items_path)
            rows[0]["department"] = "刑法" if rows[0]["department"] != "刑法" else "宪法"
            items_path.write_bytes(clca._encode_jsonl_bytes(rows))
            with self.assertRaisesRegex(ValueError, "out of sync"):
                clca.verify_committed_artifacts(ws)

    def test_tampered_report_markdown_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            rep_path = ws / "reports/cross_level_cascade_audit.md"
            rep_path.write_text(
                rep_path.read_text(encoding="utf-8").replace("**786**", "**787**", 1),
                encoding="utf-8",
                newline="\n",
            )
            with self.assertRaisesRegex(ValueError, "out of sync"):
                clca.verify_committed_artifacts(ws)

    def test_extra_stray_expert_packet_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            stray = ws / "reports/expert_review_packets/cross_level/99_stray.md"
            stray.write_text("# stray\n", encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "Unexpected file set"):
                clca.verify_committed_artifacts(ws)

    def test_extra_stray_result_file_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            stray = ws / "results/cross_level_cascade/stray.json"
            stray.write_text("{}\n", encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "Unexpected file set"):
                clca.verify_committed_artifacts(ws)

    def test_n1_stray_subdirectories_rejected(self) -> None:
        """N1 regression: unexpected subdirectories inside output directories must be rejected."""
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            (ws / "results/cross_level_cascade/extra_subdir").mkdir()
            with self.assertRaisesRegex(ValueError, "Unexpected non-regular entries"):
                clca.verify_committed_artifacts(ws)

        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            (ws / "reports/expert_review_packets/cross_level/extra_subdir").mkdir()
            with self.assertRaisesRegex(ValueError, "Unexpected non-regular entries"):
                clca.verify_committed_artifacts(ws)

    def test_tampered_lean_certificate_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = _make_isolated_workspace(Path(td))
            lean_path = ws / "CnLaw/Generated/CrossLevelCascadeAudit.lean"
            lean_text = lean_path.read_text(encoding="utf-8")
            tampered = lean_text.replace(
                "theorem inactive_ji_never_binding",
                "theorem inactive_ji_renamed",
                1,
            )
            self.assertNotEqual(lean_text, tampered)
            lean_path.write_text(tampered, encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "out of sync"):
                clca.verify_committed_artifacts(ws)

    def test_extract_lean_witness_ids_matches_counts(self) -> None:
        lean_text = (ROOT / "CnLaw/Generated/CrossLevelCascadeAudit.lean").read_text(encoding="utf-8")
        witnesses = clca.extract_lean_witness_ids(lean_text)
        self.assertEqual(len(witnesses["repealCascadeWitnesses"]), 90)
        self.assertEqual(len(witnesses["repealedSourceHistoricalWitnesses"]), 8)
        self.assertEqual(len(witnesses["danglingRefWitnesses"]), 50)
        self.assertEqual(len(witnesses["limitationClashWitnesses"]), 35)


if __name__ == "__main__":
    unittest.main()
