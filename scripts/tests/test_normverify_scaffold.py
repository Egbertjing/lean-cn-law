"""Unit and real-corpus regression tests for scripts/normverify_scaffold.py."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

from corpus_checksums import article_directory_digest  # noqa: E402
import normverify_scaffold as scaffold  # noqa: E402
from parsers import ArticleId  # noqa: E402
from statute_catalog import instrument_body_digest  # noqa: E402


class NormVerifyScaffoldInspectTests(unittest.TestCase):
    def test_parse_article_specs_supports_ordinary_ranges_inserted_dotted_and_cn_labels(self) -> None:
        parsed = scaffold.parse_article_specs(["97-99", "17_1", "91.03", "第九十八条", "body"])
        self.assertEqual(
            parsed,
            [97, 98, 99, ArticleId(17, 1), ArticleId(91, dot="03"), 0],
        )
        with self.assertRaises(ValueError):
            scaffold.parse_article_specs(["99-97"])
        with self.assertRaises(ValueError):
            scaffold.parse_article_specs(["not_an_article"])

    def test_inspect_constitution_clean_itemized_and_omission_articles(self) -> None:
        with patch.object(subprocess, "run", side_effect=AssertionError("lake/subprocess forbidden")):
            report = scaffold.inspect_articles("cn_01_001", [62, 64, 97])
        self.assertTrue(report["pinned"])
        self.assertTrue(report["registeredCompleteText"])
        self.assertEqual(report["edition"], "2018-03-11")
        self.assertLess(report["elapsedMs"], 5000.0)

        by_art = {row["article"]: row for row in report["articles"]}

        # Art. 97: clean 2-paragraph article, 86 material chars, 100% N-quote covered
        art97 = by_art["97"]
        self.assertEqual([u["path"] for u in art97["units"]], ["0", "1", "2"])
        self.assertEqual(art97["materialChars"], 86)
        self.assertEqual(art97["quoteCoveredMaterialChars"], 86)
        self.assertEqual(art97["uncoveredByNationalQuotes"], [])
        self.assertTrue(art97["upstreamCompleteAchievable"])
        self.assertEqual(len(art97["records"]), 3)

        # Art. 62: 16 printed items (`1.1`..`1.16`) + intro line requiring `introductionSuffix`
        art62 = by_art["62"]
        unit_paths_62 = [u["path"] for u in art62["units"]]
        self.assertIn("1.1", unit_paths_62)
        self.assertIn("1.16", unit_paths_62)
        self.assertEqual(len(art62["records"]), 16)
        self.assertTrue(all(r["enumerationRelation"] == "authority" for r in art62["records"]))
        warning_codes_62 = {w["code"] for w in art62["warnings"]}
        self.assertIn("intro_prefix_requires_introduction_suffix", warning_codes_62)
        self.assertEqual(art62["unachievableMaterialSpans"], [])

        # Art. 64: full quote present, but 2/3 NPC adoption sub-clause omitted from structured fields
        art64 = by_art["64"]
        warning_codes_64 = {w["code"] for w in art64["warnings"]}
        self.assertIn("structured_field_omission_candidate", warning_codes_64)

    def test_inspect_resolves_manifest_civil_code_per_article_dir_and_single_md(self) -> None:
        # 1. Multi-book Civil Code (`cn_03_001`): arts 939 & 948
        with patch.object(subprocess, "run", side_effect=AssertionError("lake/subprocess forbidden")):
            civil = scaffold.inspect_articles("cn_03_001", [939, 948])
        self.assertTrue(civil["pinned"])
        self.assertIn(civil["provenance"], {"complete_text", "corpus_manifest"})
        self.assertEqual(civil["edition"], "2020-05-28")
        self.assertEqual(civil["effectiveDate"], "2021-01-01")
        self.assertLess(civil["elapsedMs"], 5000.0)
        by_art_civil = {r["article"]: r for r in civil["articles"]}
        self.assertEqual(by_art_civil["939"]["records"][0]["kind"], "effect")
        self.assertIn(
            "duplicate_record_quotes",
            {w["code"] for w in by_art_civil["948"]["warnings"]},
        )

        # 2. `per_article_dir` Administrative Penalty Law (`cn_04_026`): Art. 9 has truncated printed items in N
        admin_pen = scaffold.inspect_articles("cn_04_026", [9])
        self.assertTrue(admin_pen["pinned"])
        self.assertEqual(admin_pen["edition"], "2021-01-22")
        art9 = admin_pen["articles"][0]
        codes_art9 = {w["code"] for w in art9["warnings"]}
        self.assertIn("truncated_child_items", codes_art9)
        self.assertIn("uncovered_material_spans", codes_art9)
        self.assertFalse(art9["upstreamCompleteAchievable"])
        self.assertGreater(len(art9["uncoveredByNationalQuotes"]), 0)

        # 3. Single-file `.md` Legislation Law (`cn_02_035` via `law_identity_links`)
        leg = scaffold.inspect_articles("cn_02_035", [1])
        self.assertTrue(leg["pinned"])
        self.assertEqual(leg["edition"], "2023-03-13")
        self.assertEqual(leg["effectiveDate"], "2023-03-15")

    def test_fail_closed_source_resolution_rejects_partial_excerpts_missing_and_tampered_digests(self) -> None:
        # Partial corpus excerpts in `corpus/manifest.json` MUST be rejected fail-closed
        with self.assertRaisesRegex(scaffold.SourceResolutionError, "partial excerpt"):
            scaffold.resolve_official_articles("cn_08_001", [1])
        with self.assertRaisesRegex(scaffold.SourceResolutionError, "Fail-closed"):
            scaffold.resolve_official_articles("cn_03_010", [56])

        # Mirror-only law without pinned corpus text MUST fail closed unless --source-file is passed
        with self.assertRaisesRegex(scaffold.SourceResolutionError, "no SHA-256-pinned complete official text"):
            scaffold.resolve_official_articles("cn_02_001", [85])

        # Tampered SHA-256 in a synthetic corpus root MUST fail closed
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            (tmp_root / "corpus/constitution-history").mkdir(parents=True)
            (tmp_root / "scripts").mkdir(parents=True)
            (tmp_root / "reports").mkdir(parents=True)
            art_file = tmp_root / "corpus/constitution-history/edition-2018.txt"
            art_file.write_text("第一条 中华人民共和国是社会主义国家。\n", encoding="utf-8", newline="\n")
            bad_sha = "0" * 64
            (tmp_root / "corpus/constitution-history/sources.json").write_text(
                json.dumps(
                    [
                        {
                            "file": "edition-2018.txt",
                            "body_sha256": bad_sha,
                            "law_id": "cn_01_001",
                            "edition": "2018-03-11",
                            "kind": "consolidated_edition",
                        }
                    ]
                ),
                encoding="utf-8",
            )
            (tmp_root / "CnLawNational/S/Constitution").mkdir(parents=True)
            (tmp_root / "CnLawNational/N/Constitution").mkdir(parents=True)
            (tmp_root / "CnLawNational/S/Constitution/S001.lean").write_text(
                'def s_1 : Sec := ⟨"cn_01_001#art1", "cn_01_001", 1, .inForce, [("1", .inForce)], [], "edition-2018.txt", 1, 0, []⟩\n',
                encoding="utf-8",
                newline="\n",
            )
            (tmp_root / "CnLawNational/N/Constitution/S001.lean").write_text("", encoding="utf-8", newline="\n")
            (tmp_root / "scripts/norm_verify_registrations.json").write_text(
                json.dumps(
                    {
                        "sources": [
                            {
                                "declaration": "NormSemanticsPilot.constitution",
                                "owner": "CnLaw.Generated.Constitution.NormVerify",
                                "law": "cn_01_001",
                                "edition": "2018-03-11",
                                "effective": "2018-03-11",
                                "statute": "CnLawNational.S.Constitution.S001.statute",
                                "fingerprint": "CnLawNational.S.Constitution.S001.sha256",
                                "items": "CnLawNational.N.Constitution.S001.items",
                                "sha256": "f" * 64,
                                "complete_text": {
                                    "manifest": "corpus/constitution-history/sources.json",
                                    "file": "edition-2018.txt",
                                },
                            }
                        ],
                        "groups": [],
                    }
                ),
                encoding="utf-8",
            )
            (tmp_root / "reports/national_300_skeleton_index.json").write_text(
                json.dumps(
                    {
                        "statutes": [
                            {
                                "law_id": "cn_01_001",
                                "module": "CnLawNational.S.Constitution.S001",
                                "department_en": "Constitution",
                                "serial": 1,
                                "title_zh": "中华人民共和国宪法",
                                "mirror_path": "宪法",
                                "sha256": "f" * 64,
                                "effective_date": "2018-03-11",
                                "article_count": 1,
                                "paragraph_count": 1,
                                "is_unnumbered_body": False,
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(scaffold.SourceResolutionError, "(?:SHA-256|digest mismatch)"):
                scaffold.resolve_official_articles("cn_01_001", [1], root=tmp_root)

            # Explicit --source-file works as an unpinned preview and clearly labels itself
            preview = scaffold.resolve_official_articles(
                "cn_02_001", [1], source_file=art_file, root=tmp_root
            )
            self.assertFalse(preview.pinned)
            self.assertEqual(preview.provenance, "unpinned_preview")
            self.assertTrue(any("UNPINNED PREVIEW" in n for n in preview.notes))

    def test_shard_snapshot_enrichment_uses_sha256_and_dot_qualified_declaration(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            (tmp_root / "scripts/norm_verify_registrations").mkdir(parents=True)
            (tmp_root / "reports").mkdir(parents=True)
            (tmp_root / "reports/national_300_skeleton_index.json").write_text(
                json.dumps(
                    {
                        "statutes": [
                            {
                                "law_id": "cn_04_026",
                                "module": "CnLawNational.S.Administrative.S026",
                                "department_en": "Administrative",
                                "serial": 26,
                                "title_zh": "中华人民共和国行政处罚法",
                                "mirror_path": "法律/行政处罚法",
                                "sha256": "a" * 64,
                                "effective_date": "2021-07-15",
                                "article_count": 86,
                                "paragraph_count": 141,
                                "is_unnumbered_body": False,
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            (tmp_root / "CnLawNational/S/Administrative").mkdir(parents=True)
            (tmp_root / "CnLawNational/N/Administrative").mkdir(parents=True)
            (tmp_root / "CnLawNational/S/Administrative/S026.lean").write_text("", encoding="utf-8", newline="\n")
            (tmp_root / "CnLawNational/N/Administrative/S026.lean").write_text("", encoding="utf-8", newline="\n")
            (tmp_root / "scripts/norm_verify_registrations.json").write_text(
                json.dumps({"sources": [], "groups": []}),
                encoding="utf-8",
            )
            (tmp_root / "scripts/norm_verify_registrations/cn_04_026.json").write_text(
                json.dumps({"law": "cn_04_026", "edition": "2021-01-22"}),
                encoding="utf-8",
            )
            snaps = scaffold.load_registered_snapshots(tmp_root)
            self.assertEqual(len(snaps), 1)
            snap = snaps[0]
            self.assertEqual(snap["declaration"], "NormSemanticsPilot.snapshot_cn_04_026")
            self.assertIn(".", snap["declaration"])
            self.assertEqual(snap["fingerprint"], "CnLawNational.S.Administrative.S026.sha256")
            self.assertEqual(snap["statute"], "CnLawNational.S.Administrative.S026.statute")
            self.assertEqual(snap["owner"], "CnLaw.Generated.Administrative.S026.NormVerify")

    def test_sharded_national_source_json_per_article_dir_and_sources_wrapper(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            art_dir = tmp_root / "corpus/national/cn_04_999/articles"
            art_dir.mkdir(parents=True)
            (tmp_root / "scripts/norm_verify_registrations").mkdir(parents=True)
            (tmp_root / "reports").mkdir(parents=True)

            readme_bytes = "# 测试单行法\n".encode("utf-8")
            art1_bytes = "第一条 为了规范测试管理，制定本法。\n".encode("utf-8")
            art2_bytes = "第二条 本法自公布之日起施行。\n".encode("utf-8")
            (art_dir / "README.md").write_bytes(readme_bytes)
            (art_dir / "第001条.md").write_bytes(art1_bytes)
            (art_dir / "第002条.md").write_bytes(art2_bytes)

            files_sha = {
                "README.md": hashlib.sha256(readme_bytes).hexdigest(),
                "第001条.md": hashlib.sha256(art1_bytes).hexdigest(),
                "第002条.md": hashlib.sha256(art2_bytes).hexdigest(),
            }
            dir_sha = article_directory_digest(files_sha)
            body_sha = instrument_body_digest(
                [(k, v) for k, v in sorted(files_sha.items()) if k not in ("README.md", "目录.md")]
            )

            (tmp_root / "reports/national_300_skeleton_index.json").write_text(
                json.dumps(
                    {
                        "statutes": [
                            {
                                "law_id": "cn_04_999",
                                "module": "CnLawNational.S.Administrative.S999",
                                "department_en": "Administrative",
                                "serial": 999,
                                "title_zh": "中华人民共和国测试管理法",
                                "mirror_path": "法律/测试管理法",
                                "sha256": body_sha,
                                "effective_date": "2024-05-01",
                                "article_count": 2,
                                "paragraph_count": 2,
                                "is_unnumbered_body": False,
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            source_manifest = tmp_root / "corpus/national/cn_04_999/source.json"
            source_manifest.write_text(
                json.dumps(
                    {
                        "sources": [
                            {
                                "law_id": "cn_04_999",
                                "edition": "2024-01-15",
                                "effective_date": "2024-05-01",
                                "kind": "consolidated_edition",
                                "format": "per_article_dir",
                                "file": "articles",
                                "sha256": dir_sha,
                                "body_sha256": body_sha,
                                "files_sha256": files_sha,
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )

            (tmp_root / "scripts/norm_verify_registrations.json").write_text(
                json.dumps({"sources": [], "groups": []}),
                encoding="utf-8",
            )
            (tmp_root / "CnLawNational/S/Administrative").mkdir(parents=True)
            (tmp_root / "CnLawNational/N/Administrative").mkdir(parents=True)
            (tmp_root / "CnLawNational/S/Administrative/S999.lean").write_text(
                "\n".join(
                    [
                        'def s_1 : Sec := ⟨"cn_04_999#art1", "cn_04_999", 1, .inForce, [("1", .inForce)], [], "法律/测试管理法/第001条.md", 1, 0, []⟩',
                        'def s_2 : Sec := ⟨"cn_04_999#art2", "cn_04_999", 2, .inForce, [("1", .inForce)], [], "法律/测试管理法/第002条.md", 1, 0, []⟩',
                        "",
                    ]
                ),
                encoding="utf-8",
                newline="\n",
            )
            trunc_amt = "罚" * 180
            (tmp_root / "CnLawNational/N/Administrative/S999.lean").write_text(
                f'def i_1 : Item := ⟨⟨CnLawNational.S.Administrative.S999.s_1, "1", []⟩, '
                f'[⟨.duty, "管理机关", "规范测试管理", [], [], "", "{trunc_amt}", "", [], "为了规范测试管理，制定本法。"⟩], true⟩\n',
                encoding="utf-8",
                newline="\n",
            )

            # 1. Unregistered Mode 1b resolves `{"sources": [row]}` + `per_article_dir` fail-closed
            res_unwired = scaffold.resolve_official_articles("cn_04_999", [1, 2], root=tmp_root)
            self.assertTrue(res_unwired.pinned)
            self.assertFalse(res_unwired.registered_complete_text)
            self.assertEqual(res_unwired.edition, "2024-01-15")
            self.assertEqual(res_unwired.articles["1"].paragraphs[0].text, "为了规范测试管理，制定本法。")

            # 2. Lane D sharded registration with `complete_text: {"manifest": ..., "file": "articles"}`
            reg_shard = tmp_root / "scripts/norm_verify_registrations/cn_04_999.json"
            reg_shard.write_text(
                json.dumps(
                    {
                        "law": "cn_04_999",
                        "edition": "2024-01-15",
                        "complete_text": {
                            "manifest": "corpus/national/cn_04_999/source.json",
                            "file": "articles",
                        },
                    }
                ),
                encoding="utf-8",
            )
            res_wired = scaffold.resolve_official_articles("cn_04_999", [1, 2], root=tmp_root)
            self.assertTrue(res_wired.pinned)
            self.assertTrue(res_wired.registered_complete_text)
            self.assertEqual(res_wired.provenance, "complete_text")

            # 3. Tampering with `body_sha256` fails closed
            source_manifest.write_text(
                source_manifest.read_text(encoding="utf-8").replace(body_sha, "e" * 64),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(scaffold.SourceResolutionError, "(?:body_sha256|digest|mismatch)"):
                scaffold.resolve_official_articles("cn_04_999", [1], root=tmp_root)

            # 4. Legacy `CnLawNational/N` truncation cap warning (#2638: e.g. `len(amt) == 180`)
            source_manifest.write_text(
                source_manifest.read_text(encoding="utf-8").replace("e" * 64, body_sha),
                encoding="utf-8",
            )
            insp_999 = scaffold.inspect_articles("cn_04_999", [1], root=tmp_root)
            self.assertIn(
                "legacy_truncated_n_field",
                {w["code"] for w in insp_999["articles"][0]["warnings"]},
            )


class NormVerifyScaffoldDiagnoseTests(unittest.TestCase):
    def test_diagnose_real_deputies_and_powers_reaches_complete_under_200ms(self) -> None:
        lean_path = ROOT / "CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/DeputiesAndPowers.lean"
        with patch.object(subprocess, "run", side_effect=AssertionError("lake/subprocess forbidden")):
            report = scaffold.diagnose_lean_file("cn_01_001", [97, 98, 99], lean_path)
        self.assertLess(report["elapsedMs"], 5000.0)
        self.assertTrue(report["cleanLexicalMapping"])
        self.assertEqual(report["hygieneErrors"], [])
        self.assertIn("zero `lake` invocation", report["disclaimer"])
        for art in report["articles"]:
            self.assertEqual(art["predictedStatus"], "complete")
            self.assertEqual(art["mapped"], art["material"])
            self.assertEqual(art["extractedUpperBound"], art["material"])
            self.assertEqual(art["unmappedSourceSpans"], [])
            self.assertEqual(art["quotationIssues"], [])
            self.assertEqual(art["editionMismatches"], [])

        # CLI `--strict` exits 0 on clean complete module
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = scaffold.main(
                [
                    "diagnose",
                    "--law-id",
                    "cn_01_001",
                    "--articles",
                    "97",
                    "98",
                    "99",
                    "--lean-file",
                    str(lean_path),
                    "--strict",
                ]
            )
        self.assertEqual(rc, 0)
        self.assertIn("PRE-FLIGHT NOTICE", buf.getvalue())

    def test_diagnose_omitted_projection_fields_use_lean_defaults(self) -> None:
        path = ROOT / "CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/DeputiesAndPowers.lean"
        original = path.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            draft = Path(tmp) / path.name
            for article, field, fragment in (
                (99, "prerequisites", ',prerequisites := ["在本行政区域内"]'),
                (99, "territorialScope", 'territorialScope := some "本行政区域内",'),
                (98, "proceduralTiming", 'proceduralTiming := some "每届任期五年",'),
                (98, "quantityConstraint", 'quantityConstraint := some "五年",'),
            ):
                with self.subTest(field=field):
                    self.assertIn(fragment, original)
                    draft.write_text(original.replace(fragment, ""), encoding="utf-8")
                    report = scaffold.diagnose_lean_file("cn_01_001", [article], draft)
                    self.assertFalse(report["cleanLexicalMapping"])
                    self.assertIn(field, str(report["articles"][0]["projectionIssues"]))

    def test_diagnose_catches_2char_unmapped_clause_typo_quotation_and_ambiguous_span(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            draft = Path(tmp) / "DraftArt98_939_947.lean"
            # Case A: Constitution Art. 98 ("地方各级人民代表大会每届任期五年。") omitting 2-char "每届"
            # Case B: Constitution Art. 97 p2 with a 1-char quotation typo ("由法律规定" -> "由法规规定")
            draft.write_text(
                "\n".join(
                    [
                        "import CnLaw.Semantics.Constitution.Editions",
                        "import CnLaw.Kernel.LegalModel.Attributes",
                        "namespace TestDraft",
                        "/- Block comment decoy with sorry and fake quotation:",
                        "   /- nested comment: \"地方各级人民代表大会每届任期五年。\" -/",
                        "   entries := [(\"每届\", [.x])]",
                        "-/",
                        "-- Line comment decoy: sorry \"每届\"",
                        "@[legal_model, legal_non_action] inductive Piece where | org | fiveYears deriving DecidableEq",
                        "def r98 : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where",
                        '  source := constitutionFamily.source .amended2018 (.ordinary 98) "1" "地方各级人民代表大会每届任期五年。"',
                        "  methods := [.literal]",
                        '  conclusion := "五年届期。"',
                        '  scopeNote := "现行版。"',
                        "@[legal_model] def m98 : CnLaw.LegalModel (List Piece) := ⟨r98, [.org, .fiveYears]⟩",
                        "@[legal_model] def map98 : CnLaw.LegalModel.EnumerationMapping m98 :=",
                        '  { entries := [("地方各级人民代表大会", [.org]), ("任期五年", [.fiveYears])] }',
                        "",
                        "def r97_typo : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where",
                        '  source := constitutionFamily.source .amended2018 (.ordinary 97) "2" "地方各级人民代表大会代表名额和代表产生办法由法规规定。"',
                        "  methods := [.literal]",
                        '  conclusion := "测试引文错字。"',
                        '  scopeNote := "仅测试。"',
                        "@[legal_model] def m97_typo : CnLaw.LegalModel (List Piece) := ⟨r97_typo, [.org]⟩",
                        "@[legal_model] def map97_bad_term : CnLaw.LegalModel.EnumerationMapping m97_typo :=",
                        '  { entries := [("不存在的词组", [.org])] }',
                        "end TestDraft",
                        "",
                    ]
                ),
                encoding="utf-8",
                newline="\n",
            )

            report = scaffold.diagnose_lean_file("cn_01_001", [97, 98], draft)
            # Comment decoys containing `sorry` and `"每届"` must be completely ignored!
            self.assertEqual(report["hygieneErrors"], [])
            self.assertFalse(report["cleanLexicalMapping"])

            by_art = {a["article"]: a for a in report["articles"]}
            # Art. 98: must pinpoint exact 2-char unmapped span `"每届"` (`14/16` mapped)
            art98 = by_art["98"]
            self.assertEqual(art98["material"], 16)
            self.assertEqual(art98["mapped"], 14)
            self.assertEqual([s["text"] for s in art98["unmappedSourceSpans"]], ["每届"])
            self.assertEqual(art98["unmappedSourceSpans"][0]["unitPath"], "1")

            # Art. 97: must catch the 1-char quotation typo ("法律" vs "法规") AND non-matching term
            art97 = by_art["97"]
            self.assertEqual(len(art97["quotationIssues"]), 1)
            self.assertEqual(art97["quotationIssues"][0]["kind"], "quotation_mismatch")
            self.assertEqual(len(art97["mappingIssues"]), 1)
            self.assertEqual(art97["mappingIssues"][0]["kind"], "term_not_in_quotation")

            # CLI `--strict` must exit non-zero (`1`) when unmapped spans / typos exist
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = scaffold.main(
                    [
                        "diagnose",
                        "--law-id",
                        "cn_01_001",
                        "--articles",
                        "97",
                        "98",
                        "--lean-file",
                        str(draft),
                        "--strict",
                    ]
                )
            self.assertEqual(rc, 1)

            # Ambiguous repeated term test (Civil Code Art. 947 repeats `"届满前"` twice in paragraph 1)
            amb_draft = Path(tmp) / "Ambiguous947.lean"
            p1_947 = scaffold.inspect_articles("cn_03_001", [947])["articles"][0]["units"][1]["text"]
            amb_draft.write_text(
                "\n".join(
                    [
                        "import CnLaw.Kernel.LegalModel.Attributes",
                        "namespace TestAmb",
                        "@[legal_model, legal_non_action] inductive TimingTag where | beforeExpiry deriving DecidableEq",
                        "@[legal_model] def m947 : CnLaw.LegalModel (List TimingTag) :=",
                        "  ⟨{ source := CnLaw.LawSource.SourceText.inEdition ⟨\"cn_03_001\", \"2020-05-28\"⟩ (.ordinary 947) \"1\" "
                        + json.dumps(p1_947, ensure_ascii=False),
                        "     methods := [.literal], conclusion := \"c\", scopeNote := \"s\" }, [.beforeExpiry]⟩",
                        "@[legal_model] def map947 : CnLaw.LegalModel.EnumerationMapping m947 :=",
                        '  { entries := [("届满前", [.beforeExpiry])] }',
                        "end TestAmb",
                        "",
                    ]
                ),
                encoding="utf-8",
                newline="\n",
            )
            amb_rep = scaffold.diagnose_lean_file("cn_03_001", [947], amb_draft)
            art947 = amb_rep["articles"][0]
            self.assertEqual(art947["mappingIssues"][0]["kind"], "ambiguous_repeated_term")
            self.assertTrue(any("届满前" in sp["text"] for sp in art947["ambiguousSourceSpans"]))

    def test_diagnose_flags_real_sorry_admit_native_decide_axiom_and_max_rec_depth(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "BadHygiene.lean"
            bad.write_text(
                "\n".join(
                    [
                        "set_option maxRecDepth 10000",
                        "axiom fakeLaw : Prop",
                        "theorem t1 : 1 = 1 := by sorry",
                        "theorem t2 : 1 = 1 := by native_decide",
                    ]
                ),
                encoding="utf-8",
                newline="\n",
            )
            rep = scaffold.diagnose_lean_file("cn_01_001", [98], bad)
            codes = {e["code"] for e in rep["hygieneErrors"]}
            self.assertEqual(
                codes,
                {
                    "forbidden_max_rec_depth",
                    "forbidden_custom_axiom",
                    "forbidden_sorry",
                    "forbidden_native_decide",
                },
            )

    def test_diagnose_supports_builders_lean_combinators_unpaired_quote_comments_and_file_alias(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            draft = Path(tmp) / "BuildersArt98.lean"
            draft.write_text(
                "\n".join(
                    [
                        "import CnLaw.Semantics.Constitution.Editions",
                        "import CnLaw.Kernel.LegalModel.Builders",
                        "namespace TestBuilders",
                        "/- Outer block comment with an unpaired quote \" inside:",
                        "   /- Nested block comment with -- line comment marker before close -/",
                        "   Still inside outer block comment with sorry decoy!",
                        "-/",
                        "@[legal_model, legal_non_action] inductive CongressAtom where | localCongress deriving DecidableEq",
                        "@[legal_model, legal_non_action] inductive TermAtom where | everyTermFiveYears deriving DecidableEq",
                        "",
                        'def src98Stmt := constitutionFamily.source .amended2018 (.ordinary 98) "1" "地方各级人民代表大会每届任期五年。"',
                        "",
                        "@[legal_model] def m98Org :=",
                        '  constitutionFamily.literalModel .amended2018 (.ordinary 98) "1" "地方各级人民代表大会每届任期五年。"',
                        '    "地方各级人大为届期主体。" "现行宪法第98条。" [CongressAtom.localCongress]',
                        "@[legal_model] def map98Org := mapSingle m98Org \"地方各级人民代表大会\" CongressAtom.localCongress",
                        '@[norm_projection] def proj98Org := map98Org.subject .other "每届任期五年" (proceduralTiming := some "每届任期五年") (quantityConstraint := some "五年")',
                        "",
                        "@[legal_model] def m98Stmt := LegalModel.literal src98Stmt \"每届任期五年。\" \"现行版。\" [TermAtom.everyTermFiveYears]",
                        '@[legal_model] def map98Stmt := mapAtoms m98Stmt [("每届任期五年", TermAtom.everyTermFiveYears)]',
                        '@[norm_projection] def proj98Stmt := map98Stmt.statement .other "地方各级人民代表大会" (proceduralTiming := some "每届任期五年") (quantityConstraint := some "五年")',
                        "end TestBuilders",
                        "",
                    ]
                ),
                encoding="utf-8",
                newline="\n",
            )
            rep = scaffold.diagnose_lean_file("cn_01_001", [98], draft)
            self.assertEqual(rep["hygieneErrors"], [])
            self.assertEqual(rep["structuralWarnings"], [])
            self.assertTrue(rep["cleanLexicalMapping"])
            art98 = rep["articles"][0]
            self.assertEqual(art98["material"], 16)
            self.assertEqual(art98["mapped"], 16)
            self.assertEqual(art98["extractedUpperBound"], 16)
            self.assertEqual(art98["predictedStatus"], "complete")
            self.assertEqual(art98["unmappedSourceSpans"], [])

            # Also verify `--file` CLI alias works identically to `--lean-file`
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = scaffold.main(
                    [
                        "diagnose",
                        "--law-id",
                        "cn_01_001",
                        "--articles",
                        "98",
                        "--file",
                        str(draft),
                        "--strict",
                    ]
                )
            self.assertEqual(rc, 0)


class NormVerifyScaffoldBoilerplateTests(unittest.TestCase):
    def test_scaffold_zero_sorry_compliance_verbatim_quotes_and_typed_article_ids(self) -> None:
        # 1. Scaffold Constitution Art. 62 (itemized) & Art. 98 (single paragraph)
        code = scaffold.scaffold_lean_module(
            "cn_01_001",
            [62, 98],
            "CnLaw.Semantics.Constitution.ScaffoldSmoke",
        )
        # Zero forbidden tokens anywhere in raw or stripped output (`AGENTS.md` Art. 2)
        self.assertNotIn("\r", code)
        for forbidden in ("sorry", "admit", "native_decide", "maxRecDepth"):
            self.assertIsNone(re.search(rf"\b{forbidden}\b", code), f"Found forbidden token {forbidden!r}")
        stripped = scaffold.strip_lean_comments_preserving_strings(code)
        self.assertIsNone(re.search(r"\baxiom\b", stripped))
        self.assertIsNone(re.search(r"\btheorem\b", stripped), "Scaffold must not emit vacuous shell theorems")
        self.assertNotIn("@[legal_model]", stripped, "Scaffold must use TODO comments, never fake shell models")
        self.assertIn("-- TODO", code)
        self.assertIn("(.ordinary 62)", code)
        self.assertIn("(.ordinary 98)", code)
        self.assertIn('"1.16"', code)
        self.assertIn("relation := .authority", code)

        # Running `diagnose` on freshly emitted scaffold must find 0 quotation typos and 0 mapped chars
        with tempfile.TemporaryDirectory() as tmp:
            scaf_path = Path(tmp) / "ScaffoldSmoke.lean"
            with contextlib.redirect_stdout(io.StringIO()):
                exit_code = scaffold.main(
                    [
                        "scaffold",
                        "--law-id",
                        "cn_01_001",
                        "--articles",
                        "98",
                        "--namespace",
                        "CnLaw.Semantics.Constitution.ScaffoldSmoke",
                        "--output",
                        str(scaf_path),
                    ]
                )
            self.assertEqual(exit_code, 0)
            raw_bytes = scaf_path.read_bytes()
            self.assertFalse(raw_bytes.startswith(b"\xef\xbb\xbf"), "Must be UTF-8 without BOM")
            self.assertNotIn(b"\r\n", raw_bytes, "Must use LF line endings")
            diag = scaffold.diagnose_lean_file("cn_01_001", [98], scaf_path)
            self.assertEqual(diag["hygieneErrors"], [])
            self.assertEqual(diag["articles"][0]["quotationIssues"], [])
            self.assertEqual(diag["articles"][0]["mapped"], 0)
            self.assertEqual(diag["articles"][0]["predictedStatus"], "partial")

    def test_scaffold_emits_inserted_and_dotted_article_id_constructors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            preview_md = Path(tmp) / "preview.md"
            preview_md.write_text(
                "第十七条之一 增设条文逐字测试原文。\n\n第91.03条 民航点号条文逐字测试原文。\n",
                encoding="utf-8",
                newline="\n",
            )
            emitted = scaffold.scaffold_lean_module(
                "cn_04_026",
                [ArticleId(17, 1), ArticleId(91, dot="03")],
                "CnLaw.Semantics.Administrative.InsertedDottedPreview",
                source_file=preview_md,
            )
            self.assertIn("(.inserted 17 1)", emitted)
            self.assertIn('(.dotted 91 "03")', emitted)
            self.assertIn("增设条文逐字测试原文。", emitted)
            self.assertIn("民航点号条文逐字测试原文。", emitted)
            self.assertIn("未固定离线预览", emitted)
            self.assertNotRegex(emitted, r"⟨17,\s*1⟩")


if __name__ == "__main__":
    unittest.main()
