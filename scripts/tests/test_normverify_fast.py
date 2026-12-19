"""Unit and Lean-integration tests for `scripts/normverify_fast.py` and `.penalty`/`.effect` unlock."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import normverify_fast as nf  # noqa: E402


class NormVerifyFastUnitTest(unittest.TestCase):
    def test_normalize_module_name_and_reject_invalid(self):
        expected = "CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding"
        self.assertEqual(nf.normalize_module_name(expected, root=ROOT), expected)
        self.assertEqual(
            nf.normalize_module_name("CnLaw/Semantics/CivilCommercial/Contracts/PropertyBinding.lean", root=ROOT),
            expected,
        )
        self.assertEqual(
            nf.normalize_module_name(r"CnLaw\Semantics\CivilCommercial\Contracts\PropertyBinding.lean", root=ROOT),
            expected,
        )
        abs_path = str(ROOT / "CnLaw/Semantics/CivilCommercial/Contracts/PropertyBinding.lean")
        self.assertEqual(nf.normalize_module_name(abs_path, root=ROOT), expected)

        for bad in (
            "",
            "CnLaw.Kernel.LegalModel",
            "CnLawNormVerify.Adapter",
            "CnLaw.Semantics.DoesNotExist.MissingModule",
            "/tmp/outside_repo.lean",
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    nf.normalize_module_name(bad, root=ROOT)

    def test_parse_article_filters(self):
        self.assertIsNone(nf.parse_article_filters(None))
        self.assertIsNone(nf.parse_article_filters([]))
        parsed = nf.parse_article_filters(["65, 66", "17_1", "第十八条之二", "91.03", "第92.01条", "第六十七条", "body"])
        self.assertEqual(
            parsed,
            {
                (65, 0),
                (66, 0),
                (67, 0),
                (17, 1),
                (18, 2),
                ("91.03", 0),
                ("92.01", 0),
                (0, 0),
            },
        )
        for bad in ("-1", "abc", "第零条", "17_1_2"):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    nf.parse_article_filters([bad])

    def test_verified_complete_articles_all_modes_and_fail_closed_gates(self):
        _, sources = nf.load_fast_registrations(root=ROOT)
        by_law = {s["law"]: s for s in sources.values()}

        # 1) Dedicated sources.json manifest (Constitution, 143 articles)
        const_arts = nf.verified_complete_articles(by_law["cn_01_001"], root=ROOT)
        self.assertEqual(len(const_arts), 143)

        # 2) Multi-book corpus/manifest.json (Civil Code 8 books, 1,260 articles)
        civil_arts = nf.verified_complete_articles(by_law["cn_03_001"], root=ROOT)
        self.assertEqual(len(civil_arts), 1260)

        # 3) Single-file corpus/manifest.json via law_identity_links (Legislation Law, 120 articles)
        leg_arts = nf.verified_complete_articles(by_law["cn_02_035"], root=ROOT)
        self.assertEqual(len(leg_arts), 120)

        # 4) per_article_dir corpus/manifest.json verified via read_verified_corpus + instrument_body_digest
        self.assertIn("cn_04_026", by_law)
        penalty_law_arts = nf.verified_complete_articles(by_law["cn_04_026"], root=ROOT)
        self.assertEqual(len(penalty_law_arts), 86)

        # 5) Fail-closed: partial nationalLaw excerpts MUST be rejected by completeness gate
        national_catalog = nf._load_national_catalog(ROOT)
        for partial_law, partial_corpus, partial_ed in (
            ("cn_08_001", "criminal_law_general", "2023-12-29"),
            ("cn_03_010", "insurance_law_2015_article_56", "2015-04-24"),
        ):
            meta = national_catalog[partial_law]
            partial_src = {
                "law": partial_law,
                "edition": partial_ed,
                "effective": meta["effective_date"],
                "sha256": meta["sha256"],
                "complete_text": {"manifest": "corpus/manifest.json", "corpus_id": partial_corpus},
            }
            with self.subTest(partial_corpus=partial_corpus):
                with self.assertRaises(ValueError):
                    nf.verified_complete_articles(
                        partial_src,
                        root=ROOT,
                        national_by_id=national_catalog,
                        allow_manifest_autodiscover=False,
                    )

        # 6) Fail-closed: wrong edition, non-nationalLaw, or outside-corpus manifest MUST raise ValueError
        bad_edition = {
            **by_law["cn_02_035"],
            "edition": "1999-01-01",
            "complete_text": {"manifest": "corpus/manifest.json", "corpus_id": "legislation_law"},
        }
        with self.assertRaises(ValueError):
            nf.verified_complete_articles(bad_edition, root=ROOT, allow_manifest_autodiscover=False)

        non_national = {
            **by_law["cn_06_020"],
            "complete_text": {"manifest": "corpus/manifest.json", "corpus_id": "unemployment_insurance_regulation"},
        }
        with self.assertRaises(ValueError):
            nf.verified_complete_articles(non_national, root=ROOT, allow_manifest_autodiscover=False)

        outside_corpus = {
            **by_law["cn_01_001"],
            "complete_text": {"manifest": "../scripts/norm_verify_registrations.json", "file": "x.md"},
        }
        with self.assertRaises(ValueError):
            nf.verified_complete_articles(outside_corpus, root=ROOT, allow_manifest_autodiscover=False)

    def test_registration_shard_loader_and_fail_closed_validation(self):
        base_reg = json.loads((ROOT / "scripts/norm_verify_registrations.json").read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            reg_file = tmp_path / "regs.json"
            reg_file.write_text(json.dumps(base_reg, ensure_ascii=False), encoding="utf-8")
            shards_dir = tmp_path / "regs"
            shards_dir.mkdir()

            # Valid concise shard for cn_04_026 (Administrative Penalty Law)
            shard_file = shards_dir / "cn_04_026.json"
            shard_file.write_text(
                json.dumps(
                    {
                        "law": "cn_04_026",
                        "edition": "2021-01-22",
                        "complete_text": {
                            "manifest": "corpus/manifest.json",
                            "corpus_id": "administrative_penalty_law",
                        },
                    },
                    ensure_ascii=False,
                ),
                encoding="utf-8",
            )
            _, sources = nf.load_fast_registrations(
                root=ROOT,
                registrations_path=reg_file,
                autodiscover_manifest=False,
            )
            self.assertIn("NormSemanticsPilot.snapshot_cn_04_026", sources)
            entry = sources["NormSemanticsPilot.snapshot_cn_04_026"]
            self.assertEqual(entry["fingerprint"], "CnLawNational.S.Administrative.S026.sha256")
            self.assertEqual(entry["statute"], "CnLawNational.S.Administrative.S026.statute")
            self.assertEqual(entry["owner"], "CnLaw.Generated.Administrative.S026.NormVerify")

            # Reject unknown key in shard
            shard_file.write_text(
                json.dumps({"law": "cn_04_026", "edition": "2021-01-22", "unexpected_key": True}),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                nf.load_fast_registrations(root=ROOT, registrations_path=reg_file, autodiscover_manifest=False)

            # Reject mismatched filename stem
            shard_file.unlink()
            (shards_dir / "wrong_stem.json").write_text(
                json.dumps({"law": "cn_04_026", "edition": "2021-01-22"}),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                nf.load_fast_registrations(root=ROOT, registrations_path=reg_file, autodiscover_manifest=False)

    def test_discover_module_scope_avoids_unrelated_owners(self):
        _, sources = nf.load_fast_registrations(root=ROOT)
        prop_scope = nf.discover_module_scope(
            "CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding",
            sources,
            root=ROOT,
        )
        self.assertEqual(prop_scope["relevant_laws"], ["cn_03_001"])
        self.assertEqual(prop_scope["direct_edition_owners"], [])
        self.assertEqual(prop_scope["direct_org_owners"], [])
        self.assertTrue({465, 490, 502, 937, 939, 940}.issubset(prop_scope["candidate_article_bases"]))

        const_scope = nf.discover_module_scope(
            "CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm",
            sources,
            root=ROOT,
        )
        self.assertIn("cn_01_001", const_scope["relevant_laws"])
        self.assertIn("CnLaw.Semantics.Constitution.Editions", const_scope["direct_edition_owners"])

    def test_dedicated_per_article_dir_source_json_envelopes_and_comment_decoy(self):
        import corpus_checksums
        import hashlib
        import statute_catalog

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            law_dir = tmp_root / "corpus/national/cn_99_001"
            articles_dir = law_dir / "articles"
            articles_dir.mkdir(parents=True)

            art1 = "第一条 测试罚则条文。\n".encode("utf-8")
            readme = "# 测试法\n".encode("utf-8")
            (articles_dir / "第001条.md").write_bytes(art1)
            (articles_dir / "README.md").write_bytes(readme)

            files_sha = {
                "第001条.md": hashlib.sha256(art1).hexdigest(),
                "README.md": hashlib.sha256(readme).hexdigest(),
            }
            dir_sha = corpus_checksums.article_directory_digest(files_sha)
            body_sha = statute_catalog.instrument_body_digest([("第001条.md", files_sha["第001条.md"])])
            row = {
                "law_id": "cn_99_001",
                "edition": "2025-01-01",
                "effective_date": "2025-01-01",
                "kind": "consolidated_edition",
                "format": "per_article_dir",
                "file": "articles",
                "files_sha256": files_sha,
                "sha256": dir_sha,
                "body_sha256": body_sha,
            }
            src_spec = {
                "law": "cn_99_001",
                "edition": "2025-01-01",
                "effective": "2025-01-01",
                "sha256": body_sha,
                "complete_text": {
                    "manifest": "corpus/national/cn_99_001/source.json",
                    "file": "articles",
                },
            }

            for envelope in ({"sources": [row]}, [row], row):
                with self.subTest(envelope_type=type(envelope).__name__):
                    (law_dir / "source.json").write_text(json.dumps(envelope, ensure_ascii=False), encoding="utf-8")
                    parsed = nf.verified_complete_articles(
                        src_spec,
                        root=tmp_root,
                        national_by_id={},
                        allow_manifest_autodiscover=False,
                    )
                    self.assertEqual(len(parsed), 1)
                    self.assertEqual(parsed[0].full_text, "测试罚则条文。")

            # Tampered body_sha256 must fail closed
            bad_row = {**row, "body_sha256": "0" * 64}
            (law_dir / "source.json").write_text(json.dumps({"sources": [bad_row]}), encoding="utf-8")
            with self.assertRaises(ValueError):
                nf.verified_complete_articles(
                    src_spec,
                    root=tmp_root,
                    national_by_id={},
                    allow_manifest_autodiscover=False,
                )

            # Nested block-comment decoy with unpaired `"` and domain `.registered time` constructor
            (tmp_root / "reports").mkdir()
            (tmp_root / "reports/national_300_skeleton_index.json").write_text(
                json.dumps({"statutes": [], "totals": {"live_statutes": 0}}),
                encoding="utf-8",
            )
            (tmp_root / "corpus/manifest.json").write_text(json.dumps({"corpora": []}), encoding="utf-8")
            sem_file = tmp_root / "CnLaw/Semantics/CivilCommercial/Decoy.lean"
            sem_file.parent.mkdir(parents=True)
            sem_file.write_text(
                '/- outer /- inner unpaired " LawIdentity.registered dynLaw -/ still comment -/\n'
                "inductive MortgageState where | registered (time : Nat)\n"
                "def x := MortgageState.registered 10\n",
                encoding="utf-8",
            )
            fake_sources = {"NormSemanticsPilot.c": {"law": "cn_01_001", "law_aliases": []}}
            scope = nf.discover_module_scope(
                "CnLaw.Semantics.CivilCommercial.Decoy",
                fake_sources,
                root=tmp_root,
            )
            self.assertEqual(scope["relevant_laws"], [])

    def test_incomplete_targets_do_not_disappear_from_fast_status(self):
        row = {"key": ["cn_01_001", "2018", 66, 0], "records": []}
        output = "=== FAST_STAGE:COVERAGE ===\nARTICLE RECORD RESULT " + json.dumps(row) + "\n"
        pending = {"law": "cn_01_001", "edition": "2004", "article": 68, "suffix": 0,
                   "declaration": "missingSnapshot"}
        args = dict(target_mod="CnLaw.Semantics.Test", sources_by_identity={("cn_01_001", "2018"): {"sha256": "0" * 64}},
                    pinned_articles_by_identity={}, national_by_id={})
        with (patch.object(nf.build_norm_verify, "independently_pinned_units", return_value=[]),
              patch.object(nf.build_norm_verify, "full_article_conclusion",
                           return_value={"status": "complete", "mapped": 1, "material": 1, "extracted": 1}),
              patch.object(nf.build_norm_verify, "complete_article_errors", return_value=[])):
            self.assertEqual(nf._parse_combined_driver_output(output, **args)["status"], "complete")
            report = nf._parse_combined_driver_output(output + "PENDING_SNAPSHOT " + json.dumps(pending), **args)
            self.assertEqual(report["status"], "partial")
            self.assertIn("missingSnapshot", nf.format_human_report(report))
            report = nf._parse_combined_driver_output(
                output, article_filters={(66, 0), (66, 1), (999999, 0)}, **args)
            self.assertEqual(report["status"], "partial")
            self.assertEqual(report["missingArticles"], [[66, 1], [999999, 0]])
            self.assertIn("999999", nf.format_human_report(report))

    def test_computed_article_preserves_source_evidence(self):
        for expr in (".ordinary (60 + 6)", "ArticleId.ordinary (60 + 6)", ".ordinary n",
                     ".inserted (n + 1) 1", ".dotted n digits", "ordinary (60 + 6)",
                     "⟨60 + 6, .plain⟩", "ArticleId.mk (60 + 6) .plain", "{ base := 60 + 6 }"):
            with self.subTest(expr=expr):
                self.assertIsNone(nf._candidate_article_bases(expr, {(67, 0)}))
        self.assertEqual(nf._candidate_article_bases(".ordinary 66", {(67, 0)}), {66, 67})

    def test_overlay_refreshes_imports_but_never_builds_reverse_dependents(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            folder = root / "CnLaw/Semantics/Topic"
            folder.mkdir(parents=True)
            owner = "CnLaw.Semantics.Topic.Editions"
            consumer = "CnLaw.Semantics.Topic.Consumer"
            (folder / "Editions.lean").write_text("import CnLaw.Kernel.Basic\n", encoding="utf-8")
            (folder / "Consumer.lean").write_text(f"import {owner}\n", encoding="utf-8")
            self.assertEqual(nf._overlay_dependencies(owner, [owner, "CnLawNormVerify.Adapter"], root),
                             ["CnLaw.Kernel.Basic", "CnLawNormVerify.Adapter"])
            with self.assertRaisesRegex(ValueError, "regular build"):
                nf._overlay_dependencies(owner, [consumer], root)

    def test_overlay_rejects_target_imported_by_the_verifier(self):
        with self.assertRaisesRegex(ValueError, "regular build"):
            nf._overlay_dependencies("CnLaw.Semantics.Shared.ActionVocabulary",
                                     ["CnLawNormVerify.Conformance"], ROOT)

    def test_reject_real_lake_path_as_overlay_before_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lib = root / ".lake/build/lib/lean"
            lib.mkdir(parents=True)
            result = nf.subprocess.CompletedProcess([], 0, stdout=json.dumps({"LEAN_PATH": str(lib)}))
            with patch.object(nf.subprocess, "run", return_value=result):
                with self.assertRaisesRegex(ValueError, "overlay"):
                    nf.resolve_lake_env(root=root, worker_overlay=lib)

    def test_worker_overlay_spine_cow_isolation(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            fake_lake_lib = tmp_path / "lake_lib"
            mod_a_dir = fake_lake_lib / "CnLaw/Semantics/Dept/Topic"
            sibling_dir = fake_lake_lib / "CnLaw/Kernel"
            mod_a_dir.mkdir(parents=True)
            sibling_dir.mkdir(parents=True)

            orig_a = mod_a_dir / "ModA.olean"
            orig_b = mod_a_dir / "ModB.olean"
            orig_k = sibling_dir / "LegalModel.olean"
            orig_a.write_bytes(b"ORIGINAL_A")
            orig_b.write_bytes(b"ORIGINAL_B")
            orig_k.write_bytes(b"ORIGINAL_KERNEL")

            overlay = tmp_path / "worker_1"
            lean_path = f"{overlay}{os.pathsep}{fake_lake_lib}"
            out_a = nf.prepare_worker_overlay_spine(
                "CnLaw.Semantics.Dept.Topic.ModA",
                overlay,
                lean_path,
            )
            self.assertFalse(out_a.exists())
            self.assertFalse(out_a.is_symlink())
            out_a.write_bytes(b"OVERLAID_A")

            # Original .lake file MUST remain untouched; sibling .olean files MUST resolve through overlay
            self.assertEqual(orig_a.read_bytes(), b"ORIGINAL_A")
            self.assertEqual((overlay / "CnLaw/Semantics/Dept/Topic/ModA.olean").read_bytes(), b"OVERLAID_A")
            self.assertEqual((overlay / "CnLaw/Semantics/Dept/Topic/ModB.olean").read_bytes(), b"ORIGINAL_B")
            self.assertEqual((overlay / "CnLaw/Kernel/LegalModel.olean").read_bytes(), b"ORIGINAL_KERNEL")

            # Overlaying a second module in the same overlay directory preserves ModA's overlaid bytes
            out_b = nf.prepare_worker_overlay_spine(
                "CnLaw.Semantics.Dept.Topic.ModB",
                overlay,
                lean_path,
            )
            out_b.write_bytes(b"OVERLAID_B")
            self.assertEqual(orig_b.read_bytes(), b"ORIGINAL_B")
            self.assertEqual((overlay / "CnLaw/Semantics/Dept/Topic/ModA.olean").read_bytes(), b"OVERLAID_A")
            self.assertEqual((overlay / "CnLaw/Semantics/Dept/Topic/ModB.olean").read_bytes(), b"OVERLAID_B")

    def test_combined_driver_includes_registered_catalog_and_all_three_stages(self):
        driver = nf.render_combined_fast_driver(
            target_mod="CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding",
            eval_modules=["CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding"],
            driver_imports=[
                "CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding",
                "CnLawNational.S.CivilCommercial.S001",
                "CnLawNational.N.CivilCommercial.S001",
            ],
            selected_sources=[
                {
                    "declaration": "NormSemanticsPilot.civilCode",
                    "law": "cn_03_001",
                    "edition": "2020-05-28",
                    "effective": "2021-01-01",
                    "items": "CnLawNational.N.CivilCommercial.S001.items",
                    "statute": "CnLawNational.S.CivilCommercial.S001.statute",
                    "fingerprint": "CnLawNational.S.CivilCommercial.S001.sha256",
                    "sha256": "326230a203be22abd8c7f14235a117b80018bbdb9f97288c69f5c0345b9cdbe5",
                }
            ],
            structures_lean="[]",
            complete_sources_lean="[]",
            registered_catalog_lean='[("cn_03_001", "中华人民共和国民法典")]',
            article_filters={(939, 0)},
        )
        self.assertEqual(driver.count("#eval "), 1)
        self.assertIn("auditSemantics", driver)
        self.assertIn('(registeredCatalog := [("cn_03_001", "中华人民共和国民法典")])', driver)
        self.assertIn("(antiBypassAdvisory := false)", driver)
        self.assertIn("discoverNormVerifyFor evalModules", driver)
        self.assertIn("CnLawNormVerify.enumerationProjectionRegressions", driver)
        self.assertIn("CnLawNormVerify.articleRecordCoverage", driver)


@unittest.skipUnless(shutil.which("lake"), "Lean/Lake toolchain not on PATH (run via WSL Ubuntu)")
class NormVerifyFastLeanIntegrationTest(unittest.TestCase):
    def test_real_constitution_module_fast_check(self):
        report = nf.run_fast_verification(
            "CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm",
            root=ROOT,
            articles=["66"],
        )
        self.assertEqual(report["status"], "complete", msg=json.dumps(report, ensure_ascii=False))
        self.assertEqual(report["conformanceErrors"], [])
        self.assertEqual(report["projectionFailures"], [])
        self.assertEqual(report["unmappedSourceSpans"], [])
        self.assertEqual(report["unverifiedSourceSpans"], [])
        self.assertEqual(report["uncheckedRecords"], [])
        self.assertEqual(len(report["articles"]), 1)
        art66 = report["articles"][0]
        self.assertEqual((art66["law"], art66["article"], art66["status"]), ("cn_01_001", 66, "complete"))
        self.assertEqual(art66["mapped"], art66["material"])
        self.assertEqual(art66["extracted"], art66["material"])

        # An unmatched request must not be dropped from the completeness check.
        incomplete = nf.run_fast_verification(report["module"], root=ROOT, articles=["66", "999999"], no_build=True)
        self.assertEqual(incomplete["status"], "partial")
        self.assertEqual(incomplete["missingArticles"], [[999999, 0]])

    def test_real_civil_code_module_fast_check_via_verified_manifest(self):
        report = nf.run_fast_verification(
            "CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding",
            root=ROOT,
            articles=["939"],
        )
        self.assertEqual(report["status"], "partial", msg=json.dumps(report, ensure_ascii=False))
        self.assertEqual(report["conformanceErrors"], [])
        self.assertEqual(len(report["articles"]), 1)
        art939 = report["articles"][0]
        self.assertEqual((art939["law"], art939["article"]), ("cn_03_001", 939))
        self.assertEqual(art939["mapped"], 9)
        self.assertEqual(art939["extracted"], 0)
        self.assertTrue(len(report["unmappedSourceSpans"]) > 0)
        self.assertTrue(len(report["unverifiedSourceSpans"]) > 0)
        self.assertEqual(len(report["uncheckedRecords"]), 1)

    def test_worker_overlay_penalty_and_effect_projections_pass_and_fail_closed(self):
        folder = ROOT / "CnLaw/Semantics/CivilCommercial/Contracts"

        def render_fixture(penalty_rel: str, effect_rel: str) -> str:
            return f"""import CnLaw.Kernel.LegalModel.Attributes

namespace CnLaw.Semantics.FastLoopOverlayTestFixture
open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_model, legal_non_action]
inductive IncapacityEffectRule where
  | actByPersonWithoutCapacity
  | voidEffect
  deriving DecidableEq, Repr

@[legal_model]
def art144Rule (lacksCivilCapacity : Bool) : List IncapacityEffectRule :=
  if lacksCivilCapacity then [.actByPersonWithoutCapacity, .voidEffect] else []

@[legal_model]
def art144RuleBinding : LegalModel (Bool → List IncapacityEffectRule) :=
  ⟨{{ source := ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 144, "1"⟩,
       "无民事行为能力人实施的民事法律行为无效。"⟩
     methods := [.literal]
     conclusion := "无民事行为能力人实施的民事法律行为无效。"
     scopeNote := "仅用于验证 effect 投影与 prerequisites 默认空列表。" }},
   art144Rule⟩

@[legal_model]
def art144Scope : LegalModel (List IncapacityEffectRule) :=
  ⟨art144RuleBinding.reading, art144Rule true⟩

@[legal_model]
def art144Mapping : EnumerationMapping art144Scope :=
  {{ entries := [
      ("无民事行为能力人实施的民事法律行为", [.actByPersonWithoutCapacity]),
      ("无效", [.voidEffect])
    ] }}

@[norm_projection]
def art144Projection : EnumerationProjection art144Scope :=
  {{ relation := {effect_rel}
    actor := "无民事行为能力人实施的民事法律行为"
    auditModelOmissions := true
    decode := fun text => do
      let subject ← art144Mapping.decode "无民事行为能力人实施的民事法律行为"
      let effect ← art144Mapping.decode text
      return subject ++ effect }}

@[legal_model, legal_non_action]
inductive PledgeLiabilityElement where
  | duringPledgeTerm
  | unauthorizedUseOrDisposal
  | causedPledgorDamage
  | compensationLiability
  deriving DecidableEq, Repr

@[legal_model]
def art431Rule (inTerm unauthorized damaged : Bool) : List PledgeLiabilityElement :=
  if inTerm && unauthorized && damaged then
    [.duringPledgeTerm, .unauthorizedUseOrDisposal, .causedPledgorDamage, .compensationLiability]
  else []

@[legal_model]
def art431RuleBinding : LegalModel (Bool → Bool → Bool → List PledgeLiabilityElement) :=
  ⟨{{ source := ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 431, "1"⟩,
       "质权人在质权存续期间，未经出质人同意，擅自使用、处分质押财产，造成出质人损害的，应当承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "质权人在质权存续期间擅自使用或处分质押财产致出质人损害的，承担赔偿责任。"
     scopeNote := "仅用于验证 penalty 投影与 worker-overlay 无锁编译。" }},
   art431Rule⟩

@[legal_model]
def art431Scope : LegalModel (List PledgeLiabilityElement) :=
  ⟨art431RuleBinding.reading, art431Rule true true true⟩

@[legal_model]
def art431Mapping : EnumerationMapping art431Scope :=
  {{ entries := [
      ("质权人在质权存续期间", [.duringPledgeTerm]),
      ("未经出质人同意，擅自使用、处分质押财产", [.unauthorizedUseOrDisposal]),
      ("造成出质人损害的", [.causedPledgorDamage]),
      ("应当承担赔偿责任", [.compensationLiability])
    ] }}

@[norm_projection]
def art431Projection : EnumerationProjection art431Scope :=
  {{ relation := {penalty_rel}
    actor := "质权人"
    prerequisites := ["在质权存续期间，未经出质人同意，擅自使用、处分质押财产", "造成出质人损害"]
    proceduralTiming := some "质权存续期间"
    auditModelOmissions := true
    decode := fun text => do
      guard (text == "承担赔偿责任")
      let a ← art431Mapping.decode "质权人在质权存续期间"
      let b ← art431Mapping.decode "未经出质人同意，擅自使用、处分质押财产"
      let c ← art431Mapping.decode "造成出质人损害的"
      let d ← art431Mapping.decode "应当承担赔偿责任"
      return a ++ b ++ c ++ d }}

theorem art144_and_art431_smoke :
    art144Rule true = [.actByPersonWithoutCapacity, .voidEffect] ∧
    art144Rule false = [] ∧
    (art431Rule true true true).length = 4 ∧
    art431Rule true false true = [] := by decide

end CnLaw.Semantics.FastLoopOverlayTestFixture
"""

        with tempfile.TemporaryDirectory() as overlay_tmp:
            overlay_dir = Path(overlay_tmp)
            with tempfile.NamedTemporaryFile(dir=folder, prefix="_FastLoop_", suffix=".lean", delete=False) as fixture:
                fixture_path = Path(fixture.name)
            try:
                fixture_rel = fixture_path.relative_to(ROOT)
                fixture_mod = ".".join(fixture_rel.with_suffix("").parts)
                lake_olean = ROOT / ".lake/build/lib/lean" / fixture_rel.with_suffix(".olean")
                self.assertFalse(lake_olean.exists())

                # Pass 1: exact `.effect` (Art 144, omitting prerequisites) and `.penalty` (Art 431) -> `complete`!
                fixture_path.write_text(render_fixture(".penalty", ".effect"), encoding="utf-8", newline="\n")
                report_ok = nf.run_fast_verification(
                    fixture_mod,
                    root=ROOT,
                    worker_overlay=overlay_dir,
                    include_co_owners=False,
                )
                self.assertEqual(report_ok["status"], "complete", msg=json.dumps(report_ok, ensure_ascii=False))
                self.assertEqual(report_ok["conformanceErrors"], [])
                self.assertEqual(report_ok["projectionFailures"], [])
                self.assertEqual(len(report_ok["projections"]), 2)
                self.assertEqual(
                    [(a["article"], a["status"], a["mapped"] == a["material"], a["extracted"] == a["material"])
                     for a in report_ok["articles"]],
                    [(144, "complete", True, True), (431, "complete", True, True)],
                )
                # Lock-free guarantee: `.lake/build/lib/lean` was NOT written; `.olean` exists ONLY in overlay_dir
                self.assertFalse(lake_olean.exists())
                overlay_olean = overlay_dir / fixture_rel.with_suffix(".olean")
                self.assertTrue(overlay_olean.is_file())

                # Pass 2: swap `.penalty` and `.effect` -> recompile into SAME overlay -> MUST fail closed!
                fixture_path.write_text(render_fixture(".effect", ".penalty"), encoding="utf-8", newline="\n")
                report_fail = nf.run_fast_verification(
                    fixture_mod,
                    root=ROOT,
                    worker_overlay=overlay_dir,
                    no_build=True,
                    include_co_owners=False,
                )
                self.assertEqual(report_fail["status"], "failed", msg=json.dumps(report_fail, ensure_ascii=False))
                self.assertEqual(len(report_fail["projectionFailures"]), 2)
                for failure in report_fail["projectionFailures"]:
                    self.assertFalse(failure["passed"])
                    self.assertIn("recordSelectionUnresolved", failure["diagnosis"])
                self.assertFalse(lake_olean.exists())
            finally:
                if fixture_path.exists():
                    fixture_path.unlink()


if __name__ == "__main__":
    unittest.main()
