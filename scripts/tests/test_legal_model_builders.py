"""End-to-end hygiene, Conformance, Discovery, Adapter, and fail-closed tests for CnLaw.Kernel.LegalModel.Builders."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import sync_registry  # noqa: E402
from verification.verify import strip_lean_comments_and_strings  # noqa: E402

BUILDERS_PATH = ROOT / "CnLaw/Kernel/LegalModel/Builders.lean"
FIXTURE_MODULE = "CnLaw.Semantics.Shared.BuildersArchitectureFixture"


def _to_wsl_path(path: Path) -> str:
    resolved = path.resolve()
    posix = resolved.as_posix()
    if len(posix) >= 2 and posix[1] == ":":
        return f"/mnt/{posix[0].lower()}{posix[2:]}"
    return posix


class _LeanRunner:
    """Execute pinned Lake/Lean natively when on PATH, or via WSL Ubuntu on Windows hosts."""

    def __init__(self, mode: str, wsl_distro: str | None = None) -> None:
        self.mode = mode
        self.wsl_distro = wsl_distro

    @classmethod
    def detect(cls) -> "_LeanRunner | None":
        if shutil.which("lake") and shutil.which("lean"):
            return cls("native")
        if os.name == "nt" and shutil.which("wsl"):
            for distro in ("Ubuntu", None):
                prefix = ["wsl", "-d", distro] if distro else ["wsl"]
                probe = subprocess.run(
                    [*prefix, "bash", "-lc", 'export PATH="$HOME/.elan/bin:$PATH"; command -v lake && command -v lean'],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                )
                if probe.returncode == 0:
                    return cls("wsl", distro)
        return None

    def path(self, host_path: Path) -> str:
        return _to_wsl_path(host_path) if self.mode == "wsl" else host_path.resolve().as_posix()

    def pathsep(self) -> str:
        return ":" if self.mode == "wsl" else os.pathsep

    def run(
        self,
        argv: list[str],
        *,
        extra_env: dict[str, str] | None = None,
        check: bool = False,
    ) -> subprocess.CompletedProcess[str]:
        if self.mode == "native":
            env = os.environ.copy()
            if extra_env:
                env.update(extra_env)
            return subprocess.run(
                argv,
                cwd=ROOT,
                env=env,
                check=check,
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
        prefix = ["wsl", "-d", self.wsl_distro] if self.wsl_distro else ["wsl"]
        exports = ['export PATH="$HOME/.elan/bin:$PATH"']
        for key, value in (extra_env or {}).items():
            exports.append(f"export {key}={shlex.quote(value)}")
        cmd_str = " ".join(shlex.quote(arg) for arg in argv)
        script = f"{'; '.join(exports)}; cd {shlex.quote(_to_wsl_path(ROOT))} && {cmd_str}"
        return subprocess.run(
            [*prefix, "bash", "-lc", script],
            cwd=ROOT,
            check=check,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )


HANDWRITTEN_ART82_SLICE = """
@[legal_model] def assistsPresident (helper recipient : Office) : Bool :=
  helper == .vicePresident && recipient == .president

@[legal_model] def viceAssistanceModelBinding : CnLaw.LegalModel (Office → Office → Bool) :=
  ⟨{ source := (fixtureFamily.source .v2018 (.ordinary 82) "1" "中华人民共和国副主席协助主席工作。"),
     methods := [.literal]
     conclusion := "副主席协助主席工作。"
     scopeNote := "协助并非自动代行职权。" },
   assistsPresident⟩

@[legal_model] def assistantOffice : CnLaw.LegalModel (List Office) :=
  ⟨viceAssistanceModelBinding.reading, [.vicePresident]⟩

@[legal_model] def assistantOfficeMapping : CnLaw.LegalModel.EnumerationMapping assistantOffice :=
  { entries := [("中华人民共和国副主席", [.vicePresident])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[norm_projection] def assistantOfficeProjection : CnLaw.LegalModel.EnumerationProjection assistantOffice :=
  { relation := .duty
    focus := .subject "协助主席工作"
    prerequisites := []
    decode := assistantOfficeMapping.decode
    auditModelOmissions := true }

@[legal_model] def assistantDuty : CnLaw.LegalModel (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × Office)) :=
  ⟨viceAssistanceModelBinding.reading,
    ([Office.president].filter (assistsPresident .vicePresident)).map (fun o => (.assist, o))⟩

@[legal_model] def assistantDutyMapping : CnLaw.LegalModel.EnumerationMapping assistantDuty :=
  { entries := [("协助主席工作", [(.assist, .president)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[norm_projection] def assistantDutyProjection : CnLaw.LegalModel.EnumerationProjection assistantDuty :=
  { relation := .duty
    actor := "中华人民共和国副主席"
    prerequisites := []
    decode := assistantDutyMapping.decode
    wrongActors := ["中华人民共和国主席"]
    auditModelOmissions := true }
""".strip()

BUILDERS_ART82_SLICE = """
@[legal_model] def assistsPresident (helper recipient : Office) : Bool :=
  helper == .vicePresident && recipient == .president
@[legal_model] def viceAssistanceModelBinding :=
  fixtureFamily.literalModel .v2018 82 "1" "中华人民共和国副主席协助主席工作。"
    "副主席协助主席工作。" "协助并非自动代行职权。" assistsPresident
@[legal_model] def assistantOffice := viceAssistanceModelBinding.withExpected [Office.vicePresident]
@[legal_model] def assistantOfficeMapping := assistantOffice.mapSingle "中华人民共和国副主席"
@[norm_projection] def assistantOfficeProjection := assistantOfficeMapping.subject .duty "协助主席工作"
@[legal_model] def assistantDuty := viceAssistanceModelBinding.withExpected
  (([Office.president].filter (assistsPresident .vicePresident)).map
    (fun o => (CnLaw.Semantics.Shared.ActionVocabulary.Action.assist, o)))
@[legal_model] def assistantDutyMapping := assistantDuty.mapSingleExplicit "协助主席工作" [(.assist, .president)]
@[norm_projection] def assistantDutyProjection :=
  assistantDutyMapping.statement .duty "中华人民共和国副主席" (wrongActors := ["中华人民共和国主席"])
""".strip()


class LegalModelBuildersHygieneTest(unittest.TestCase):
    def test_builders_file_encoding_imports_and_zero_compromise_hygiene(self) -> None:
        self.assertTrue(BUILDERS_PATH.is_file(), f"Missing {BUILDERS_PATH}")
        raw = BUILDERS_PATH.read_bytes()
        self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), "UTF-8 BOM is forbidden")
        self.assertNotIn(b"\r", raw, "CRLF line endings are forbidden")

        source = raw.decode("utf-8")
        cleaned = strip_lean_comments_and_strings(source)
        self.assertIsNone(
            re.search(r"\b(sorry|admit|native_decide|maxRecDepth)\b", cleaned),
            "Builders.lean must contain zero sorry/admit/native_decide/maxRecDepth",
        )
        self.assertNotIn(
            "#guard",
            cleaned,
            "Builders.lean under CnLaw/ must use anonymous `example` instead of `#guard` for CnLawNormVerify.Inventory compatibility",
        )
        self.assertIsNone(
            re.search(r"(?:^|\s)(?:(?:private|protected|noncomputable|@\[[^\]]*\])\s+)*axiom\s+", cleaned),
            "Builders.lean must declare zero custom axioms",
        )

        imports = re.findall(r"^\s*import\s+(\S+)", cleaned, flags=re.MULTILINE)
        self.assertTrue(imports, "Expected Kernel imports in Builders.lean")
        for mod in imports:
            self.assertTrue(
                mod.startswith("CnLaw.Kernel."),
                f"Builders.lean must depend strictly on CnLaw.Kernel.*, got {mod!r}",
            )

        # Invariant #5 (Conformance literalSourceIdentities): Builders.lean must NEVER construct
        # Provision.mk (.registered ...) or Edition.Reference.mk from raw string law IDs.
        for forbidden in ("LawIdentity.registered", ".registered", "Provision.mk", "Reference.mk"):
            self.assertNotIn(
                forbidden,
                cleaned,
                f"Builders.lean must not wrap raw law-ID construction ({forbidden})",
            )

        # Internal helper lemmas stay private so CnLaw/AxiomAudit.lean hotspot is untouched.
        self.assertEqual(sync_registry.scan_public_theorems_in_source(source), [])
        self.assertIn("CnLaw.Kernel.LegalModel.Builders", sync_registry.discover_cnlaw_modules(ROOT))

    def test_boilerplate_line_reduction_ratio(self) -> None:
        old_lines = [line for line in HANDWRITTEN_ART82_SLICE.splitlines() if line.strip()]
        new_lines = [line for line in BUILDERS_ART82_SLICE.splitlines() if line.strip()]
        reduction = 1.0 - (len(new_lines) / len(old_lines))
        self.assertGreaterEqual(
            reduction,
            0.55,
            f"Expected >=55% non-blank line reduction, got {reduction:.1%} ({len(old_lines)} -> {len(new_lines)})",
        )


class LegalModelBuildersLeanVerificationTest(unittest.TestCase):
    runner: _LeanRunner | None = None
    lean_path: str = ""

    @classmethod
    def setUpClass(cls) -> None:
        cls.runner = _LeanRunner.detect()
        if cls.runner is None:
            raise unittest.SkipTest("No native or WSL lake/lean toolchain found")
        cls.runner.run(
            [
                "lake",
                "build",
                "CnLaw.Kernel.LegalModel.Builders",
                "CnLaw.Kernel.LegalModel.Attributes",
                "CnLawNormVerify.Conformance",
                "CnLawNormVerify.Discovery",
                "CnLawNormVerify.Adapter",
                "CnLawNormVerify.Inventory",
            ],
            check=True,
        )
        cls.lean_path = cls.runner.path(ROOT / ".lake/build/lib/lean")

    def _run_isolated_semantics(self, body: str, *, discover: bool = False) -> subprocess.CompletedProcess[str]:
        assert self.runner is not None
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / (FIXTURE_MODULE.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            for entry in (ROOT / ".lake/build/lib/lean/CnLaw").iterdir():
                if entry.name != "Semantics":
                    dest = root / "CnLaw" / entry.name
                    try:
                        dest.symlink_to(entry, target_is_directory=entry.is_dir())
                    except OSError:
                        if entry.is_dir():
                            shutil.copytree(entry, dest)
                        else:
                            dest.parent.mkdir(parents=True, exist_ok=True)
                            shutil.copy2(entry, dest)
            action_source = ROOT / ".lake/build/lib/lean/CnLaw/Semantics/Shared/ActionVocabulary.olean"
            action_dest = source.parent / "ActionVocabulary.olean"
            try:
                action_dest.symlink_to(action_source)
            except OSError:
                shutil.copy2(action_source, action_dest)

            header = (
                "import CnLaw.Kernel.LegalModel.Attributes\n"
                "import CnLaw.Kernel.LegalModel.Builders\n"
                "import CnLaw.Semantics.Shared.ActionVocabulary\n"
                "import CnLaw.Generated.ValidityEvents\n"
                "open CnLaw CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel CnLaw.Organization\n"
            )
            source.write_text(header + body + "\n", encoding="utf-8", newline="\n")
            compile_res = self.runner.run(
                [
                    "lake",
                    "env",
                    "lean",
                    "--root=" + self.runner.path(root),
                    "-o",
                    self.runner.path(source.with_suffix(".olean")),
                    self.runner.path(source),
                ]
            )
            if compile_res.returncode != 0:
                return compile_res

            driver = root / "Audit.lean"
            if discover:
                driver_src = f"import {FIXTURE_MODULE}\nimport CnLawNormVerify.Discovery\n#eval discoverNormVerify\n"
            else:
                driver_src = (
                    f"import {FIXTURE_MODULE}\n"
                    "import CnLawNormVerify.Conformance\n"
                    f'#eval auditSemantics ["{FIXTURE_MODULE}"] {json.dumps(self.runner.path(root))} false true\n'
                )
            driver.write_text(driver_src, encoding="utf-8", newline="\n")
            combined_path = self.runner.path(root) + self.runner.pathsep() + self.lean_path
            return self.runner.run(["lean", self.runner.path(driver)], extra_env={"LEAN_PATH": combined_path})

    def test_conformance_discovery_and_adapter_parity_across_all_builders(self) -> None:
        fixture = f"""
namespace BuildersProbe

inductive FixtureEdition where
  | v2018
  deriving DecidableEq, Repr

@[legal_edition_family]
def fixtureFamily : CnLaw.Edition.Family FixtureEdition where
  instrument := "synthetic_builders_statute"
  registered := [(.v2018, ⟨⟨"synthetic_builders_statute", "2018-03-11"⟩, "合成测试规范"⟩)]
  nonempty := by decide
  sameInstrument := by decide
  uniqueKeys := by decide
  uniqueValues := by decide

@[legal_model, legal_non_action]
inductive Office where
  | president | vicePresident
  deriving DecidableEq, Repr

@[legal_model, legal_non_action]
inductive District where
  | province | municipality | dividedCity
  deriving DecidableEq, Repr

@[legal_model, legal_action]
inductive LocalAct where
  | reviewPlan | approvePlan | passResolution
  deriving DecidableEq, Repr

-- 1. Organ identity & category using IdentityNames.single and IdentityNames.ofList
@[legal_model] def assemblyOrg : OrgId := ⟨"synthetic.builders.assembly"⟩
@[legal_model] def assemblyIdentity :=
  fixtureFamily.literalModel .v2018 1 "1" "合成全国大会（简称大会）行使职权。"
    "确立合成全国大会身份。" "仅测试夹具。" assemblyOrg
@[legal_model, legal_organization] def assemblyNames :=
  IdentityNames.ofList assemblyIdentity ["合成全国大会", "大会"] (sourceSubject := true)

@[legal_model] def localCongressCat : OrgType := ⟨"synthetic.builders.local_congress"⟩
@[legal_model] def localCongressIdentity :=
  fixtureFamily.literalModel .v2018 2 "1" "地方代表机关分为省级与市级。"
    "确立地方代表机关类别。" "仅测试夹具。" localCongressCat
@[legal_model, legal_organization] def localCongressNames :=
  IdentityNames.single localCongressIdentity "地方代表机关"

-- 2. Rewritten Art. 82 slice using Family.literalModel, withExpected, mapSingle, mapSingleExplicit, subject, statement
{BUILDERS_ART82_SLICE}

-- 3. Atom mapping + permutation + uniformOrgType + decodeSplit
@[legal_model] def indirectDistricts : List District := [.dividedCity, .province, .municipality]
@[legal_model] def districtScope :=
  fixtureFamily.literalModel .v2018 97 "1" "省、直辖市、设区的市的地方代表机关由下一级选举。"
    "三类层级间接选举。" "仅测试夹具。" indirectDistricts
@[legal_model] def districtMapping :=
  districtScope.mapAtoms [("省", .province), ("直辖市", .municipality), ("设区的市的地方代表机关", .dividedCity)]
@[norm_projection] def districtProjection :=
  districtMapping.subject .procedure "由下一级选举"
    (decode := districtMapping.decodeSplit "、" (suf := "的地方代表机关"))

-- 4. Organization reference reuse via uniformOrgId on mapped canonical name
@[legal_model, legal_non_action]
inductive OrganRole where | assemblyRole deriving DecidableEq, Repr
@[legal_model] def roleScope :=
  LegalModel.ofAtoms
    (Reading.literal (fixtureFamily.source .v2018 3 "1" "合成全国大会审议报告。") "角色切片。" "仅测试夹具。")
    [("合成全国大会", OrganRole.assemblyRole)]
@[legal_model] def roleMapping := roleScope.mapAtoms [("合成全国大会", OrganRole.assemblyRole)]
@[legal_model, legal_organization_use] def roleOrgRefs := roleMapping.uniformOrgId assemblyOrg
@[norm_projection] def roleProjection := roleMapping.subject .authority "审议报告"

-- 5. Action model + ofEntries/mapEntries + atSource + withRelatedSources shared action adapter + multi-combinator projections
@[legal_model] def actAllowed (a : LocalAct) (authorized : Bool) : Bool :=
  match a with
  | .reviewPlan | .approvePlan => authorized
  | .passResolution => authorized

@[legal_model] def actRuleBinding :=
  fixtureFamily.literalModel .v2018 99 "1"
    "地方代表机关依照法定权限，通过决议，审查和批准建设计划。"
    "依法通过决议并审查批准计划。" "仅测试夹具。" actAllowed

@[legal_model] def actScope :=
  LegalModel.ofEntries actRuleBinding.reading
    [("依照法定权限，通过决议", [LocalAct.passResolution]),
     ("审查和批准建设计划", [LocalAct.reviewPlan, LocalAct.approvePlan])]
@[legal_model] def actMapping :=
  actScope.mapEntries
    [("依照法定权限，通过决议", [LocalAct.passResolution]),
     ("审查和批准建设计划", [LocalAct.reviewPlan, LocalAct.approvePlan])]
@[norm_projection] def actHeadTailProj :=
  actMapping.statement .authority "地方代表机关"
    (prerequisites := ["依照法定权限"])
    (decode := actMapping.decodeHeadTail "，" "依照法定权限，")

@[legal_model] def subClauseActScope :=
  actRuleBinding.atSource
    (fixtureFamily.source .v2018 99 "2" "地方代表机关在闭会前审查和批准建设计划。")
    [LocalAct.reviewPlan, LocalAct.approvePlan]
    (conclusion := "第二款计划审查批准。")
@[legal_model] def subClauseActMapping :=
  subClauseActScope.mapSingle "地方代表机关在闭会前审查和批准建设计划"
@[norm_projection] def subClauseActProj :=
  subClauseActMapping.statement .authority "地方代表机关"
    (decode := subClauseActMapping.decodeWrapped "地方代表机关在闭会前")

@[legal_model] def localActAdapter :
    LegalModel (LocalAct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  actRuleBinding.withRelatedSources
    [(subClauseActScope.reading.source, "第二款关联动作。")]
    (fun
      | .reviewPlan => [.examine]
      | .approvePlan => [.approve]
      | .passResolution => [.pass])

-- 6. Theorem tracing directly to bound model built via Builders
theorem assists_iff (a b : Office) :
    assistsPresident a b = true ↔ a = .vicePresident ∧ b = .president := by
  cases a <;> cases b <;> decide

end BuildersProbe
"""
        conformance = self._run_isolated_semantics(fixture, discover=False)
        self.assertEqual(conformance.returncode, 0, conformance.stdout + conformance.stderr)
        self.assertIn(f"ARCHITECTURE PASS {FIXTURE_MODULE}: 0 issue(s)", conformance.stdout)

        discovery = self._run_isolated_semantics(fixture, discover=True)
        self.assertEqual(discovery.returncode, 0, discovery.stdout + discovery.stderr)
        rows = [json.loads(line) for line in discovery.stdout.splitlines() if line.startswith("{")]
        by_decl = {
            row["declaration"].split(".")[-1]: row
            for row in rows
            if row.get("directModel")
        }
        for name in (
            "viceAssistanceModelBinding",
            "assistantOffice",
            "assistantDuty",
            "districtScope",
            "roleScope",
            "actRuleBinding",
            "actScope",
            "subClauseActScope",
        ):
            self.assertIn(name, by_decl)
            self.assertEqual(by_decl[name]["reading"], "declared")

        self.assertEqual(
            by_decl["assistantOffice"]["enumerationMappings"],
            ["BuildersProbe.assistantOfficeMapping"],
        )
        self.assertEqual(
            by_decl["assistantOffice"]["enumerationProjections"],
            ["BuildersProbe.assistantOfficeProjection"],
        )
        self.assertEqual(
            by_decl["assistantDuty"]["enumerationMappings"],
            ["BuildersProbe.assistantDutyMapping"],
        )
        self.assertEqual(
            by_decl["assistantDuty"]["enumerationProjections"],
            ["BuildersProbe.assistantDutyProjection"],
        )
        self.assertEqual(
            by_decl["districtScope"]["enumerationProjections"],
            ["BuildersProbe.districtProjection"],
        )
        self.assertIn("BuildersProbe.Office", by_decl["viceAssistanceModelBinding"]["modelTypes"])
        self.assertIn("BuildersProbe.assistsPresident", by_decl["viceAssistanceModelBinding"]["models"])

    def test_adapter_projection_regressions_execute_cleanly_on_builders(self) -> None:
        assert self.runner is not None
        adapter_driver = """
import CnLaw.Kernel.LegalModel.Builders
import CnLawNormVerify.Adapter

open CnLaw CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel CnLawNormVerify

inductive Qual where | voter | age45 | citizen deriving DecidableEq, Repr

def qualSource : SourceText :=
  ⟨⟨.registered "fixture", "2020-01-01", .ordinary 79, "2"⟩,
   "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为主席。"⟩

def qualModel : LegalModel (List Qual) :=
  LegalModel.ofEntries
    (Reading.literal qualSource "三项资格合取。" "仅合成回归。")
    [("有选举权和被选举权的", [.voter]), ("年满四十五周岁的", [.age45]), ("中华人民共和国公民", [.citizen])]

def qualMapping :=
  qualModel.mapEntries
    [("有选举权和被选举权的", [.voter]), ("年满四十五周岁的", [.age45]), ("中华人民共和国公民", [.citizen])]

def qualProjection :=
  qualMapping.subject .permission "可以被选为主席"
    (prerequisites := ["有选举权和被选举权", "年满四十五周岁", "中华人民共和国公民"])
    (quantityConstraint := some "年满四十五周岁")
    (decode := qualMapping.decodeChain ["有选举权和被选举权的", "年满四十五周岁的"])

def qualSec : Sec :=
  { id := "fixture#79", lawId := "fixture", articleNo := 79, status := .inForce, subs := [("2", .inForce)] }

def qualRecord : Norm :=
  { kind := .permission
    who := "有选举权和被选举权的年满四十五周岁的中华人民共和国公民"
    what := "可以被选为主席"
    cond := ["有选举权和被选举权", "年满四十五周岁", "中华人民共和国公民"]
    amt := "年满四十五周岁"
    quote := qualSource.quotation }

def qualSnapshot : Snapshot :=
  { law := "fixture", edition := "2020-01-01", items := [⟨⟨qualSec, "2", some 0⟩, [qualRecord], true⟩] }

#guard (enumerationProjectionRegressions qualModel qualProjection qualSnapshot).all id
#guard (articleRecordCoverage qualSnapshot (.ordinary 79)
  (enumerationEvidence qualModel qualProjection qualSnapshot)).map RecordCoverageRow.coverage ==
  [.enumerationProjection]

-- Intro heading projection via Builders
def introSource : SourceText :=
  ⟨⟨.registered "fixture", "2020-01-01", .ordinary 62, "1"⟩, "全国大会行使下列职权："⟩
def introModel : LegalModel (List Nat) :=
  introSource.literalModel "统领句。" "仅合成回归。" [1]
def introMap := introModel.mapSingle "全国大会行使下列职权："
def introProj := introMap.intro .authority "全国大会" "行使下列职权："
def introSec : Sec :=
  { id := "fixture#62", lawId := "fixture", articleNo := 62, status := .inForce, subs := [("1", .inForce)] }
def introSnap : Snapshot :=
  { law := "fixture", edition := "2020-01-01",
    items := [⟨⟨introSec, "1", some 0⟩,
      [{ kind := .power, who := "全国大会", what := "修改章程", quote := "（一）修改章程；" }], true⟩] }
#guard (enumerationProjectionRegressions introModel introProj introSnap).all id

-- Full fail-closed decode combinator matrix (all 24 positive & negative cases)
def sampleSource : SourceText :=
  ⟨⟨.pending "builders_self_test" "测试规范", "2026-01-01", .ordinary 1, "1"⟩,
   "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。"⟩
def longSingleModel : LegalModel (List Nat) :=
  sampleSource.literalModel "长引文单词项测试" "仅自检" [1, 2, 3, 4, 5, 6]
def longSingleMap : EnumerationMapping longSingleModel :=
  longSingleModel.mapSingle "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告"
def multiEntryReading :=
  Reading.literal sampleSource "多词项测试" "仅自检"
    (supporting := [.related sampleSource "同条关联自检"])
def multiEntryModel : LegalModel (List Nat) :=
  LegalModel.ofEntries multiEntryReading [("甲", [1, 2]), ("乙", [3]), ("丙", [4])]
def multiEntryMap : EnumerationMapping multiEntryModel :=
  multiEntryModel.mapEntries [("甲", [1, 2]), ("乙", [3]), ("丙", [4])]
def permutedModel : LegalModel (List Nat) :=
  multiEntryModel.withExpected [3, 1, 2]
def permutedAtomsMap : EnumerationMapping permutedModel :=
  permutedModel.mapAtoms [("一", 1), ("二", 2), ("三", 3)]

#guard (multiEntryModel.atSource sampleSource [1]).reading.supporting.isEmpty
#guard longSingleMap.decode "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告" == some [1, 2, 3, 4, 5, 6]
#guard multiEntryMap.decodeWrapped "甲" "" "" == none
#guard permutedAtomsMap.decodeWrapped "第" "" "" == none
#guard multiEntryMap.decodeWrapped "" "" "乙" == some [3]
#guard multiEntryMap.decodeStripped "前缀" "后缀" "" "" "前缀乙后缀" == some [3]
#guard multiEntryMap.decodeStripped "前缀" "后缀" "" "" "前缀后缀" == none
#guard multiEntryMap.decodeStripped "前缀" "后缀" "" "" "错缀乙后缀" == none
#guard multiEntryMap.decodeSplit "、" "" "" "甲、乙、丙" == some [1, 2, 3, 4]
#guard multiEntryMap.decodeSplit "、" "" "" "甲、未知、丙" == none
#guard multiEntryMap.decodeSplit "、" "" "" "" == none
#guard multiEntryMap.decodeStrippedSplit "、" "由" "组成" "" "" "由甲、乙组成" == some [1, 2, 3]
#guard multiEntryMap.decodeStrippedSplit "、" "由" "组成" "" "" "由组成" == none
#guard multiEntryMap.decodeExact "触发短语" "甲" "触发短语" == some [1, 2]
#guard multiEntryMap.decodeExact "触发短语" "甲" "其他短语" == none
#guard multiEntryMap.decodeExact "" "甲" "" == none
#guard multiEntryMap.decodeParts "和" ["", ""] "乙和丙" == some [3, 4]
#guard multiEntryMap.decodeParts "和" ["", ""] "乙和" == none
#guard multiEntryMap.decodeParts "和" ["", ""] "乙" == none
#guard multiEntryMap.decodeHeadTail "，" "甲" "" "，乙，丙" == none
#guard (permutedModel.mapAtoms [("前缀一", 1), ("二", 2), ("三", 3)]).decodeHeadTail "，" "前缀" "" "一，二，三" == some [1, 2, 3]
#guard (permutedModel.mapAtoms [("前缀一", 1), ("二", 2), ("三", 3)]).decodeHeadTail "，" "前缀" "" "一，未知" == none
#guard multiEntryMap.decodeChain ["甲", "乙"] "甲乙丙" == some [1, 2, 3, 4]
#guard multiEntryMap.decodeChain ["甲", "乙"] "甲乙" == none
#guard multiEntryMap.decodeChain ["甲", "乙"] "甲丙" == none
#guard multiEntryMap.decodeChain [] "甲" == none
"""
        with tempfile.TemporaryDirectory() as tmp:
            driver = Path(tmp) / "AdapterProbe.lean"
            driver.write_text(adapter_driver, encoding="utf-8", newline="\n")
            res = self.runner.run(["lake", "env", "lean", self.runner.path(driver)])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_native_inventory_accepts_builders_source_commands(self) -> None:
        assert self.runner is not None
        root_lit = json.dumps(self.runner.path(ROOT), ensure_ascii=False)
        audit_lit = json.dumps(self.runner.path(ROOT / "CnLaw/AxiomAudit.lean"), ensure_ascii=False)
        inventory_driver = (
            "import CnLaw.Kernel.LegalModel\n"
            "import CnLaw.Kernel.LegalModel.Builders\n"
            "import CnLawNormVerify.Inventory\n"
            "open Lean Elab Command\n"
            f"run_cmd CnLawAudit.collectInventory {root_lit} "
            "#[`CnLaw.Kernel.LegalModel, `CnLaw.Kernel.LegalModel.Builders] "
            f"{audit_lit} #[]\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            driver = Path(tmp) / "InventoryProbe.lean"
            driver.write_text(inventory_driver, encoding="utf-8", newline="\n")
            res = self.runner.run(["lake", "env", "lean", self.runner.path(driver)])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        payload = json.loads(res.stdout.strip().splitlines()[-1])
        builders_theorems = [
            row["name"]
            for row in payload["theorems"]
            if row["module"] == "CnLaw.Kernel.LegalModel.Builders"
        ]
        self.assertEqual(builders_theorems, [])

    def test_fail_closed_negative_controls_reject_invalid_builders(self) -> None:
        base_prefix = """
namespace NegativeProbe
@[legal_model, legal_non_action] inductive Item where | a | b deriving DecidableEq
@[legal_model] def src : SourceText :=
  ⟨⟨.pending "neg_probe" "Negative Fixture", "2020-01-01", 1, "1"⟩, "原文包含甲与乙。"⟩
"""
        # 1. Empty conclusion in SourceText.literalModel fails Conformance readingCompleteness
        empty_conclusion = self._run_isolated_semantics(
            base_prefix
            + """
@[legal_model] def m := src.literalModel "" "有效边界" [Item.a, Item.b]
@[legal_model] def mp := m.mapAtoms [("甲", Item.a), ("乙", Item.b)]
end NegativeProbe
"""
        )
        self.assertNotEqual(empty_conclusion.returncode, 0)
        self.assertIn("incomplete interpretation/source", empty_conclusion.stdout)

        # 2. Term absent from source quotation fails Conformance sourceTermsPresent
        missing_quote_term = self._run_isolated_semantics(
            base_prefix
            + """
@[legal_model] def m := src.literalModel "结论" "边界" [Item.a, Item.b]
@[legal_model] def mp := m.mapAtoms [("甲", Item.a), ("不存在的词", Item.b)]
end NegativeProbe
"""
        )
        self.assertNotEqual(missing_quote_term.returncode, 0)
        self.assertIn("canonical terms missing from model quotation", missing_quote_term.stdout)

        # 3. Unmapped inductive constructor fails Conformance constructor slice audit
        unmapped_ctor = self._run_isolated_semantics(
            base_prefix
            + """
@[legal_model] def m := src.literalModel "结论" "边界" [Item.a]
@[legal_model] def mp := m.mapSingle "甲"
end NegativeProbe
"""
        )
        self.assertNotEqual(unmapped_ctor.returncode, 0)
        self.assertIn("Item.b: missing source-bound enumeration constructor mapping", unmapped_ctor.stdout)

        # 4. Compile-time kernel rejection when mapSingleExplicit omits an expected value
        incomplete_explicit = self._run_isolated_semantics(
            base_prefix
            + """
@[legal_model] def m := src.literalModel "结论" "边界" [Item.a, Item.b]
@[legal_model] def mp := m.mapSingleExplicit "甲与乙" [Item.a]
end NegativeProbe
"""
        )
        self.assertNotEqual(incomplete_explicit.returncode, 0)

        # 5. Compile-time kernel rejection when mapSingle receives an empty term
        empty_term = self._run_isolated_semantics(
            base_prefix
            + """
@[legal_model] def m := src.literalModel "结论" "边界" [Item.a, Item.b]
@[legal_model] def mp := m.mapSingle ""
end NegativeProbe
"""
        )
        self.assertNotEqual(empty_term.returncode, 0)

        # 6. Raw literal registered identity passed into SourceText.literalModel is still caught
        # by Conformance.literalSourceIdentities when a centralized Edition.Family exists.
        bypass_family = self._run_isolated_semantics(
            """
namespace BypassProbe
inductive Ed where | v1 deriving DecidableEq
@[legal_edition_family]
def fam : CnLaw.Edition.Family Ed where
  instrument := "synthetic_central_law"
  registered := [(.v1, ⟨⟨"synthetic_central_law", "2020-01-01"⟩, "合成集中登记法"⟩)]
  nonempty := by decide
  sameInstrument := by decide
  uniqueKeys := by decide
  uniqueValues := by decide

@[legal_model] def bypassed :=
  (⟨⟨.registered "synthetic_central_law", "2020-01-01", 1, "1"⟩, "条文原文。"⟩ : SourceText).literalModel
    "结论" "边界" (1 : Nat)
end BypassProbe
"""
        )
        self.assertNotEqual(bypass_family.returncode, 0)
        self.assertIn("use the centralized edition family instead of a literal source identity", bypass_family.stdout)


if __name__ == "__main__":
    unittest.main()
