#!/usr/bin/env python3
"""Stage 4 cross-level cascade & hierarchy audit (#454, Stacked PR 4/4).

Synthesizes committed outputs across all three normative tiers already pinned on
`main` (zero external network, zero LLM, zero edits to global hotspots):

1. Tier 1 — National Laws (`results/national_310/`, `reports/national_300_skeleton_index.json`)
2. Tier 2 — State Council Administrative Regulations (`corpus/catalog/admin_regulations_lock.json`,
   `results/admin_regs/`, `results/admin_regs_z3/z3_findings.json`)
3. Tier 3 — SPC / SPP Judicial Interpretations (`results/ji_static_audit/`,
   `results/ji_authority/`, `results/judicial_links/`, `results/edition_links/alignments.jsonl`)

Generates strictly isolated, deterministic, offline-verifiable artifacts:
  - `results/cross_level_cascade/summary.json`
  - `results/cross_level_cascade/anchor_timeline.json`
  - `results/cross_level_cascade/cascade_items.jsonl`
  - `reports/cross_level_cascade_audit.md`
  - `reports/expert_review_packets/cross_level/{README.md,01_..10_*.md}`
  - `CnLaw/Generated/CrossLevelCascadeAudit.lean`

Usage:
  python scripts/cross_level_cascade_audit.py --write
  python scripts/cross_level_cascade_audit.py --check
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import sync_registry  # noqa: E402

SCHEMA_VERSION = "cnlaw.cross_level_cascade.v1"
AS_OF_DATE = "2026-12-12"
AS_OF_INT = 20261212
PINNED_MIRROR_COMMIT = "8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f"

# Upstream committed artifacts pinned by SHA-256 (offline consistency checked on --check).
UPSTREAM_INPUT_PATHS: dict[str, str] = {
    "national_skeleton_index": "reports/national_300_skeleton_index.json",
    "national_310_summary": "results/national_310/summary.json",
    "national_310_faults": "results/national_310/faults.jsonl",
    "admin_regs_lock": "corpus/catalog/admin_regulations_lock.json",
    "admin_regs_summary": "results/admin_regs/summary.json",
    "admin_regs_faults": "results/admin_regs/faults.jsonl",
    "admin_regs_z3_findings": "results/admin_regs_z3/z3_findings.json",
    "admin_regs_version_regression": "results/admin_regs/version_regression.json",
    "ji_static_summary": "results/ji_static_audit/summary.json",
    "ji_static_faults": "results/ji_static_audit/faults.jsonl",
    "ji_authority_summary": "results/ji_authority/summary.json",
    "ji_authority_records": "results/ji_authority/records.jsonl",
    "ji_authority_crosswalk": "results/ji_authority/authority_crosswalk.json",
    "judicial_links_summary": "results/judicial_links/summary.json",
    "judicial_links_sources": "results/judicial_links/sources.jsonl",
    "judicial_links_citations": "results/judicial_links/citations.jsonl",
    "edition_links_alignments": "results/edition_links/alignments.jsonl",
}

OUT_RESULTS_DIR = ROOT / "results" / "cross_level_cascade"
OUT_SUMMARY_PATH = OUT_RESULTS_DIR / "summary.json"
OUT_TIMELINE_PATH = OUT_RESULTS_DIR / "anchor_timeline.json"
OUT_ITEMS_PATH = OUT_RESULTS_DIR / "cascade_items.jsonl"
OUT_REPORT_PATH = ROOT / "reports" / "cross_level_cascade_audit.md"
OUT_PACKETS_DIR = ROOT / "reports" / "expert_review_packets" / "cross_level"
OUT_LEAN_PATH = ROOT / "CnLaw" / "Generated" / "CrossLevelCascadeAudit.lean"
LEAN_MODULE = "CnLaw.Generated.CrossLevelCascadeAudit"

# Official 9 NPC legal departments plus explicit unassigned bucket (zero guesswork).
DEPARTMENT_SLOTS: tuple[tuple[str, str, str], ...] = (
    ("宪法", "Constitution", "01_constitution.md"),
    ("宪法相关法", "Constitutional", "02_constitutional_related.md"),
    ("民法商法", "CivilCommercial", "03_civil_commercial.md"),
    ("行政法", "Administrative", "04_administrative.md"),
    ("经济法", "Economic", "05_economic.md"),
    ("社会法", "Social", "06_social.md"),
    ("生态环境法", "Ecology", "07_ecological_environment.md"),
    ("刑法", "Criminal", "08_criminal.md"),
    ("诉讼与非诉讼程序法", "Procedural", "09_procedural.md"),
    ("跨部门或未标唯一上位法", "CrossDepartmentUnassigned", "10_cross_department_unassigned.md"),
)
UNASSIGNED_DEPT = "跨部门或未标唯一上位法"
DEPT_FILENAME_BY_ZH: dict[str, str] = {zh: fn for zh, _, fn in DEPARTMENT_SLOTS}
DEPT_ORDER: dict[str, int] = {zh: idx for idx, (zh, _, _) in enumerate(DEPARTMENT_SLOTS)}

TIERS: tuple[str, ...] = ("national_law", "admin_regulation", "judicial_interpretation")
TIER_LABELS_ZH: dict[str, str] = {
    "national_law": "全国性法律",
    "admin_regulation": "国务院行政法规",
    "judicial_interpretation": "两高司法解释",
}

CATEGORIES: tuple[str, ...] = (
    "repeal_cascade_lag",
    "amendment_dangling_ref",
    "period_limitation_clash",
    "stale_institution_residual",
    "cross_tier_definition_divergence",
    "repealed_source_historical_ref",
    "frozen_baseline_status_lag",
)
CATEGORY_LABELS_ZH: dict[str, str] = {
    "repeal_cascade_lag": "上位法废止级联滞后（refToInactive，已剔除已知已废止来源解释）",
    "amendment_dangling_ref": "上位法修订条号/款项断链（danglingRef，已剔除已知已废止来源解释）",
    "period_limitation_clash": "复议/起诉期数值下界对照（Z3/Lean 给定期限输入算术见证，适用待核）",
    "stale_institution_residual": "机构改革失效名称残留（staleName）",
    "cross_tier_definition_divergence": "跨层级/跨法定义差异候选（conflictingDefinition）",
    "repealed_source_historical_ref": "已知已废止历史司法解释中的旧法引用（非现行级联滞后）",
    "frozen_baseline_status_lag": "冻结镜像基线已知官方废止残留（status erratum）",
}

# Canonical repeal/codification anchor metadata (strictly anchored to official repealing instruments).
REPEAL_ANCHORS: dict[str, dict[str, Any]] = {
    "eco_code_2026": {
        "anchor_id": "eco_code_2026",
        "anchor_kind": "statutory_codification_repeal",
        "effective_date": "2026-08-15",
        "effective_int": 20260815,
        "title_zh": "《中华人民共和国生态环境法典》施行（第1242条废止10部单行环保法）",
        "repealing_instrument": "《中华人民共和国生态环境法典》第1242条",
        "department": "生态环境法",
        "repealed_short_titles": (
            "环境保护法",
            "水污染防治法",
            "大气污染防治法",
            "海洋环境保护法",
            "固体废物污染环境防治法",
            "环境影响评价法",
            "噪声污染防治法",
            "土壤污染防治法",
            "清洁生产促进法",
            "放射性污染防治法",
        ),
    },
    "civil_code_2021": {
        "anchor_id": "civil_code_2021",
        "anchor_kind": "statutory_codification_repeal",
        "effective_date": "2021-01-01",
        "effective_int": 20210101,
        "title_zh": "《中华人民共和国民法典》施行（第1260条废止9部单行民事法律）",
        "repealing_instrument": "《中华人民共和国民法典》第1260条",
        "department": "民法商法",
        "repealed_short_titles": (
            "婚姻法",
            "继承法",
            "民法通则",
            "收养法",
            "担保法",
            "合同法",
            "物权法",
            "侵权责任法",
            "民法总则",
        ),
    },
    "supervision_law_2018": {
        "anchor_id": "supervision_law_2018",
        "anchor_kind": "statutory_replacement_repeal",
        "effective_date": "2018-03-20",
        "effective_int": 20180320,
        "title_zh": "《中华人民共和国监察法》施行（第69条废止《行政监察法》）",
        "repealing_instrument": "《中华人民共和国监察法》第69条",
        "department": "宪法相关法",
        "repealed_short_titles": ("行政监察法",),
    },
    "business_tax_repeal_2017": {
        "anchor_id": "business_tax_repeal_2017",
        "anchor_kind": "admin_reg_repeal",
        "effective_date": "2017-11-19",
        "effective_int": 20171119,
        "title_zh": "国务院令第691号施行（废止《营业税暂行条例》）",
        "repealing_instrument": "国务院令第691号",
        "department": "经济法",
        "repealed_short_titles": ("营业税暂行条例",),
    },
    "female_labor_2012": {
        "anchor_id": "female_labor_2012",
        "anchor_kind": "admin_reg_repeal",
        "effective_date": "2012-04-28",
        "effective_int": 20120428,
        "title_zh": "《女职工劳动保护特别规定》施行（废止1988年《女职工劳动保护规定》）",
        "repealing_instrument": "《女职工劳动保护特别规定》",
        "department": "社会法",
        "repealed_short_titles": ("女职工劳动保护规定",),
    },
    "public_security_law_2006": {
        "anchor_id": "public_security_law_2006",
        "anchor_kind": "statutory_replacement_repeal",
        "effective_date": "2006-03-01",
        "effective_int": 20060301,
        "title_zh": "《中华人民共和国治安管理处罚法》施行（第119条废止《治安管理处罚条例》）",
        "repealing_instrument": "《中华人民共和国治安管理处罚法》第119条",
        "department": "行政法",
        "repealed_short_titles": ("治安管理处罚条例",),
    },
}

REPEALED_SHORT_TO_ANCHOR: dict[str, str] = {}
for _aid, _ainfo in REPEAL_ANCHORS.items():
    for _st in _ainfo["repealed_short_titles"]:
        REPEALED_SHORT_TO_ANCHOR[_st] = _aid

# Official institutional reform anchors for staleName hits.
INSTITUTION_REFORM_ANCHORS: dict[str, dict[str, Any]] = {
    "sc_reform_2018": {
        "anchor_id": "sc_reform_2018",
        "anchor_kind": "institutional_reform",
        "effective_date": "2018-03-17",
        "effective_int": 20180317,
        "title_zh": "2018年国务院机构改革方案（十三届全国人大一次会议批准，组建市场监管、生态环境、应急管理、自然资源、卫健及国地税合并）",
        "basis_ref": "2018-03-17 第十三届全国人民代表大会第一次会议《关于国务院机构改革方案的决定》",
    },
    "sc_reform_2023": {
        "anchor_id": "sc_reform_2023",
        "anchor_kind": "institutional_reform",
        "effective_date": "2023-05-18",
        "effective_int": 20230518,
        "title_zh": "2023年党和国家机构改革（2023-03-10 批准组建国家金融监督管理总局，2023-05-18 正式挂牌，不再保留银保监会）",
        "basis_ref": "2023-03-10 第十四届全国人民代表大会第一次会议《关于国务院机构改革方案的决定》；2023-05-18 国家金融监督管理总局挂牌",
    },
}

# Verified known officially repealed JIs still marked `live_active` in #1769/#2173 frozen 576 set.
# Kept strictly in Stage 4 official errata without mutating frozen #1769/#2173 artifacts.
# NOTE: This list records officially verified repeals discovered in Stage 4 audit and does NOT
# assert that all remaining 571 entries in the frozen mirror-filtered set are officially in force.
FROZEN_BASELINE_KNOWN_REPEALED_JIS: tuple[dict[str, Any], ...] = (
    {
        "record_id": "eda1324300e6",
        "anchor_event_id": "ip_criminal_ji_2025",
        "document_number": "法释〔2020〕10号",
        "repealed_on": "2025-04-26",
        "repealed_int": 20250426,
        "repealing_short_title": "侵犯知识产权刑事案件适用法律若干问题的解释（2025）",
        "repealing_instrument": "《最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释》（法释〔2025〕5号）第31条",
        "repealing_official_url": "https://www.court.gov.cn/zixun/xiangqing/463291.html",
        "sibling_repealed_record_id": "6f102c6897de",
        "successor_in_frozen_576_id": "",
        "primary_law_id": "cn_08_001",
    },
    {
        "record_id": "a1f065e3ab64",
        "anchor_event_id": "ip_criminal_ji_2025",
        "document_number": "法释〔2007〕6号",
        "repealed_on": "2025-04-26",
        "repealed_int": 20250426,
        "repealing_short_title": "侵犯知识产权刑事案件适用法律若干问题的解释（2025）",
        "repealing_instrument": "《最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释》（法释〔2025〕5号）第31条",
        "repealing_official_url": "https://www.court.gov.cn/zixun/xiangqing/463291.html",
        "sibling_repealed_record_id": "",
        "successor_in_frozen_576_id": "",
        "primary_law_id": "cn_08_001",
    },
    {
        "record_id": "3322cdf6b3ef",
        "anchor_event_id": "eco_tort_ji_2023",
        "document_number": "法释〔2015〕12号",
        "repealed_on": "2023-09-01",
        "repealed_int": 20230901,
        "repealing_short_title": "生态环境侵权责任纠纷案件适用法律若干问题的解释（2023）",
        "repealing_instrument": "《最高人民法院关于审理生态环境侵权责任纠纷案件适用法律若干问题的解释》（法释〔2023〕5号）第29条",
        "repealing_official_url": "https://www.court.gov.cn/zixun/xiangqing/408932.html",
        "sibling_repealed_record_id": "",
        "successor_in_frozen_576_id": "953047c9b726",
        "primary_law_id": "cn_07_001",
    },
    {
        "record_id": "f7b5b9df53ed",
        "anchor_event_id": "mineral_resources_ji_2026",
        "document_number": "法释〔2017〕12号（2020修正）",
        "repealed_on": "2026-02-01",
        "repealed_int": 20260201,
        "repealing_short_title": "矿产资源纠纷案件适用法律若干问题的解释（2026）",
        "repealing_instrument": "《最高人民法院关于审理矿产资源纠纷案件适用法律若干问题的解释》（法释〔2026〕2号）第23条",
        "repealing_official_url": "https://www.court.gov.cn/fabu/xiangqing/487001.html",
        "sibling_repealed_record_id": "",
        "successor_in_frozen_576_id": "a50ae5366978",
        "primary_law_id": "cn_07_005",
    },
    {
        "record_id": "23381085d8bf",
        "anchor_event_id": "ip_punitive_ji_2026",
        "document_number": "法释〔2021〕4号",
        "repealed_on": "2026-05-01",
        "repealed_int": 20260501,
        "repealing_short_title": "侵害知识产权民事纠纷案件适用惩罚性赔偿的解释（2026）",
        "repealing_instrument": "《最高人民法院关于审理侵害知识产权民事纠纷案件适用惩罚性赔偿的解释》（法释〔2026〕7号）第14条",
        "repealing_official_url": "https://www.court.gov.cn/zixun/xiangqing/497911.html",
        "sibling_repealed_record_id": "",
        "successor_in_frozen_576_id": "426f6acfcdfe",
        "primary_law_id": "cn_03_001",
    },
)

# Known mechanical false positives in upstream staleName scans (preserved for upstream count
# reconciliation, explicitly annotated so legal reviewers do not treat them as 2018 reform hits).
KNOWN_STALE_MECHANICAL_FALSE_POSITIVES: dict[tuple[str, str], str] = {
    ("results/admin_regs/faults.jsonl", "50c469f885fb"): (
        "上游机械扫描将 1983 年《海洋石油勘探开发环境保护管理条例》第4条第1款中的历史机关名"
        "「中华人民共和国城乡建设环境保护部」（1988 年已撤销）子串误匹配为 2018 年改革的「环境保护部」；"
        "保留记录以维持上游计数对账，但不作为 2018 年机构改革旧称实例。"
    ),
}

KNOWN_UPPER_LIMITATION_ANCHORS: dict[str, dict[str, Any]] = {
    "period-limitation-clash": {
        "anchor_id": "admin_reconsideration_law_2023",
        "anchor_kind": "upper_law_period_floor",
        "effective_date": "2024-01-01",
        "effective_int": 20240101,
        "title_zh": "《中华人民共和国行政复议法》第20条第1款（法定一般申请期限为六十日；法律规定超过六十日的从其规定）",
        "statutory_period_text": "六十日",
        "target_statute": "行政复议法",
        "department": "行政法",
        "upper_floor_days": 60,
    },
    "litigation-limitation-clash": {
        "anchor_id": "admin_litigation_law_2015",
        "anchor_kind": "upper_law_period_floor",
        "effective_date": "2015-05-01",
        "effective_int": 20150501,
        "title_zh": "《中华人民共和国行政诉讼法》第46条第1款（法定一般直接起诉期限为六个月；Z3/Lean 模型以 180 日作保守算术下界，法律另有规定的除外）",
        "statutory_period_text": "六个月（自然月计算；180 日仅为保守算术下界）",
        "target_statute": "行政诉讼法",
        "department": "诉讼与非诉讼程序法",
        "upper_floor_days": 180,
    },
}

BOOK_TITLE_RE = re.compile(r"《([^》]+)》")
DANGLING_PARA_RE = re.compile(r"第(\d+)条第(\d+)款[^。]*?仅有\s*(\d+)\s*款")
STALE_ORG_RE = re.compile(r"「([^」]+)」")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _no_duplicate_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON object key detected: {k!r}")
        out[k] = v
    return out


def _strict_json_loads(raw_text: str, *, label: str) -> Any:
    try:
        return json.loads(raw_text, object_pairs_hook=_no_duplicate_keys_hook)
    except (json.JSONDecodeError, ValueError) as exc:
        raise ValueError(f"{label}: invalid or duplicate-key JSON: {exc}") from exc


def _load_strict_json(path: Path) -> Any:
    return _strict_json_loads(path.read_text(encoding="utf-8"), label=path.as_posix())


def _load_strict_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        obj = _strict_json_loads(line, label=f"{path.as_posix()}:{idx}")
        if not isinstance(obj, dict):
            raise ValueError(f"{path.as_posix()}:{idx}: expected JSON object")
        rows.append(obj)
    return rows


def _encode_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def _encode_jsonl_bytes(rows: list[dict[str, Any]]) -> bytes:
    return "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows).encode("utf-8")


def _stable_item_id(key: str) -> str:
    return hashlib.sha256(key.encode("utf-8")).hexdigest()[:12]


def _extract_first_title(text: str) -> str:
    m = BOOK_TITLE_RE.search(text)
    return m.group(1) if m else ""


def _short_title(title: str) -> str:
    return title[7:] if title.startswith("中华人民共和国") else title


def _normalize_title_brackets(title: str) -> str:
    return title.replace("〈", "《").replace("〉", "》")


def _lean_escape(text: str) -> str:
    return (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\r", "")
        .replace("\n", "\\n")
    )


def _require_type(obj: dict[str, Any], key: str, typ: type, label: str) -> Any:
    if key not in obj:
        raise ValueError(f"{label}: missing required field {key!r}")
    val = obj[key]
    if type(val) is not typ:
        raise ValueError(
            f"{label}: field {key!r} expected exact type {typ.__name__}, got {type(val).__name__}"
        )
    return val


def load_upstream_inputs(root: Path = ROOT) -> tuple[dict[str, str], dict[str, Any]]:
    """Read and SHA-256 hash all 17 committed upstream artifacts."""
    input_hashes: dict[str, str] = {}
    loaded: dict[str, Any] = {}
    for key, rel in UPSTREAM_INPUT_PATHS.items():
        path = root / rel
        if not path.is_file():
            raise FileNotFoundError(f"Missing required upstream input: {rel}")
        raw = path.read_bytes()
        input_hashes[rel] = _sha256_bytes(raw)
        if rel.endswith(".jsonl"):
            loaded[key] = _load_strict_jsonl(path)
        else:
            loaded[key] = _load_strict_json(path)
    return input_hashes, loaded


def _build_department_indexes(
    data: dict[str, Any],
) -> tuple[dict[str, str], dict[str, str], dict[str, list[str]], dict[str, list[str]]]:
    """Build deterministic national statute -> department and instrument -> parent law indexes."""
    skel = data["national_skeleton_index"]
    short_to_dept: dict[str, str] = {}
    law_id_to_dept: dict[str, str] = {}
    for st in skel["statutes"]:
        dept = st["department"]
        short_to_dept[st["short_title"]] = dept
        short_to_dept[st["title_zh"]] = dept
        law_id_to_dept[st["law_id"]] = dept

    for ainfo in REPEAL_ANCHORS.values():
        for st in ainfo["repealed_short_titles"]:
            short_to_dept.setdefault(st, ainfo["department"])

    # Admin reg short_title -> enacting statutory_basis short titles
    admin_reg_basis: dict[str, list[str]] = {}
    for inst in data["admin_regs_lock"]["instruments"]:
        bases = [
            b["short_title"]
            for b in inst.get("statutory_basis", [])
            if isinstance(b, dict) and b.get("short_title")
        ]
        admin_reg_basis[inst["short_title"]] = bases
        admin_reg_basis[inst["title"]] = bases

    # JI title -> explicit parent national law short titles
    ji_parent_laws: dict[str, list[str]] = {}
    for rec in data["ji_authority_records"]:
        parents = [
            _short_title(p["title_zh"])
            for p in rec.get("explicit_parent_laws", [])
            if isinstance(p, dict) and p.get("title_zh")
        ]
        ji_parent_laws[_normalize_title_brackets(rec["title"])] = parents

    return short_to_dept, law_id_to_dept, admin_reg_basis, ji_parent_laws


def _route_stale_department(
    tier: str,
    fault: dict[str, Any],
    short_to_dept: dict[str, str],
    admin_reg_basis: dict[str, list[str]],
    ji_parent_laws: dict[str, list[str]],
) -> tuple[str, str, list[str]]:
    """Route staleName with strict zero-guesswork discipline.

    Only assigns a specific NPC department when EVERY explicit enacting parent
    instrument resolves to a known department AND all of them agree on a single
    department. If ANY explicit parent instrument is unresolved (e.g. an NPC
    Standing Committee establishment decision without a department index entry),
    routes honestly to UNASSIGNED_DEPT and preserves `unresolved_parent_laws`.
    """
    if tier == "national_law":
        dept = fault["department"]
        if dept not in DEPT_ORDER:
            raise ValueError(f"Unknown national department: {dept!r}")
        return dept, "national_statute_dept", []

    inst_title = _extract_first_title(fault["citation"])
    inst_short = _short_title(inst_title)
    parents = (
        admin_reg_basis.get(inst_short) or admin_reg_basis.get(inst_title) or []
        if tier == "admin_regulation"
        else ji_parent_laws.get(_normalize_title_brackets(inst_title)) or []
    )
    if not parents:
        return UNASSIGNED_DEPT, "unassigned_no_national_parent_law", []

    unresolved = sorted({p for p in parents if p not in short_to_dept})
    if unresolved:
        return UNASSIGNED_DEPT, "unassigned_unresolved_parent_laws", unresolved

    candidate_depts = sorted({short_to_dept[p] for p in parents})
    if len(candidate_depts) == 1:
        return candidate_depts[0], "enacting_basis_unique_dept", []
    return UNASSIGNED_DEPT, "unassigned_multi_dept_parent_laws", []


def _build_edition_alignment_index(
    data: dict[str, Any],
) -> tuple[dict[str, dict[str, int]], dict[str, int]]:
    """Index #1729 edition_links outcomes by national statute short_title and overall."""
    id_to_short = {
        st["law_id"]: st["short_title"] for st in data["national_skeleton_index"]["statutes"]
    }
    by_short: dict[str, Counter[str]] = defaultdict(Counter)
    overall: Counter[str] = Counter()
    for row in data["edition_links_alignments"]:
        outcome = row["outcome"]
        overall[outcome] += 1
        short = id_to_short.get(row["law_id"])
        if short:
            by_short[short][outcome] += 1
    out_by_short: dict[str, dict[str, int]] = {}
    for short, counts in sorted(by_short.items()):
        out_by_short[short] = {
            "total": sum(counts.values()),
            "same_number": counts.get("same_number", 0),
            "renumbered": counts.get("renumbered", 0),
            "text_changed": counts.get("text_changed", 0),
            "no_window": counts.get("no_window", 0),
        }
    out_overall = {
        "total": sum(overall.values()),
        "same_number": overall.get("same_number", 0),
        "renumbered": overall.get("renumbered", 0),
        "text_changed": overall.get("text_changed", 0),
        "no_window": overall.get("no_window", 0),
    }
    return out_by_short, out_overall


def synthesize_cross_level_cascade(
    root: Path = ROOT,
) -> tuple[list[dict[str, Any]], dict[str, Any], dict[str, Any]]:
    """Build deterministic cascade_items, anchor_timeline, and summary from pinned upstream files."""
    input_hashes, data = load_upstream_inputs(root)
    short_to_dept, law_id_to_dept, admin_reg_basis, ji_parent_laws = _build_department_indexes(data)
    edition_by_short, edition_overall = _build_edition_alignment_index(data)

    # Index JI records by id & normalized title, and validate known-repealed frozen-baseline specs
    ji_record_by_id: dict[str, dict[str, Any]] = {}
    for rec in data["ji_authority_records"]:
        ji_record_by_id[rec["record_id"]] = rec

    known_repealed_ji_by_norm_title: dict[str, dict[str, Any]] = {}
    for spec in FROZEN_BASELINE_KNOWN_REPEALED_JIS:
        rec_id = spec["record_id"]
        rec = ji_record_by_id.get(rec_id)
        if rec is None:
            raise ValueError(f"Expected frozen-baseline JI record {rec_id!r} missing from records.jsonl")
        if rec["reconciled_status"] != "live_active":
            raise ValueError(
                f"Expected frozen-baseline JI {rec_id!r} to be live_active in frozen baseline, "
                f"got {rec['reconciled_status']!r}"
            )
        sib_id = spec["sibling_repealed_record_id"]
        if sib_id:
            sib = ji_record_by_id.get(sib_id)
            if sib is None or sib["reconciled_status"] != "repealed":
                raise ValueError(f"Expected sibling duplicate JI {sib_id!r} to be repealed")
        succ_id = spec["successor_in_frozen_576_id"]
        if succ_id:
            succ = ji_record_by_id.get(succ_id)
            if succ is None or succ["reconciled_status"] != "live_active":
                raise ValueError(f"Expected successor JI {succ_id!r} to be live_active in frozen baseline")
        known_repealed_ji_by_norm_title[_normalize_title_brackets(rec["title"])] = {
            **spec,
            "record": rec,
        }

    # Pre-index enacting-basis repealed pairs from admin_regulations_lock.json and ji_authority/records.jsonl
    admin_enacting_repealed_pairs: set[tuple[str, str]] = set()
    for inst in data["admin_regs_lock"]["instruments"]:
        if inst["status"] == "in_force":
            for b in inst.get("statutory_basis", []):
                st = b.get("short_title", "")
                if st in REPEALED_SHORT_TO_ANCHOR:
                    admin_enacting_repealed_pairs.add((inst["short_title"], st))

    ji_enacting_repealed_pairs_raw: set[tuple[str, str]] = set()
    ji_enacting_repealed_pairs_active: set[tuple[str, str]] = set()
    ji_enacting_repealed_pairs_historical: set[tuple[str, str]] = set()
    for rec in data["ji_authority_records"]:
        if rec["reconciled_status"] == "live_active":
            norm_title = _normalize_title_brackets(rec["title"])
            is_known_rep = norm_title in known_repealed_ji_by_norm_title
            for p in rec.get("explicit_parent_laws", []):
                st = _short_title(p.get("title_zh", ""))
                if st in REPEALED_SHORT_TO_ANCHOR:
                    pair = (rec["title"], st)
                    ji_enacting_repealed_pairs_raw.add(pair)
                    if is_known_rep:
                        ji_enacting_repealed_pairs_historical.add(pair)
                    else:
                        ji_enacting_repealed_pairs_active.add(pair)

    items: list[dict[str, Any]] = []

    def add_item(item: dict[str, Any]) -> None:
        items.append(item)

    # 1. Tier 1–3 static faults: refToInactive, danglingRef, staleName, conflictingDefinition
    tier_fault_sources: tuple[tuple[str, str, list[dict[str, Any]]], ...] = (
        ("national_law", "results/national_310/faults.jsonl", data["national_310_faults"]),
        ("admin_regulation", "results/admin_regs/faults.jsonl", data["admin_regs_faults"]),
        ("judicial_interpretation", "results/ji_static_audit/faults.jsonl", data["ji_static_faults"]),
    )

    matched_admin_enacting: set[tuple[str, str]] = set()
    matched_ji_enacting_raw: set[tuple[str, str]] = set()
    matched_ji_enacting_active: set[tuple[str, str]] = set()
    matched_ji_enacting_historical: set[tuple[str, str]] = set()

    raw_ref_to_inactive_counts: Counter[str] = Counter()
    raw_dangling_ref_counts: Counter[str] = Counter()
    reclassified_by_upstream_kind: Counter[str] = Counter()

    for tier, src_rel, rows in tier_fault_sources:
        for f in rows:
            kind = f["kind"]
            if kind == "punctuation":
                # Pure intratextual punctuation imbalance is out of cross-level hierarchy scope;
                # tracked in upstream summary reconciliation, not mixed into cascade_items.
                continue

            inst_title = _extract_first_title(f["citation"])
            inst_short = _short_title(inst_title)
            repealed_ji_spec = (
                known_repealed_ji_by_norm_title.get(_normalize_title_brackets(inst_title))
                if tier == "judicial_interpretation"
                else None
            )

            if kind == "refToInactive":
                raw_ref_to_inactive_counts[tier] += 1
                target_full = _extract_first_title(f["target_citation"])
                target_short = _short_title(target_full)
                anchor_id = REPEALED_SHORT_TO_ANCHOR.get(target_short)
                if not anchor_id:
                    raise ValueError(
                        f"Unmapped repealed target {target_short!r} in {src_rel} id={f['id']}"
                    )
                anchor = REPEAL_ANCHORS[anchor_id]
                if tier == "national_law":
                    dept = f["department"]
                    routing_basis = "national_statute_dept"
                else:
                    dept = anchor["department"]
                    routing_basis = "target_upper_law_dept"

                enacting_hit = False
                if tier == "admin_regulation" and "第1条" in f["citation"]:
                    if (inst_short, target_short) in admin_enacting_repealed_pairs:
                        enacting_hit = True
                        matched_admin_enacting.add((inst_short, target_short))
                elif tier == "judicial_interpretation" and "序言" in f["citation"]:
                    if (inst_title, target_short) in ji_enacting_repealed_pairs_raw:
                        enacting_hit = True
                        matched_ji_enacting_raw.add((inst_title, target_short))
                        if repealed_ji_spec is not None:
                            matched_ji_enacting_historical.add((inst_title, target_short))
                        else:
                            matched_ji_enacting_active.add((inst_title, target_short))

                # B1 fix: if source JI is already officially repealed, NEVER count it as an active cascade lag!
                if repealed_ji_spec is not None:
                    reclassified_by_upstream_kind["refToInactive"] += 1
                    add_item(
                        {
                            "item_id": _stable_item_id(f"repealed_source:refToInactive:{tier}:{f['id']}"),
                            "category": "repealed_source_historical_ref",
                            "tier": tier,
                            "basis": "official_erratum",
                            "upstream_fault_kind": "refToInactive",
                            "anchor_event_id": anchor_id,
                            "anchor_date": anchor["effective_date"],
                            "department": dept,
                            "department_routing_basis": routing_basis,
                            "source_artifact": src_rel,
                            "source_id": f["id"],
                            "source_record_id": repealed_ji_spec["record_id"],
                            "source_document_number": repealed_ji_spec["document_number"],
                            "source_repealed_on": repealed_ji_spec["repealed_on"],
                            "source_repealed_int": repealed_ji_spec["repealed_int"],
                            "reference_day_int": anchor["effective_int"],
                            "source_repealing_instrument": repealed_ji_spec["repealing_instrument"],
                            "source_repealing_official_url": repealed_ji_spec["repealing_official_url"],
                            "source_instrument": inst_title,
                            "citation": f["citation"],
                            "target_short_title": target_short,
                            "target_citation": f["target_citation"],
                            "enacting_basis_repealed": enacting_hit,
                            "official_url": f["official_url"],
                            "explanation": (
                                f"上游 `#1769` 冻结扫描将该条归入 `refToInactive`，但经核查最高人民法院官本，"
                                f"来源司法解释（{repealed_ji_spec['document_number']}，`{repealed_ji_spec['record_id']}`）"
                                f"已由{repealed_ji_spec['repealing_instrument']}自 {repealed_ji_spec['repealed_on']} 起废止"
                                f"（早于目标上位法废止日 {anchor['effective_date']}），故本阶段四将其从现行级联滞后剔除，"
                                "单列为已废止历史司法解释中的旧法引用。"
                            ),
                            "evidence_boundary": (
                                "来源司法解释已于目标上位法废止前经官本明文废止，不构成上位法废止后现行司法解释未同步清理的证据；"
                                "保留本条仅用于与 `#1769` 冻结原始计数（17 项）精确对账。"
                            ),
                        }
                    )
                    continue

                add_item(
                    {
                        "item_id": _stable_item_id(f"repeal:{tier}:{f['id']}"),
                        "category": "repeal_cascade_lag",
                        "tier": tier,
                        "basis": f["basis"],
                        "anchor_event_id": anchor_id,
                        "anchor_date": anchor["effective_date"],
                        "department": dept,
                        "department_routing_basis": routing_basis,
                        "source_artifact": src_rel,
                        "source_id": f["id"],
                        "source_instrument": inst_short if tier != "judicial_interpretation" else inst_title,
                        "citation": f["citation"],
                        "target_short_title": target_short,
                        "target_citation": f["target_citation"],
                        "official_url": f["official_url"],
                        "explanation": f["explanation"],
                        "enacting_basis_repealed": enacting_hit,
                        "evidence_boundary": (
                            "静态扫描与 Lean 内核证成目标上位规范已于基准日前明文废止；"
                            "对第三层司法解释而言，来源本身仍沿用 `#1769` 冻结镜像筛选待核集合（已剔除本阶段四核实废止的来源），"
                            "具体条文是否应修订替换或存在过渡适用须法学复核。"
                        ),
                    }
                )

            elif kind == "danglingRef":
                raw_dangling_ref_counts[tier] += 1
                target_full = _extract_first_title(f["target_citation"])
                target_short = _short_title(target_full)
                dept = short_to_dept.get(target_short)
                if not dept:
                    raise ValueError(
                        f"Unmapped danglingRef target {target_short!r} in {src_rel} id={f['id']}"
                    )
                m = DANGLING_PARA_RE.search(f["explanation"])
                if not m:
                    raise ValueError(
                        f"Cannot parse dangling paragraph bounds in {src_rel} id={f['id']}: {f['explanation']}"
                    )
                cited_art = int(m.group(1))
                cited_para = int(m.group(2))
                actual_paras = int(m.group(3))
                if not (actual_paras < cited_para):
                    raise ValueError(
                        f"Invalid dangling paragraph witness in {src_rel} id={f['id']}: {cited_para} vs {actual_paras}"
                    )
                ed_stats = edition_by_short.get(target_short) or {
                    "total": 0,
                    "same_number": 0,
                    "renumbered": 0,
                    "text_changed": 0,
                    "no_window": 0,
                }

                # B1 fix: also intercept danglingRef from known officially repealed JIs (e.g. 23381085d8bf)
                if repealed_ji_spec is not None:
                    reclassified_by_upstream_kind["danglingRef"] += 1
                    add_item(
                        {
                            "item_id": _stable_item_id(f"repealed_source:danglingRef:{tier}:{f['id']}"),
                            "category": "repealed_source_historical_ref",
                            "tier": tier,
                            "basis": "official_erratum",
                            "upstream_fault_kind": "danglingRef",
                            "anchor_event_id": f"amendment_lag:{target_short}",
                            "anchor_date": AS_OF_DATE,
                            "department": dept,
                            "department_routing_basis": "target_upper_law_dept",
                            "source_artifact": src_rel,
                            "source_id": f["id"],
                            "source_record_id": repealed_ji_spec["record_id"],
                            "source_document_number": repealed_ji_spec["document_number"],
                            "source_repealed_on": repealed_ji_spec["repealed_on"],
                            "source_repealed_int": repealed_ji_spec["repealed_int"],
                            "reference_day_int": AS_OF_INT,
                            "source_repealing_instrument": repealed_ji_spec["repealing_instrument"],
                            "source_repealing_official_url": repealed_ji_spec["repealing_official_url"],
                            "source_instrument": inst_title,
                            "citation": f["citation"],
                            "target_short_title": target_short,
                            "target_citation": f["target_citation"],
                            "enacting_basis_repealed": False,
                            "cited_article": cited_art,
                            "cited_paragraph": cited_para,
                            "actual_paragraphs": actual_paras,
                            "official_url": f["official_url"],
                            "explanation": (
                                f"上游 `#1769` 冻结扫描将该条归入 `danglingRef`（援引《{target_short}》第{cited_art}条第{cited_para}款，"
                                f"现行仅 {actual_paras} 款），但经核查最高人民法院官本，来源司法解释"
                                f"（{repealed_ji_spec['document_number']}，`{repealed_ji_spec['record_id']}`）已由"
                                f"{repealed_ji_spec['repealing_instrument']}自 {repealed_ji_spec['repealed_on']} 起废止"
                                "（早于基准日 2026-12-12），故本阶段四将其从现行条号断链清单剔除，单列为已废止历史司法解释中的旧法引用。"
                            ),
                            "evidence_boundary": (
                                "来源司法解释已于基准日前经官本明文废止，不构成现行司法解释条号断链证据；"
                                "保留本条仅用于与 `#1769` 冻结原始计数（50 项）精确对账。"
                            ),
                        }
                    )
                    continue

                add_item(
                    {
                        "item_id": _stable_item_id(f"dangling:{tier}:{f['id']}"),
                        "category": "amendment_dangling_ref",
                        "tier": tier,
                        "basis": f["basis"],
                        "anchor_event_id": f"amendment_lag:{target_short}",
                        "anchor_date": AS_OF_DATE,
                        "department": dept,
                        "department_routing_basis": "target_upper_law_dept",
                        "source_artifact": src_rel,
                        "source_id": f["id"],
                        "source_instrument": inst_short if tier != "judicial_interpretation" else inst_title,
                        "citation": f["citation"],
                        "target_short_title": target_short,
                        "target_citation": f["target_citation"],
                        "cited_article": cited_art,
                        "cited_paragraph": cited_para,
                        "actual_paragraphs": actual_paras,
                        "edition_links_summary": ed_stats,
                        "official_url": f["official_url"],
                        "explanation": f["explanation"],
                        "evidence_boundary": (
                            "静态扫描与 Lean 内核证成现行上位法对应条文实有款数严格少于被援引款号；"
                            "该断链是条号顺延移位、款项删并还是司法解释历史适用（以及来源司法解释是否另有废止）须结合官本历次修正文本复核。"
                        ),
                    }
                )

            elif kind == "staleName":
                m_org = STALE_ORG_RE.search(f["explanation"])
                if not m_org:
                    raise ValueError(f"Cannot extract old org name from {src_rel} id={f['id']}")
                old_org = m_org.group(1)
                anchor_id = "sc_reform_2023" if "2023年" in f["explanation"] else "sc_reform_2018"
                anchor = INSTITUTION_REFORM_ANCHORS[anchor_id]
                dept, routing_basis, unresolved_parents = _route_stale_department(
                    tier, f, short_to_dept, admin_reg_basis, ji_parent_laws
                )
                fp_note = KNOWN_STALE_MECHANICAL_FALSE_POSITIVES.get((src_rel, f["id"]), "")
                stale_item: dict[str, Any] = {
                    "item_id": _stable_item_id(f"stale:{tier}:{f['id']}"),
                    "category": "stale_institution_residual",
                    "tier": tier,
                    "basis": f["basis"],
                    "anchor_event_id": anchor_id,
                    "anchor_date": anchor["effective_date"],
                    "department": dept,
                    "department_routing_basis": routing_basis,
                    "unresolved_parent_laws": unresolved_parents,
                    "known_mechanical_false_positive": bool(fp_note),
                    "false_positive_note": fp_note,
                    "source_artifact": src_rel,
                    "source_id": f["id"],
                    "source_instrument": inst_short if tier != "judicial_interpretation" else inst_title,
                    "citation": f["citation"],
                    "old_institution": old_org,
                    "target_citation": f["target_citation"],
                    "official_url": f["official_url"],
                    "explanation": f["explanation"],
                    "evidence_boundary": (
                        fp_note
                        if fp_note
                        else (
                            "机械模式匹配检出机构改革前旧称；按国发〔2018〕17号等改革决定，职责调整期间及调整后"
                            "实务中可能由原机关过渡履职或由承继机关自动承接职权，是否需要修法清理旧称或涉及职权切分争议须法学复核。"
                        )
                    ),
                }
                add_item(stale_item)

            elif kind == "conflictingDefinition":
                target_full = _extract_first_title(f["target_citation"])
                target_short = _short_title(target_full)
                if tier == "national_law":
                    dept = f["department"]
                    routing_basis = "national_statute_dept"
                else:
                    dept = short_to_dept.get(target_short, UNASSIGNED_DEPT)
                    routing_basis = (
                        "target_upper_law_dept"
                        if dept != UNASSIGNED_DEPT
                        else "unassigned_no_national_parent_law"
                    )
                add_item(
                    {
                        "item_id": _stable_item_id(f"def:{tier}:{f['id']}"),
                        "category": "cross_tier_definition_divergence",
                        "tier": tier,
                        "basis": f["basis"],
                        "anchor_event_id": "legal_term_relativity_review",
                        "anchor_date": AS_OF_DATE,
                        "department": dept,
                        "department_routing_basis": routing_basis,
                        "source_artifact": src_rel,
                        "source_id": f["id"],
                        "source_instrument": inst_short if tier != "judicial_interpretation" else inst_title,
                        "citation": f["citation"],
                        "target_short_title": target_short,
                        "target_citation": f["target_citation"],
                        "official_url": f["official_url"],
                        "explanation": f["explanation"],
                        "evidence_boundary": (
                            "依据法律术语相对性原则，同名法定定义在不同法律或行政法规中完全可能属于"
                            "正当的限定作用域差异（constructiveLeave）而非抵触；本项仅作机械候选打包，严禁直接定性为下位法抵触上位法。"
                        ),
                    }
                )

            else:
                raise ValueError(f"Unexpected fault kind {kind!r} in {src_rel} id={f['id']}")

    if matched_admin_enacting != admin_enacting_repealed_pairs:
        missing = sorted(admin_enacting_repealed_pairs - matched_admin_enacting)
        raise ValueError(f"Unmatched admin enacting repealed basis pairs: {missing}")
    if matched_ji_enacting_raw != ji_enacting_repealed_pairs_raw:
        missing = sorted(ji_enacting_repealed_pairs_raw - matched_ji_enacting_raw)
        raise ValueError(f"Unmatched JI enacting repealed parent pairs: {missing}")
    if matched_ji_enacting_active != ji_enacting_repealed_pairs_active:
        raise ValueError("Active JI enacting repealed pairs mismatch")
    if matched_ji_enacting_historical != ji_enacting_repealed_pairs_historical:
        raise ValueError("Historical JI enacting repealed pairs mismatch")

    # 2. Tier 2 Z3 upper-law limitation clashes (35 items: 21 reconsideration + 14 litigation)
    # B2 fix: scope `proved` strictly to arithmetic inequality on given numeric inputs, distinguish
    # statutory "六个月" from conservative 180-day lower bound, and keep clause-syntax & applicability
    # explicitly pending legal review.
    for finding in data["admin_regs_z3_findings"]["findings"]:
        kind = finding["kind"]
        if kind not in KNOWN_UPPER_LIMITATION_ANCHORS:
            continue
        anchor = KNOWN_UPPER_LIMITATION_ANCHORS[kind]
        witness_obj = _strict_json_loads(
            finding["z3_witness"],
            label=f"results/admin_regs_z3/z3_findings.json:{finding['id']}:z3_witness",
        )
        reg_days = _require_type(witness_obj, "special_reg_days", int, finding["id"])
        upper_key = (
            "admin_reconsideration_law_days"
            if kind == "period-limitation-clash"
            else "admin_litigation_law_floor_days"
        )
        upper_days = _require_type(witness_obj, upper_key, int, finding["id"])
        min_day = _require_type(witness_obj, "min_conflict_day", int, finding["id"])
        max_day = _require_type(witness_obj, "max_conflict_day", int, finding["id"])
        window_days = _require_type(witness_obj, "conflict_window_days", int, finding["id"])
        if not (
            reg_days < upper_days
            and min_day == reg_days + 1
            and max_day == upper_days
            and window_days == upper_days - reg_days
        ):
            raise ValueError(f"Inconsistent Z3 limitation witness for {finding['id']}: {witness_obj}")

        if kind == "period-limitation-clash":
            scoped_explanation = (
                f"上游 Z3 抽取将该条行政法规复议申请期限参数编码为 {reg_days} 日，对照"
                f"{finding['target_citation']}（法定一般复议申请期限六十日），"
                f"在给定数值输入下证成 {reg_days} < {upper_days}（算术差值窗口第 {min_day}–{max_day} 日，宽 {window_days} 日）；"
                "条文具体句法修饰范围、特别法例外及现行实务适用状态仍保留为待法学复核。"
            )
        else:
            scoped_explanation = (
                f"上游 Z3 抽取将该条行政法规起诉期限参数编码为 {reg_days} 日，对照"
                f"{finding['target_citation']}（法定一般直接起诉期限为六个月，模型取 {upper_days} 日作保守算术下界），"
                f"在给定数值输入下证成 {reg_days} < {upper_days}（保守下界算术差值窗口第 {min_day}–{max_day} 日，宽 {window_days} 日）；"
                "若条文将申请复议与直接起诉并列规定（如十五日是否仅修饰复议还是同时修饰直接起诉），"
                "以及自然月“六个月”精确起算与特别法例外，均须独立法学复核，不以数值不等直接推定个案直接起诉有效。"
            )

        add_item(
            {
                "item_id": _stable_item_id(f"z3limit:admin_regulation:{finding['id']}"),
                "category": "period_limitation_clash",
                "tier": "admin_regulation",
                "basis": finding["basis"],
                "proof_scope": "arithmetic_bound_given_inputs",
                "legal_applicability_status": "pending_legal_review",
                "statutory_upper_period_text": anchor["statutory_period_text"],
                "anchor_event_id": anchor["anchor_id"],
                "anchor_date": anchor["effective_date"],
                "department": anchor["department"],
                "department_routing_basis": "target_upper_law_dept",
                "source_artifact": "results/admin_regs_z3/z3_findings.json",
                "source_id": finding["id"],
                "source_instrument": finding["reg_short_title"],
                "citation": finding["citation_zh"],
                "target_short_title": anchor["target_statute"],
                "target_citation": finding["target_citation"],
                "z3_kind": kind,
                "reg_period_days": reg_days,
                "upper_law_floor_days": upper_days,
                "conflict_window_days": window_days,
                "lean_decl": finding["lean_decl"],
                "official_url": finding["official_url"],
                "explanation": scoped_explanation,
                "upstream_z3_note": finding["explanation_zh"],
                "evidence_boundary": (
                    "本阶段四 Lean 定理仅在给定数值输入（regDays、upperFloorDays）下证明严格不等式与差值宽度，"
                    "不验证行政法规条文句法结构（尤其复议与直接起诉并列句中期限修饰对象）、特别法律例外或自然月精确换算；"
                    "《行政诉讼法》第46条法定一般期限为“六个月”，180 日仅为保守算术下界，法律适用结论留待法学专家复核。"
                ),
            }
        )

    # 3. Tier 3 verified known officially repealed JIs remaining in #1769/#2173 frozen 576-item set (5 items)
    for spec in FROZEN_BASELINE_KNOWN_REPEALED_JIS:
        rec_id = spec["record_id"]
        rec = ji_record_by_id[rec_id]
        dept = law_id_to_dept[spec["primary_law_id"]]
        linked_ids = sorted(
            {
                p["national_law_id"]
                for p in rec.get("explicit_parent_laws", [])
                if isinstance(p, dict) and p.get("national_law_id")
            }
            | {spec["primary_law_id"]}
        )
        sib_id = spec["sibling_repealed_record_id"]
        succ_id = spec["successor_in_frozen_576_id"]
        extra_note_parts: list[str] = []
        if sib_id:
            extra_note_parts.append(f"同镜像缺顿号异写副本 `{sib_id}` 已标为 `repealed`")
        if succ_id:
            extra_note_parts.append(f"取代它的新司法解释 `{succ_id}` 亦同时存在于冻结 576 件集合中")
        extra_tail = "；".join(extra_note_parts) + "。" if extra_note_parts else "待共享状态源全量核校时同步移出待核集合。"

        add_item(
            {
                "item_id": _stable_item_id(f"frozen_ji_repealed:{rec_id}"),
                "category": "frozen_baseline_status_lag",
                "tier": "judicial_interpretation",
                "basis": "official_erratum",
                "anchor_event_id": spec["anchor_event_id"],
                "anchor_date": spec["repealed_on"],
                "department": dept,
                "department_routing_basis": f"primary_parent_law_{spec['primary_law_id']}",
                "linked_national_law_ids": linked_ids,
                "source_artifact": "results/ji_authority/records.jsonl",
                "source_id": rec_id,
                "source_instrument": rec["title"],
                "citation": f"《{rec['title']}》（{spec['document_number']}）",
                "target_short_title": spec["repealing_short_title"],
                "target_citation": spec["repealing_instrument"],
                "sibling_repealed_record_id": sib_id,
                "successor_in_frozen_576_id": succ_id,
                "official_url": spec["repealing_official_url"],
                "mirror_provenance_url": rec["mirror_provenance_url"],
                "explanation": (
                    f"该司法解释（{spec['document_number']}）已由{spec['repealing_instrument']}自 "
                    f"{spec['repealed_on']} 起明文废止，但上游固定镜像 `lexifina/china-law@8cfb75cfc5` 仍标为有效，"
                    f"故沿用 `#1769` 冻结覆盖表时仍留存于 576 件镜像筛选待核集合中；{extra_tail}"
                ),
                "evidence_boundary": (
                    "由最高人民法院官方公布文本核实废止日期；阶段三与本阶段四均不修改 `#1769` 冻结覆盖表，"
                    "仅显式单列已核实废止项并将其下游引用从现行级联剔除，且不宣称其余 571 件镜像筛选条目均已完成官本现行有效性全量核验。"
                ),
            }
        )

    # Deterministic canonical sort order
    cat_rank = {c: i for i, c in enumerate(CATEGORIES)}
    tier_rank = {t: i for i, t in enumerate(TIERS)}
    items.sort(
        key=lambda x: (
            cat_rank[x["category"]],
            DEPT_ORDER[x["department"]],
            tier_rank[x["tier"]],
            x["anchor_event_id"],
            x["source_id"],
            x["item_id"],
        )
    )

    seen_ids: set[str] = set()
    for it in items:
        if it["item_id"] in seen_ids:
            raise ValueError(f"Duplicate item_id generated: {it['item_id']}")
        seen_ids.add(it["item_id"])

    # Reconcile #1729 judicial_links 97 retired_title in mirror_active vs #1769 17 raw / 10 adjusted
    live_ji_paths = {
        r["path"] for r in data["ji_authority_records"] if r["reconciled_status"] == "live_active"
    }
    jls = data["judicial_links_sources"]
    jlc = data["judicial_links_citations"]
    jl_ret_active = [
        c for c in jlc if c["kind"] == "retired_title" and jls[c["source"]]["status"] == "mirror_active"
    ]
    jl_ret_in_live = [c for c in jl_ret_active if jls[c["source"]]["path"] in live_ji_paths]
    jl_ret_in_override = [c for c in jl_ret_active if jls[c["source"]]["path"] not in live_ji_paths]
    jl_ret_live_by_target = dict(
        sorted(Counter(c["target"] for c in jl_ret_in_live).items(), key=lambda kv: (-kv[1], kv[0]))
    )

    # Aggregate repeal anchor cascade breakdown (adjusted active vs reclassified historical-source)
    repeal_items = [it for it in items if it["category"] == "repeal_cascade_lag"]
    hist_items = [it for it in items if it["category"] == "repealed_source_historical_ref"]
    hist_ref_items = [it for it in hist_items if it["upstream_fault_kind"] == "refToInactive"]
    hist_dangling_items = [it for it in hist_items if it["upstream_fault_kind"] == "danglingRef"]

    repeal_anchor_entries: list[dict[str, Any]] = []
    for aid, ainfo in sorted(
        REPEAL_ANCHORS.items(), key=lambda kv: (kv[1]["effective_int"], kv[0]), reverse=True
    ):
        sub = [it for it in repeal_items if it["anchor_event_id"] == aid]
        sub_hist = [it for it in hist_ref_items if it["anchor_event_id"] == aid]
        tier_counts = {t: sum(1 for it in sub if it["tier"] == t) for t in TIERS}
        by_target = dict(
            sorted(Counter(it["target_short_title"] for it in sub).items(), key=lambda kv: (-kv[1], kv[0]))
        )
        enacting_counts = {
            "admin_regulation": sum(
                1 for it in sub if it["tier"] == "admin_regulation" and it["enacting_basis_repealed"]
            ),
            "judicial_interpretation": sum(
                1 for it in sub if it["tier"] == "judicial_interpretation" and it["enacting_basis_repealed"]
            ),
        }
        repeal_anchor_entries.append(
            {
                "anchor_id": aid,
                "anchor_kind": ainfo["anchor_kind"],
                "effective_date": ainfo["effective_date"],
                "effective_int": ainfo["effective_int"],
                "title_zh": ainfo["title_zh"],
                "repealing_instrument": ainfo["repealing_instrument"],
                "department": ainfo["department"],
                "total_hits": len(sub),
                "raw_upstream_hits": len(sub) + len(sub_hist),
                "excluded_repealed_source_hits": len(sub_hist),
                "by_tier": tier_counts,
                "enacting_basis_repealed_counts": enacting_counts,
                "distinct_downstream_instruments": {
                    t: len({it["source_instrument"] for it in sub if it["tier"] == t}) for t in TIERS
                },
                "by_repealed_target": by_target,
            }
        )

    # Aggregate institutional reform anchors (staleName)
    stale_items = [it for it in items if it["category"] == "stale_institution_residual"]
    reform_anchor_entries: list[dict[str, Any]] = []
    for aid, ainfo in sorted(
        INSTITUTION_REFORM_ANCHORS.items(), key=lambda kv: (kv[1]["effective_int"], kv[0]), reverse=True
    ):
        sub = [it for it in stale_items if it["anchor_event_id"] == aid]
        pair_counts = dict(
            sorted(
                Counter(f"{it['old_institution']} -> {it['target_citation']}" for it in sub).items(),
                key=lambda kv: (-kv[1], kv[0]),
            )
        )
        reform_anchor_entries.append(
            {
                "anchor_id": aid,
                "anchor_kind": ainfo["anchor_kind"],
                "effective_date": ainfo["effective_date"],
                "effective_int": ainfo["effective_int"],
                "title_zh": ainfo["title_zh"],
                "basis_ref": ainfo["basis_ref"],
                "total_hits": len(sub),
                "known_mechanical_false_positives": sum(
                    1 for it in sub if it["known_mechanical_false_positive"]
                ),
                "by_tier": {t: sum(1 for it in sub if it["tier"] == t) for t in TIERS},
                "by_institution_mapping": pair_counts,
            }
        )

    # Aggregate danglingRef by upper target law + edition_links cross-check (adjusted active vs historical)
    dangling_items = [it for it in items if it["category"] == "amendment_dangling_ref"]
    dangling_by_target: list[dict[str, Any]] = []
    for target_short, cnt in sorted(
        Counter(it["target_short_title"] for it in dangling_items).items(),
        key=lambda kv: (-kv[1], kv[0]),
    ):
        sub = [it for it in dangling_items if it["target_short_title"] == target_short]
        sub_hist = [it for it in hist_dangling_items if it["target_short_title"] == target_short]
        dangling_by_target.append(
            {
                "target_short_title": target_short,
                "department": short_to_dept[target_short],
                "total_hits": cnt,
                "excluded_repealed_source_hits": len(sub_hist),
                "by_tier": {t: sum(1 for it in sub if it["tier"] == t) for t in TIERS},
                "edition_links_alignment": edition_by_short.get(
                    target_short,
                    {"total": 0, "same_number": 0, "renumbered": 0, "text_changed": 0, "no_window": 0},
                ),
            }
        )

    # Aggregate Z3 limitation clashes
    z3_limit_items = [it for it in items if it["category"] == "period_limitation_clash"]
    limitation_anchor_entries: list[dict[str, Any]] = []
    for zkind, ainfo in KNOWN_UPPER_LIMITATION_ANCHORS.items():
        sub = [it for it in z3_limit_items if it["z3_kind"] == zkind]
        limitation_anchor_entries.append(
            {
                "anchor_id": ainfo["anchor_id"],
                "z3_kind": zkind,
                "effective_date": ainfo["effective_date"],
                "effective_int": ainfo["effective_int"],
                "title_zh": ainfo["title_zh"],
                "statutory_period_text": ainfo["statutory_period_text"],
                "target_statute": ainfo["target_statute"],
                "department": ainfo["department"],
                "upper_floor_days": ainfo["upper_floor_days"],
                "proof_scope": "arithmetic_bound_given_inputs",
                "legal_applicability_status": "pending_legal_review",
                "total_hits": len(sub),
                "distinct_regulations": len({it["source_instrument"] for it in sub}),
            }
        )

    # Frozen baseline JI repeal errata entries (all 5 verified known-repealed JIs)
    frozen_items = [it for it in items if it["category"] == "frozen_baseline_status_lag"]
    frozen_repeal_anchors: list[dict[str, Any]] = []
    for spec in FROZEN_BASELINE_KNOWN_REPEALED_JIS:
        rec_id = spec["record_id"]
        reclass_cnt = sum(1 for it in hist_items if it["source_record_id"] == rec_id)
        frozen_repeal_anchors.append(
            {
                "record_id": rec_id,
                "anchor_id": spec["anchor_event_id"],
                "document_number": spec["document_number"],
                "repealed_on": spec["repealed_on"],
                "repealed_int": spec["repealed_int"],
                "repealing_instrument": spec["repealing_instrument"],
                "repealing_official_url": spec["repealing_official_url"],
                "department": law_id_to_dept[spec["primary_law_id"]],
                "sibling_repealed_record_id": spec["sibling_repealed_record_id"],
                "successor_in_frozen_576_id": spec["successor_in_frozen_576_id"],
                "reclassified_downstream_static_hits": reclass_cnt,
            }
        )

    anchor_timeline: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "as_of": AS_OF_DATE,
        "pinned_mirror_commit": PINNED_MIRROR_COMMIT,
        "repeal_anchors": repeal_anchor_entries,
        "institutional_reform_anchors": reform_anchor_entries,
        "upper_law_amendment_dangling_targets": dangling_by_target,
        "upper_law_limitation_anchors": limitation_anchor_entries,
        "frozen_baseline_ji_repeal_errata": frozen_repeal_anchors,
        "reconciliations": {
            "source_status_adjustment": {
                "raw_repeal_cascade_total": sum(raw_ref_to_inactive_counts.values()),
                "adjusted_repeal_cascade_total": len(repeal_items),
                "reclassified_repealed_source_ref_to_inactive": len(hist_ref_items),
                "raw_ji_ref_to_inactive": raw_ref_to_inactive_counts["judicial_interpretation"],
                "adjusted_ji_ref_to_inactive": sum(
                    1 for it in repeal_items if it["tier"] == "judicial_interpretation"
                ),
                "raw_enacting_basis_repealed_total": (
                    len(admin_enacting_repealed_pairs) + len(ji_enacting_repealed_pairs_raw)
                ),
                "adjusted_enacting_basis_repealed_total": (
                    len(admin_enacting_repealed_pairs) + len(ji_enacting_repealed_pairs_active)
                ),
                "reclassified_repealed_source_enacting_basis": len(ji_enacting_repealed_pairs_historical),
                "raw_dangling_ref_total": sum(raw_dangling_ref_counts.values()),
                "adjusted_dangling_ref_total": len(dangling_items),
                "reclassified_repealed_source_dangling_ref": len(hist_dangling_items),
                "total_reclassified_repealed_source_hits": len(hist_items),
            },
            "judicial_links_retired_title_vs_ji_static_ref_to_inactive": {
                "judicial_links_mirror_active_retired_title_total": len(jl_ret_active),
                "in_1769_override_repealed_or_superseded": len(jl_ret_in_override),
                "in_1769_override_distinct_jis": len(
                    {jls[c["source"]]["path"] for c in jl_ret_in_override}
                ),
                "in_frozen_576_live_active": len(jl_ret_in_live),
                "in_frozen_576_distinct_jis": len(
                    {jls[c["source"]]["path"] for c in jl_ret_in_live}
                ),
                "in_frozen_576_by_target": jl_ret_live_by_target,
                "ji_static_raw_ref_to_inactive_total": raw_ref_to_inactive_counts[
                    "judicial_interpretation"
                ],
                "ji_static_adjusted_ref_to_inactive_total": sum(
                    1 for it in repeal_items if it["tier"] == "judicial_interpretation"
                ),
                "ji_static_reclassified_repealed_source_ref_to_inactive": len(hist_ref_items),
                "explanation_zh": (
                    "#1729 `judicial_links` 在 `mirror_active`（583 目录）检出的 97 处 `retired_title` 引用中，"
                    "58 处（6 件司法解释）属于已被 `#1769` 7 项废止/替代覆盖表排除的旧解释；"
                    "其余 39 处（15 件）留在冻结 576 件镜像筛选集合内（含过渡适用条款与废止声明，如《民法典时间效力规定》）。"
                    "#1769 原始正文/制定依据 `refToInactive` 共 17 处，其中 7 处（`3322cdf6b3ef` 6 处 + `f7b5b9df53ed` 1 处）"
                    "经阶段四官本核查来源司法解释本身已于 2026-08-15 前废止，剔除后保留 10 处。"
                ),
            },
            "edition_links_alignment_totals": edition_overall,
            "admin_regs_version_regression_totals": {
                "directories": data["admin_regs_version_regression"]["directories"],
                "versions": data["admin_regs_version_regression"]["versions"],
                "adjacent_pairs": len(data["admin_regs_version_regression"]["pairs"]),
                "threshold_changes": len(data["admin_regs_version_regression"]["changes"]),
                "reversed_bounds": len(data["admin_regs_version_regression"]["reversed_bounds"]),
            },
            "authority_crosswalk_455_totals": {
                "curated_total": data["ji_authority_crosswalk"]["curated_total"],
                "mirror_matched_total": data["ji_authority_crosswalk"]["mirror_matched_total"],
                "docno_stripped_in_mirror": data["ji_authority_crosswalk"][
                    "docno_stripped_in_mirror_present_in_curated"
                ],
            },
        },
    }

    # Build summary
    by_category = {c: sum(1 for it in items if it["category"] == c) for c in CATEGORIES}
    by_tier = {t: sum(1 for it in items if it["tier"] == t) for t in TIERS}
    by_basis = dict(sorted(Counter(it["basis"] for it in items).items()))
    by_department = {
        zh: sum(1 for it in items if it["department"] == zh) for zh, _, _ in DEPARTMENT_SLOTS
    }
    by_department_and_category: dict[str, dict[str, int]] = {}
    for zh, _, _ in DEPARTMENT_SLOTS:
        sub = [it for it in items if it["department"] == zh]
        by_department_and_category[zh] = {
            "total": len(sub),
            **{c: sum(1 for it in sub if it["category"] == c) for c in CATEGORIES},
        }

    items_bytes = _encode_jsonl_bytes(items)
    timeline_bytes = _encode_json_bytes(anchor_timeline)

    nat_sum = data["national_310_summary"]
    adm_sum = data["admin_regs_summary"]
    adm_lock = data["admin_regs_lock"]
    ji_stat_sum = data["ji_static_summary"]
    ji_auth_sum = data["ji_authority_summary"]

    summary: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "as_of": AS_OF_DATE,
        "pinned_mirror_commit": PINNED_MIRROR_COMMIT,
        "upstream_input_sha256": input_hashes,
        "cascade_items_sha256": _sha256_bytes(items_bytes),
        "anchor_timeline_sha256": _sha256_bytes(timeline_bytes),
        "three_tier_inventory": {
            "national_law": {
                "catalog_total": nat_sum["catalog_total_laws"],
                "live_scanned": nat_sum["live_laws_scanned"],
                "repealed_in_mirror": nat_sum["repealed_laws_in_mirror"],
                "articles_scanned": nat_sum["total_articles_scanned"],
                "paragraphs_scanned": nat_sum["total_paragraphs_scanned"],
                "references_checked": nat_sum["total_references_checked"],
                "definitions_extracted": nat_sum["total_definitions_extracted"],
                "static_faults_total": nat_sum["total_faults"],
                "excluded_intratextual_punctuation": nat_sum["fault_counts_by_kind"].get("punctuation", 0),
            },
            "admin_regulation": {
                "mirror_directories_total": adm_sum["mirror_directories_total"],
                "lock_status_counts": adm_sum["lock_status_counts"],
                "official_only_not_in_mirror": len(adm_lock["official_only"]),
                "upstream_errata_count": len(adm_lock["errata"]),
                "live_scanned": adm_sum["live_admin_regs_scanned"],
                "articles_scanned": adm_sum["total_articles_scanned"],
                "paragraphs_scanned": adm_sum["total_paragraphs_scanned"],
                "references_checked": adm_sum["total_references_checked"],
                "definitions_extracted": adm_sum["total_definitions_extracted"],
                "static_faults_total": adm_sum["total_faults"],
                "z3_total_findings": len(data["admin_regs_z3_findings"]["findings"]),
                "z3_upper_law_limitation_clashes": by_category["period_limitation_clash"],
                "enacting_basis_repealed_count": len(admin_enacting_repealed_pairs),
                "known_stale_mechanical_false_positives": sum(
                    1
                    for it in stale_items
                    if it["tier"] == "admin_regulation" and it["known_mechanical_false_positive"]
                ),
            },
            "judicial_interpretation": {
                "mirror_directories_total": ji_auth_sum["mirror_directories_total"],
                "historical_trees_excluded": ji_auth_sum["historical_trees_excluded"],
                "reconciled_status_counts": ji_auth_sum["reconciled_status_counts"],
                "mirror_filtered_candidate_set_note": (
                    "576 件系沿用 #1769 冻结覆盖表的镜像筛选待核集合，非官本全量现行有效证明；"
                    "阶段四已核实其中 5 件（eda1324300e6、a1f065e3ab64、3322cdf6b3ef、f7b5b9df53ed、23381085d8bf）"
                    "已由最高法后续司法解释明文废止，已单列勘误并将其 8 项引用剔除出现行级联；"
                    "其余 571 件仍属镜像筛选待核集合，未作全量官本现行有效证明。"
                ),
                "known_officially_repealed_in_frozen_576": by_category["frozen_baseline_status_lag"],
                "reclassified_repealed_source_static_hits": by_category["repealed_source_historical_ref"],
                "articles_scanned": ji_stat_sum["total_articles_scanned"],
                "references_checked": ji_stat_sum["total_references_checked"],
                "static_faults_total": ji_stat_sum["total_faults"],
                "excluded_intratextual_punctuation": ji_stat_sum["fault_counts_by_kind"].get("punctuation", 0),
                "enacting_parent_repealed_raw_count": len(ji_enacting_repealed_pairs_raw),
                "enacting_parent_repealed_adjusted_count": len(ji_enacting_repealed_pairs_active),
                "enacting_parent_repealed_historical_source_count": len(
                    ji_enacting_repealed_pairs_historical
                ),
                "kernel_pending_verification_count": ji_auth_sum["reconciled_status_counts"]["live_active"],
                "crosswalk_455_matched": ji_auth_sum["crosswalk_mirror_matched_total"],
                "crosswalk_455_docno_stripped": ji_auth_sum["crosswalk_docno_stripped_in_mirror"],
            },
        },
        "total_cascade_items": len(items),
        "counts_by_category": by_category,
        "counts_by_tier": by_tier,
        "counts_by_basis": by_basis,
        "counts_by_department": by_department,
        "counts_by_department_and_category": by_department_and_category,
        "repeal_anchor_totals": {e["anchor_id"]: e["total_hits"] for e in repeal_anchor_entries},
        "repeal_anchor_raw_totals": {
            e["anchor_id"]: e["raw_upstream_hits"] for e in repeal_anchor_entries
        },
        "enacting_basis_repealed_totals": {
            "admin_regulation": len(admin_enacting_repealed_pairs),
            "judicial_interpretation_adjusted": len(ji_enacting_repealed_pairs_active),
            "judicial_interpretation_historical_source": len(ji_enacting_repealed_pairs_historical),
            "adjusted_total": len(admin_enacting_repealed_pairs) + len(ji_enacting_repealed_pairs_active),
            "raw_total": len(admin_enacting_repealed_pairs) + len(ji_enacting_repealed_pairs_raw),
        },
        "stale_institution_mapping_count": len(
            {(it["old_institution"], it["target_citation"]) for it in stale_items}
        ),
        "stale_institution_by_reform": {e["anchor_id"]: e["total_hits"] for e in reform_anchor_entries},
        "stale_institution_routing_counts": dict(
            sorted(Counter(it["department_routing_basis"] for it in stale_items).items())
        ),
        "known_stale_mechanical_false_positives": sum(
            1 for it in stale_items if it["known_mechanical_false_positive"]
        ),
        "limitation_clash_by_upper_law": {
            e["anchor_id"]: e["total_hits"] for e in limitation_anchor_entries
        },
    }

    return items, anchor_timeline, summary


def _emit_chunked_witness_list(
    base_name: str,
    elem_type: str,
    entries: list[str],
    check_fn: str,
    theorem_name: str,
    doc_comment: str,
    chunk_size: int = 32,
) -> list[str]:
    """Emit chunked Lean lists + `list_all_append` proof to keep kernel verification fast without maxRecDepth."""
    lines: list[str] = []
    chunks = [entries[i : i + chunk_size] for i in range(0, len(entries), chunk_size)] or [[]]
    chunk_names: list[str] = []
    for idx, chunk in enumerate(chunks):
        cname = f"{base_name}_chunk{idx}"
        chunk_names.append(cname)
        lines.append(f"private def {cname} : List {elem_type} := [")
        for j, entry in enumerate(chunk):
            comma = "," if j + 1 < len(chunk) else ""
            lines.append(f"  {entry}{comma}")
        lines.append("]")
        lines.append("")
        lines.append(f"private theorem {cname}_ok : {cname}.all {check_fn} = true := by decide")
        lines.append("")

    joined = " ++ ".join(chunk_names)
    lines.append(f"def {base_name} : List {elem_type} :=")
    lines.append(f"  {joined}")
    lines.append("")
    lines.append(f"/-- {doc_comment} -/")
    lines.append(f"theorem {theorem_name} : {base_name}.all {check_fn} = true := by")
    lines.append(f"  unfold {base_name}")
    if len(chunk_names) == 1:
        lines.append(f"  exact {chunk_names[0]}_ok")
    else:
        expr = f"{chunk_names[0]}_ok"
        for cname in chunk_names[1:]:
            expr = f"list_all_append ({expr}) {cname}_ok"
        lines.append(f"  exact {expr}")
    lines.append("")
    return lines


def generate_lean_certificate(
    items: list[dict[str, Any]],
    anchor_timeline: dict[str, Any],
    summary: dict[str, Any],
) -> str:
    """Render pure-kernel Lean 4 certificate CnLaw/Generated/CrossLevelCascadeAudit.lean."""
    by_cat = summary["counts_by_category"]
    by_tier = summary["counts_by_tier"]
    by_dept = summary["counts_by_department"]
    rep_totals = summary["repeal_anchor_totals"]
    enacting = summary["enacting_basis_repealed_totals"]
    src_adj = anchor_timeline["reconciliations"]["source_status_adjustment"]
    jl_rec = anchor_timeline["reconciliations"][
        "judicial_links_retired_title_vs_ji_static_ref_to_inactive"
    ]
    lim = summary["limitation_clash_by_upper_law"]

    repeal_items = [it for it in items if it["category"] == "repeal_cascade_lag"]
    dangling_items = [it for it in items if it["category"] == "amendment_dangling_ref"]
    clash_items = [it for it in items if it["category"] == "period_limitation_clash"]
    hist_items = [it for it in items if it["category"] == "repealed_source_historical_ref"]

    repeal_registry_rows: list[tuple[str, int, str]] = []
    for aid, ainfo in sorted(REPEAL_ANCHORS.items()):
        for st in ainfo["repealed_short_titles"]:
            repeal_registry_rows.append((st, ainfo["effective_int"], aid))
    repeal_registry_rows.sort(key=lambda r: (r[1], r[0]))

    tier_to_ctor = {
        "national_law": ".nationalLaw",
        "admin_regulation": ".adminRegulation",
        "judicial_interpretation": ".judicialInterpretation",
    }

    lines: list[str] = [
        "import CnLaw.Kernel.Organization",
        "import CnLaw.Kernel.InterpretiveAuthority",
        "import CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence",
        "",
        "/-!",
        "# CnLaw.Generated.CrossLevelCascadeAudit — 全国性法律 ↔ 行政法规 ↔ 司法解释三层联动内核证书",
        "",
        f"镜像锚点：`lexifina/china-law@{PINNED_MIRROR_COMMIT}` · 基准日：`{AS_OF_DATE}`",
        "汇总三层固定基线产出（全国 300 部现行法律、584 部现行国务院行政法规、727 件两高司法解释目录中沿用 `#1769`",
        "冻结覆盖表筛出的 576 件待核集合），在零 `sorry`、零自定义 `axiom`、零 `native_decide` 纯内核内证成：",
        f"1. 三层 {summary['total_cascade_items']} 项跨层级联动清单的七类分区、层级、废止锚点、来源效力纠偏与部门分册对账守恒；",
        f"2. 来源效力纠偏后全量 {len(repeal_items)} 项废止级联见证、{len(dangling_items)} 项款项断链见证、{len(clash_items)} 项给定期限输入算术不等式见证，",
        f"   以及 {len(hist_items)} 项已知已废止历史司法解释引用（逐项证成 `sourceRepealedOn < referenceDay`）；",
        "3. `CnLaw.Kernel.Organization` 通用失效机关拒权定理及 2018/2023 国务院机构改革受控档案切换边界证明；",
        "4. `CnLaw.Kernel.InterpretiveAuthority` 通用过期/废止司法解释零拘束力定理及《法释〔2025〕5号》废止边界证明。",
        "证据边界声明：",
        "- 576 件司法解释系冻结镜像筛选待核集合，非官本全量现行有效证明（阶段四已识别并单列 5 件已废止解释，未穷尽其余 571 件）；",
        "- 35 项期限见证仅证成给定数值输入下的算术不等式与差值宽度（《行政诉讼法》第46条法定为六个月，180 日为保守算术下界），",
        "  不验证行政法规条文句法结构、复议/直接起诉并列修饰对象或特别法例外；",
        "- 机构改革受控档案以正式挂牌/切换日作模型边界，不否定国发〔2018〕17号等改革决定中的职责过渡衔接规则。",
        "请勿手工修改；重生成运行 `python scripts/cross_level_cascade_audit.py --write`。",
        "-/",
        "",
        "namespace CnLaw.Generated.CrossLevelCascadeAudit",
        "",
        "open CnLaw.Interpretation",
        "open CnLaw.InterpretiveAuthority",
        "open CnLaw.Organization",
        "open CnLaw.Semantics.OrganizationAuthority",
        "open CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence",
        "",
        f"def asOfDay : Nat := {AS_OF_INT}",
        f'def pinnedMirrorCommit : String := "{PINNED_MIRROR_COMMIT}"',
        "",
        f"def totalCascadeItems : Nat := {summary['total_cascade_items']}",
        f"def repealCascadeCount : Nat := {by_cat['repeal_cascade_lag']}",
        f"def amendmentDanglingCount : Nat := {by_cat['amendment_dangling_ref']}",
        f"def periodLimitationClashCount : Nat := {by_cat['period_limitation_clash']}",
        f"def staleInstitutionCount : Nat := {by_cat['stale_institution_residual']}",
        f"def crossTierDefinitionCount : Nat := {by_cat['cross_tier_definition_divergence']}",
        f"def repealedSourceHistoricalCount : Nat := {by_cat['repealed_source_historical_ref']}",
        f"def frozenBaselineStatusLagCount : Nat := {by_cat['frozen_baseline_status_lag']}",
        "",
        f"def rawRepealCascadeCount : Nat := {src_adj['raw_repeal_cascade_total']}",
        f"def reclassifiedRepealSourceCount : Nat := {src_adj['reclassified_repealed_source_ref_to_inactive']}",
        f"def rawDanglingRefCount : Nat := {src_adj['raw_dangling_ref_total']}",
        f"def reclassifiedDanglingSourceCount : Nat := {src_adj['reclassified_repealed_source_dangling_ref']}",
        "",
        f"def tierNationalCount : Nat := {by_tier['national_law']}",
        f"def tierAdminRegCount : Nat := {by_tier['admin_regulation']}",
        f"def tierJudicialInterpCount : Nat := {by_tier['judicial_interpretation']}",
        "",
        f"def anchorEcoCode2026Count : Nat := {rep_totals['eco_code_2026']}",
        f"def anchorCivilCode2021Count : Nat := {rep_totals['civil_code_2021']}",
        f"def anchorSupervision2018Count : Nat := {rep_totals['supervision_law_2018']}",
        f"def anchorBusinessTax2017Count : Nat := {rep_totals['business_tax_repeal_2017']}",
        f"def anchorFemaleLabor2012Count : Nat := {rep_totals['female_labor_2012']}",
        f"def anchorPublicSecurity2006Count : Nat := {rep_totals['public_security_law_2006']}",
        "",
        f"def enactingAdminRepealedCount : Nat := {enacting['admin_regulation']}",
        f"def enactingJiAdjustedCount : Nat := {enacting['judicial_interpretation_adjusted']}",
        f"def enactingJiHistoricalSourceCount : Nat := {enacting['judicial_interpretation_historical_source']}",
        f"def enactingAdjustedTotalCount : Nat := {enacting['adjusted_total']}",
        f"def enactingRawTotalCount : Nat := {enacting['raw_total']}",
        "",
        f"def jlRetiredActiveTotal : Nat := {jl_rec['judicial_links_mirror_active_retired_title_total']}",
        f"def jlRetiredInOverrideCount : Nat := {jl_rec['in_1769_override_repealed_or_superseded']}",
        f"def jlRetiredInFrozen576Count : Nat := {jl_rec['in_frozen_576_live_active']}",
        "",
        f"def limitationReconsiderationCount : Nat := {lim['admin_reconsideration_law_2023']}",
        f"def limitationLitigationCount : Nat := {lim['admin_litigation_law_2015']}",
        "",
        f"def deptConstitutionCount : Nat := {by_dept['宪法']}",
        f"def deptConstitutionalRelatedCount : Nat := {by_dept['宪法相关法']}",
        f"def deptCivilCommercialCount : Nat := {by_dept['民法商法']}",
        f"def deptAdministrativeCount : Nat := {by_dept['行政法']}",
        f"def deptEconomicCount : Nat := {by_dept['经济法']}",
        f"def deptSocialCount : Nat := {by_dept['社会法']}",
        f"def deptEcologyCount : Nat := {by_dept['生态环境法']}",
        f"def deptCriminalCount : Nat := {by_dept['刑法']}",
        f"def deptProceduralCount : Nat := {by_dept['诉讼与非诉讼程序法']}",
        f"def deptCrossUnassignedCount : Nat := {by_dept[UNASSIGNED_DEPT]}",
        "",
        "inductive NormTier where",
        "  | nationalLaw",
        "  | adminRegulation",
        "  | judicialInterpretation",
        "  deriving DecidableEq, Repr",
        "",
        "structure RepealAnchorEntry where",
        "  shortTitle : String",
        "  repealedOn : Nat",
        "  anchorId : String",
        "  deriving DecidableEq, Repr",
        "",
        "structure RepealCascadeWitness where",
        "  itemId : String",
        "  tier : NormTier",
        "  targetShortTitle : String",
        "  anchorId : String",
        "  enactingBasisRepealed : Bool",
        "  sourceKnownRepealed : Bool",
        "  deriving DecidableEq, Repr",
        "",
        "structure RepealedSourceHistoricalWitness where",
        "  itemId : String",
        "  sourceRecordId : String",
        "  sourceRepealedOn : Nat",
        "  referenceDay : Nat",
        "  enactingBasisRepealed : Bool",
        "  deriving DecidableEq, Repr",
        "",
        "structure DanglingParaCascadeWitness where",
        "  itemId : String",
        "  tier : NormTier",
        "  targetShortTitle : String",
        "  citedArticle : Nat",
        "  citedPara : Nat",
        "  actualParas : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure LimitationClashWitness where",
        "  itemId : String",
        "  anchorId : String",
        "  regDays : Nat",
        "  upperFloorDays : Nat",
        "  conflictWindowDays : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "private theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}",
        "    (hx : xs.all p = true) (hy : ys.all p = true) :",
        "    (xs ++ ys).all p = true := by",
        "  simp [List.all_append, hx, hy]",
        "",
        "def repealAnchorRegistry : List RepealAnchorEntry := [",
    ]
    for i, (st, rday, aid) in enumerate(repeal_registry_rows):
        comma = "," if i + 1 < len(repeal_registry_rows) else ""
        lines.append(f'  ⟨"{_lean_escape(st)}", {rday}, "{_lean_escape(aid)}"⟩{comma}')
    lines.extend(
        [
            "]",
            "",
            "def isRepealedUnderAnchor (shortTitle anchorId : String) (day : Nat) : Bool :=",
            "  repealAnchorRegistry.any (fun r =>",
            "    r.shortTitle == shortTitle && r.anchorId == anchorId && r.repealedOn ≤ day)",
            "",
            "def repealWitnessValid (w : RepealCascadeWitness) : Bool :=",
            "  isRepealedUnderAnchor w.targetShortTitle w.anchorId asOfDay && !w.sourceKnownRepealed",
            "",
            "def repealedSourceHistoricalValid (w : RepealedSourceHistoricalWitness) : Bool :=",
            "  decide (w.sourceRepealedOn < w.referenceDay)",
            "",
            "def danglingWitnessValid (w : DanglingParaCascadeWitness) : Bool :=",
            "  decide (w.actualParas < w.citedPara)",
            "",
            "/-- Arithmetic-only witness predicate on given numeric inputs (does NOT adjudicate",
            "regulation clause syntax, special-law exceptions, or calendar-month vs 180-day equivalence). -/",
            "def limitationWitnessValid (w : LimitationClashWitness) : Bool :=",
            "  decide (w.regDays < w.upperFloorDays) &&",
            "  decide (w.conflictWindowDays = w.upperFloorDays - w.regDays)",
            "",
            "/-- Seven non-overlapping cross-level categories partition all 786 items. -/",
            "theorem category_partition_sound :",
            "    repealCascadeCount + amendmentDanglingCount + periodLimitationClashCount +",
            "    staleInstitutionCount + crossTierDefinitionCount + repealedSourceHistoricalCount +",
            "    frozenBaselineStatusLagCount = totalCascadeItems := by decide",
            "",
            "/-- Three statutory tiers partition all 786 cross-level cascade items. -/",
            "theorem three_tier_item_partition_sound :",
            "    tierNationalCount + tierAdminRegCount + tierJudicialInterpCount = totalCascadeItems := by decide",
            "",
            "/-- Source-status adjustment reconciles adjusted counts with raw upstream #1769/#1636/national totals. -/",
            "theorem source_status_reconciliation_sound :",
            "    repealCascadeCount + reclassifiedRepealSourceCount = rawRepealCascadeCount ∧",
            "    amendmentDanglingCount + reclassifiedDanglingSourceCount = rawDanglingRefCount ∧",
            "    reclassifiedRepealSourceCount + reclassifiedDanglingSourceCount = repealedSourceHistoricalCount ∧",
            "    enactingAdjustedTotalCount + enactingJiHistoricalSourceCount = enactingRawTotalCount := by",
            "  decide",
            "",
            "/-- Legislative repeal anchors partition all 90 adjusted refToInactive cascade items. -/",
            "theorem repeal_anchor_partition_sound :",
            "    anchorEcoCode2026Count + anchorCivilCode2021Count + anchorSupervision2018Count +",
            "    anchorBusinessTax2017Count + anchorFemaleLabor2012Count + anchorPublicSecurity2006Count =",
            "    repealCascadeCount := by decide",
            "",
            "/-- Adjusted enacting-clause repealed parent links sum to 15 (12 admin regs + 3 JIs, embedded without double-counting). -/",
            "theorem enacting_basis_repealed_partition_sound :",
            "    enactingAdminRepealedCount + enactingJiAdjustedCount = enactingAdjustedTotalCount := by decide",
            "",
            "/-- Z3 upper-law limitation numeric witnesses partition into 21 reconsideration + 14 litigation entries. -/",
            "theorem limitation_clash_partition_sound :",
            "    limitationReconsiderationCount + limitationLitigationCount = periodLimitationClashCount := by decide",
            "",
            "/-- #1729 mirror_active retired_title citations split into #1769 overridden (58) + frozen 576 set (39). -/",
            "theorem judicial_links_retired_reconciliation_sound :",
            "    jlRetiredInOverrideCount + jlRetiredInFrozen576Count = jlRetiredActiveTotal := by decide",
            "",
            "/-- Nine NPC legal departments plus explicit unassigned bucket partition all 786 items. -/",
            "theorem department_partition_sound :",
            "    deptConstitutionCount + deptConstitutionalRelatedCount + deptCivilCommercialCount +",
            "    deptAdministrativeCount + deptEconomicCount + deptSocialCount + deptEcologyCount +",
            "    deptCriminalCount + deptProceduralCount + deptCrossUnassignedCount = totalCascadeItems := by decide",
            "",
        ]
    )

    repeal_entries = [
        f'⟨"{_lean_escape(it["item_id"])}", {tier_to_ctor[it["tier"]]}, '
        f'"{_lean_escape(it["target_short_title"])}", "{_lean_escape(it["anchor_event_id"])}", '
        f'{"true" if it["enacting_basis_repealed"] else "false"}, false⟩'
        for it in repeal_items
    ]
    lines.extend(
        _emit_chunked_witness_list(
            "repealCascadeWitnesses",
            "RepealCascadeWitness",
            repeal_entries,
            "repealWitnessValid",
            "all_repeal_cascade_witnesses_valid",
            "Every one of the 90 source-adjusted three-tier refToInactive witnesses cites an instrument repealed on or before asOfDay under its recorded anchor and is not from a known-repealed source JI.",
            chunk_size=25,
        )
    )
    lines.extend(
        [
            "/-- Exact witness count and enacting-basis subset count for repealCascadeWitnesses (non-vacuous). -/",
            "theorem repeal_cascade_witness_counts :",
            "    repealCascadeWitnesses.length = repealCascadeCount ∧",
            "    (repealCascadeWitnesses.filter (fun w => w.enactingBasisRepealed)).length = enactingAdjustedTotalCount := by",
            "  decide",
            "",
        ]
    )

    hist_entries = [
        f'⟨"{_lean_escape(it["item_id"])}", "{_lean_escape(it["source_record_id"])}", '
        f'{it["source_repealed_int"]}, {it["reference_day_int"]}, '
        f'{"true" if it["enacting_basis_repealed"] else "false"}⟩'
        for it in hist_items
    ]
    lines.extend(
        _emit_chunked_witness_list(
            "repealedSourceHistoricalWitnesses",
            "RepealedSourceHistoricalWitness",
            hist_entries,
            "repealedSourceHistoricalValid",
            "all_repealed_source_historical_witnesses_valid",
            "Every one of the 8 reclassified historical-source JI citations comes from a JI officially repealed strictly prior to the target repeal anchor or asOfDay.",
            chunk_size=16,
        )
    )
    lines.extend(
        [
            "/-- Exact count and enacting-basis count for reclassified historical-source JI witnesses. -/",
            "theorem repealed_source_historical_witness_counts :",
            "    repealedSourceHistoricalWitnesses.length = repealedSourceHistoricalCount ∧",
            "    (repealedSourceHistoricalWitnesses.filter (fun w => w.enactingBasisRepealed)).length = enactingJiHistoricalSourceCount := by",
            "  decide",
            "",
        ]
    )

    dangling_entries = [
        f'⟨"{_lean_escape(it["item_id"])}", {tier_to_ctor[it["tier"]]}, '
        f'"{_lean_escape(it["target_short_title"])}", {it["cited_article"]}, '
        f'{it["cited_paragraph"]}, {it["actual_paragraphs"]}⟩'
        for it in dangling_items
    ]
    lines.extend(
        _emit_chunked_witness_list(
            "danglingRefWitnesses",
            "DanglingParaCascadeWitness",
            dangling_entries,
            "danglingWitnessValid",
            "all_dangling_ref_witnesses_valid",
            "Every one of the 50 source-adjusted cross-tier dangling paragraph witnesses cites a paragraph strictly exceeding the current upper law article's paragraph count.",
            chunk_size=26,
        )
    )
    lines.extend(
        [
            "/-- Exact witness count for danglingRefWitnesses (non-vacuous). -/",
            "theorem dangling_ref_witness_count :",
            "    danglingRefWitnesses.length = amendmentDanglingCount := by decide",
            "",
        ]
    )

    clash_entries = [
        f'⟨"{_lean_escape(it["item_id"])}", "{_lean_escape(it["anchor_event_id"])}", '
        f'{it["reg_period_days"]}, {it["upper_law_floor_days"]}, {it["conflict_window_days"]}⟩'
        for it in clash_items
    ]
    lines.extend(
        _emit_chunked_witness_list(
            "limitationClashWitnesses",
            "LimitationClashWitness",
            clash_entries,
            "limitationWitnessValid",
            "all_limitation_clash_witnesses_valid",
            "Arithmetic-only bound proof: for all 35 Z3 limitation inputs, regDays < upperFloorDays and conflictWindowDays = upperFloorDays - regDays (clause syntax and statutory 6-month legal applicability remain pending legal review).",
            chunk_size=20,
        )
    )
    lines.extend(
        [
            "/-- Exact witness count for limitationClashWitnesses (non-vacuous). -/",
            "theorem limitation_clash_witness_count :",
            "    limitationClashWitnesses.length = periodLimitationClashCount := by decide",
            "",
            "/-! ## Pure Kernel Theorems: `CnLaw.Kernel.Organization` Institutional Reform & Residual Authority -/",
            "",
            "/-- Universal kernel theorem: for ANY archive, grant, request, and delegation list,",
            "if `resolveOrgAt orgs grant.grantee req.day = .ended reason endedRec` (e.g. an agency",
            "abolished or merged in institutional reform), `evaluateAuthority` can NEVER return `.authorized`. -/",
            "theorem ended_grantee_never_authorized",
            "    (orgs : List OrgRecord) (grant g : AuthorityGrant) (req : AuthorityRequest)",
            "    (delegations : List DelegationLink) (reason : OrgEventKind) (endedRec activeRec : OrgRecord)",
            "    (hended : resolveOrgAt orgs grant.grantee req.day = .ended reason endedRec) :",
            "    evaluateAuthority orgs grant req delegations ≠ .authorized g activeRec := by",
            "  intro hauth",
            "  have hact := (evaluateAuthority_authorized_sound hauth).2.2.2.2.1",
            "  rw [hended] at hact",
            "  cases hact",
            "",
            "-- Controlled institutional-reform archive anchored to 2018 & 2023 State Council reforms",
            "-- (reusing `stateCouncilOrgId`, `nfraOrgId`, and statutory `OrgType` tags from OrganizationAuthority).",
            "-- Modeling boundary (per 国发〔2018〕17号): hanging/rollout dates (`2018-04-10`, `2018-04-16`, `2023-05-18`)",
            "-- act as controlled archive cutover points and do NOT claim instantaneous termination of transitional duties",
            "-- where State Council reform decisions expressly preserve interim performance prior to duty handover.",
            'def prcTerritoryId : TerritoryId := ⟨"cn-national"⟩',
            'def saicOrgId : OrgId := ⟨"cn-saic-legacy"⟩',
            'def samrOrgId : OrgId := ⟨"cn-samr"⟩',
            'def mepOrgId : OrgId := ⟨"cn-mep-legacy"⟩',
            'def meeOrgId : OrgId := ⟨"cn-mee"⟩',
            'def sawsOrgId : OrgId := ⟨"cn-saws-legacy"⟩',
            'def memOrgId : OrgId := ⟨"cn-mem"⟩',
            'def cbircOrgId : OrgId := ⟨"cn-cbirc-legacy"⟩',
            "",
            "def reformOrgArchive : List OrgRecord := [",
            '  { org := saicOrgId, name := "国家工商行政管理总局", orgType := orgTypeDirectAdminAgency',
            "    superior := some stateCouncilOrgId, territory := prcTerritoryId",
            '    functions := ["market_registration", "commercial_supervision"]',
            "    begins := 20010410, ending := some (20180410, .merged), successor := some samrOrgId",
            '    basisRef := "受控档案切换点模型：2001年4月升格正部级（受控前置起点2001-04-10）；2018-03-17全国人大批准方案，取2018-04-10挂牌节点作档案切换点（不否定国发〔2018〕17号职责过渡衔接规则）" },',
            '  { org := samrOrgId, name := "国家市场监督管理总局", orgType := orgTypeDirectAdminAgency',
            "    superior := some stateCouncilOrgId, territory := prcTerritoryId",
            '    functions := ["market_registration", "commercial_supervision", "quality_supervision"]',
            "    begins := 20180410, ending := none, successor := none",
            '    basisRef := "受控档案切换点模型：2018-03-17十三届全国人大一次会议批准《国务院机构改革方案》，取2018-04-10挂牌节点作档案起点（职责移交过渡依国发〔2018〕17号另行核定）" },',
            '  { org := mepOrgId, name := "环境保护部", orgType := orgTypeConstituentDept',
            "    superior := some stateCouncilOrgId, territory := prcTerritoryId",
            '    functions := ["environmental_protection"]',
            "    begins := 20080315, ending := some (20180416, .merged), successor := some meeOrgId",
            '    basisRef := "受控档案切换点模型：2008-03-15十一届全国人大一次会议批准组建；2018-03-17批准方案，取2018-04-16生态环境部挂牌日作档案切换点（过渡履职依国发〔2018〕17号另行核定）" },',
            '  { org := meeOrgId, name := "生态环境部", orgType := orgTypeConstituentDept',
            "    superior := some stateCouncilOrgId, territory := prcTerritoryId",
            '    functions := ["environmental_protection", "climate_change"]',
            "    begins := 20180416, ending := none, successor := none",
            '    basisRef := "受控档案切换点模型：2018-03-17十三届全国人大一次会议批准方案，2018-04-16正式挂牌成立（过渡履职依国发〔2018〕17号另行核定）" },',
            '  { org := sawsOrgId, name := "国家安全生产监督管理总局", orgType := orgTypeDirectAdminAgency',
            "    superior := some stateCouncilOrgId, territory := prcTerritoryId",
            '    functions := ["work_safety_supervision"]',
            "    begins := 20050223, ending := some (20180416, .merged), successor := some memOrgId",
            '    basisRef := "受控档案切换点模型：2005年2月升格国务院直属机构（受控前置起点2005-02-23）；2018-03-17批准方案，取2018-04-16应急管理部挂牌日作档案切换点（过渡履职依国发〔2018〕17号另行核定）" },',
            '  { org := memOrgId, name := "应急管理部", orgType := orgTypeConstituentDept',
            "    superior := some stateCouncilOrgId, territory := prcTerritoryId",
            '    functions := ["work_safety_supervision", "emergency_management"]',
            "    begins := 20180416, ending := none, successor := none",
            '    basisRef := "受控档案切换点模型：2018-03-17十三届全国人大一次会议批准方案，2018-04-16正式挂牌成立（过渡履职依国发〔2018〕17号另行核定）" },',
            '  { org := cbircOrgId, name := "中国银行保险监督管理委员会", orgType := orgTypeDirectPublicInstitution',
            "    superior := some stateCouncilOrgId, territory := prcTerritoryId",
            '    functions := ["banking_insurance_supervision"]',
            "    begins := 20180408, ending := some (20230518, .dissolved), successor := some nfraOrgId",
            '    basisRef := "受控档案切换点模型：2018-04-08挂牌；2023-03-10十四届全国人大一次会议批准方案，取2023-05-18国家金融监管总局挂牌日作档案切换点" },',
            '  { org := nfraOrgId, name := "国家金融监督管理总局", orgType := orgTypeDirectAdminAgency',
            "    superior := some stateCouncilOrgId, territory := prcTerritoryId",
            '    functions := ["banking_insurance_supervision", "financial_consumer_protection"]',
            "    begins := 20230518, ending := none, successor := none",
            '    basisRef := "受控档案切换点模型：2023-03-10改革方案批准组建，2023-05-18正式挂牌成立（国务院直属机构）" }',
            "]",
            "",
            "-- Controlled residual grants modeling unamended statute text still naming pre-reform agencies.",
            "def legacySaicResidualGrant : AuthorityGrant :=",
            '  { grantId := "fixture-legacy-saic-supervision"',
            "    source := .statutorySubstantive",
            "    grantor := none",
            "    grantee := saicOrgId",
            "    allowedGranteeTypes := [orgTypeDirectAdminAgency]",
            '    matters := ["commercial_supervision"]',
            "    territory := .dynamicDivision prcTerritoryId",
            "    begins := 20010410",
            "    ending := none",
            '    basis := { sourceKind := "controlled_fixture", title := "受控复算夹具：未随2018机构改革清理旧称的工商监督授权", citation := "对应跨层级544处机构旧称残留" } }',
            "",
            "def legacyCbircResidualGrant : AuthorityGrant :=",
            '  { grantId := "fixture-legacy-cbirc-supervision"',
            "    source := .statutorySubstantive",
            "    grantor := none",
            "    grantee := cbircOrgId",
            "    allowedGranteeTypes := [orgTypeDirectPublicInstitution]",
            '    matters := ["banking_insurance_supervision"]',
            "    territory := .dynamicDivision prcTerritoryId",
            "    begins := 20180408",
            "    ending := none",
            '    basis := { sourceKind := "controlled_fixture", title := "受控复算夹具：未随2023机构改革清理旧称的银保监监督授权", citation := "对应2023机构改革后银保监会旧称残留" } }',
            "",
            "def successorNfraGrant : AuthorityGrant :=",
            '  { grantId := "fixture-successor-nfra-supervision"',
            "    source := .statutorySubstantive",
            "    grantor := none",
            "    grantee := nfraOrgId",
            "    allowedGranteeTypes := [orgTypeDirectAdminAgency]",
            '    matters := ["banking_insurance_supervision"]',
            "    territory := .dynamicDivision prcTerritoryId",
            "    begins := 20230518",
            "    ending := none",
            '    basis := { sourceKind := "controlled_fixture", title := "受控复算夹具：国家金融监督管理总局承继后的金融监管授权", citation := "2023-05-18正式挂牌承继" } }',
            "",
            "/-- On asOfDay (2026-12-12), all four abolished/merged pre-reform agencies resolve to `.ended`",
            "while all four post-reform successor agencies resolve to `.active`. -/",
            "theorem stale_reform_orgs_ended_at_as_of :",
            "    (match resolveOrgAt reformOrgArchive saicOrgId asOfDay with | .ended .merged _ => true | _ => false) = true ∧",
            "    (match resolveOrgAt reformOrgArchive mepOrgId asOfDay with | .ended .merged _ => true | _ => false) = true ∧",
            "    (match resolveOrgAt reformOrgArchive sawsOrgId asOfDay with | .ended .merged _ => true | _ => false) = true ∧",
            "    (match resolveOrgAt reformOrgArchive cbircOrgId asOfDay with | .ended .dissolved _ => true | _ => false) = true ∧",
            "    (match resolveOrgAt reformOrgArchive samrOrgId asOfDay with | .active _ => true | _ => false) = true ∧",
            "    (match resolveOrgAt reformOrgArchive meeOrgId asOfDay with | .active _ => true | _ => false) = true ∧",
            "    (match resolveOrgAt reformOrgArchive memOrgId asOfDay with | .active _ => true | _ => false) = true ∧",
            "    (match resolveOrgAt reformOrgArchive nfraOrgId asOfDay with | .active _ => true | _ => false) = true := by",
            "  decide",
            "",
            "/-- Invoking an unamended pre-2018 SAIC grant on the controlled archive cutover day 2018-04-10 and asOfDay",
            "is strictly denied as `.granteeNotActive`, whereas on 2018-04-09 under established facts it was `.authorized`. -/",
            "theorem stale_saic_grant_denied_post_2018_reform :",
            "    evaluateAuthority reformOrgArchive legacySaicResidualGrant",
            '      ⟨saicOrgId, "commercial_supervision", 20180410, .established, .established, .negated, false⟩ =',
            "      .denied .granteeNotActive ∧",
            "    evaluateAuthority reformOrgArchive legacySaicResidualGrant",
            '      ⟨saicOrgId, "commercial_supervision", asOfDay, .established, .established, .negated, false⟩ =',
            "      .denied .granteeNotActive ∧",
            "    (match evaluateAuthority reformOrgArchive legacySaicResidualGrant",
            '      ⟨saicOrgId, "commercial_supervision", 20180409, .established, .established, .negated, false⟩ with',
            "     | .authorized _ _ => true | _ => false) = true := by",
            "  decide",
            "",
            "/-- Invoking an unamended pre-2023 CBIRC grant on 2023-05-18 and asOfDay is denied as `.granteeNotActive`,",
            "while 2023-05-17 (day before NFRA launch) was `.authorized`; post-reform NFRA grant authorizes when",
            "factual conditions are `.established` and remains `.undetermined` when factual conditions are `.undetermined`. -/",
            "theorem stale_cbirc_grant_denied_and_nfra_tristate_post_2023 :",
            "    evaluateAuthority reformOrgArchive legacyCbircResidualGrant",
            '      ⟨cbircOrgId, "banking_insurance_supervision", 20230518, .established, .established, .negated, false⟩ =',
            "      .denied .granteeNotActive ∧",
            "    evaluateAuthority reformOrgArchive legacyCbircResidualGrant",
            '      ⟨cbircOrgId, "banking_insurance_supervision", asOfDay, .established, .established, .negated, false⟩ =',
            "      .denied .granteeNotActive ∧",
            "    (match evaluateAuthority reformOrgArchive legacyCbircResidualGrant",
            '      ⟨cbircOrgId, "banking_insurance_supervision", 20230517, .established, .established, .negated, false⟩ with',
            "     | .authorized _ _ => true | _ => false) = true ∧",
            "    (match evaluateAuthority reformOrgArchive successorNfraGrant",
            '      ⟨nfraOrgId, "banking_insurance_supervision", asOfDay, .established, .established, .negated, false⟩ with',
            "     | .authorized _ _ => true | _ => false) = true ∧",
            "    evaluateAuthority reformOrgArchive successorNfraGrant",
            '      ⟨nfraOrgId, "banking_insurance_supervision", asOfDay, .established, .undetermined, .negated, false⟩ =',
            "      .undetermined .exerciseConditionUndetermined := by",
            "  decide",
            "",
            "/-! ## Pure Kernel Theorems: `CnLaw.Kernel.InterpretiveAuthority` Repeal-Window Cascade -/",
            "",
            "/-- Universal kernel theorem: for ANY competence policy, authorization record, and calendar day,",
            "if `a.basis.activeOn day = false` (e.g. after an official repeal date), `authorize` can NEVER",
            "yield `.authorized` or `.authorizedPendingFiling`, and `bindingForConclusion` is strictly `false`. -/",
            "theorem inactive_ji_never_binding (policy : CompetencePolicy)",
            "    (a : InterpretiveAuthorization) (day : Nat)",
            "    (hinact : a.basis.activeOn day = false) :",
            "    bindingForConclusion policy a day = false ∧",
            "    effectOf a (authorize policy a day) = .none := by",
            "  unfold bindingForConclusion effectOf authorize",
            "  by_cases hev : evidenceComplete a = true",
            "  · simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte]",
            "    cases hc : carrierConsistent a <;> simp only []",
            "    · cases hcomp : competentOn policy a <;> simp only []",
            "      · by_cases hproc : procedureOk a = true",
            "        · simp only [hproc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]",
            "          cases hdoc : documentNumberConsistent a <;> simp only []",
            "          · by_cases hlt : day < a.publication.effectiveOn",
            "            · simp [hlt]",
            "            · simp [hlt, hinact]",
            "          · simp",
            "          · simp",
            "        · simp [hproc]",
            "      · simp",
            "      · simp",
            "    · simp",
            "    · simp",
            "  · simp [hev]",
            "",
            "-- Concrete boundary fixture for `eda1324300e6` (《两高关于办理侵犯知识产权刑事案件具体应用法律若干问题的解释（三）》,",
            "-- 法释〔2020〕10号, effective 2020-09-14 per mirror, officially repealed 2025-04-26 by 法释〔2025〕5号 Art. 31).",
            "-- Controlled fixture inputs for publishedOn/filingDeadlineOn/evidenceKnownOn isolate the repeal boundary.",
            "def ipCriminalJi3Fixture (verifiedText : Bool) : InterpretiveAuthorization :=",
            "  { basis := {",
            "      kind := .judicialInterpretation",
            '      sourceTitle := "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件具体应用法律若干问题的解释（三）"',
            '      documentNumber := "法释〔2020〕10号"',
            "      effectiveDate := some 20200914",
            "      endDate := some 20250426",
            "    }",
            "    issuer := .organization supremeCourtIdentity.expected",
            "    matter := .trialApplication",
            "    procedure := {",
            "      passedJudicialCommittee := true",
            "      publishedAsOfficialGazette := verifiedText",
            '      documentNumber := "法释〔2020〕10号"',
            "      documentNumberIssuer := some supremeCourtIdentity.expected",
            "      numberMatchesForm := true",
            "      formIsRecognized := true",
            "    }",
            "    publication := {",
            "      publishedOn := 20200914",
            "      effectiveOn := 20200914",
            "      filingDeadlineOn := 20201014",
            "      evidenceKnownOn := some 20201001",
            "    }",
            "    issuerVerified := .established",
            "    textVerified := if verifiedText then .established else .undetermined",
            "    factsVerified := if verifiedText then .established else .undetermined }",
            "",
            "/-- On 2025-04-26 (法释〔2025〕5号 effective/repeal day) and asOfDay (2026-12-12), even under a",
            "controlled full-evidence fixture, `eda1324300e6` is strictly rejected as `.unauthorized .expiredOrRepealed`",
            "with zero binding effect. -/",
            "theorem ip_criminal_ji3_repealed_at_20250426 :",
            "    authorize competence (ipCriminalJi3Fixture true) 20250426 = .unauthorized .expiredOrRepealed ∧",
            "    authorize competence (ipCriminalJi3Fixture true) asOfDay = .unauthorized .expiredOrRepealed ∧",
            "    effectOf (ipCriminalJi3Fixture true) (authorize competence (ipCriminalJi3Fixture true) asOfDay) = .none ∧",
            "    bindingForConclusion competence (ipCriminalJi3Fixture true) asOfDay = false := by",
            "  decide",
            "",
            "/-- Non-vacuity boundary: on 2025-04-25 (the day immediately preceding repeal by 法释〔2025〕5号),",
            "the same controlled full-evidence fixture was `.authorized` and binding. -/",
            "theorem ip_criminal_ji3_active_day_before_repeal :",
            "    authorize competence (ipCriminalJi3Fixture true) 20250425 = .authorized ∧",
            "    bindingForConclusion competence (ipCriminalJi3Fixture true) 20250425 = true := by",
            "  decide",
            "",
            "/-- Epistemic boundary: when mirror text/facts remain unverified (`verifiedText = false`),",
            "`authorize` returns `.pendingVerification` and `bindingForConclusion = false`, illustrating why",
            "unverified mirror entries require independent official-repeal reconciliation outside raw mirror status. -/",
            "theorem ip_criminal_ji3_mirror_unverified_stays_pending :",
            "    authorize competence (ipCriminalJi3Fixture false) asOfDay = .pendingVerification ∧",
            "    bindingForConclusion competence (ipCriminalJi3Fixture false) asOfDay = false := by",
            "  decide",
            "",
            "end CnLaw.Generated.CrossLevelCascadeAudit",
            "",
        ]
    )
    return "\n".join(lines)


def render_cross_level_report(
    items: list[dict[str, Any]],
    anchor_timeline: dict[str, Any],
    summary: dict[str, Any],
) -> str:
    """Render comprehensive Chinese technical report reports/cross_level_cascade_audit.md."""
    inv = summary["three_tier_inventory"]
    by_cat = summary["counts_by_category"]
    by_tier = summary["counts_by_tier"]
    by_dc = summary["counts_by_department_and_category"]
    rec = anchor_timeline["reconciliations"]
    src_adj = rec["source_status_adjustment"]
    jl_rec = rec["judicial_links_retired_title_vs_ji_static_ref_to_inactive"]
    ed_tot = rec["edition_links_alignment_totals"]
    vr_tot = rec["admin_regs_version_regression_totals"]
    cw_tot = rec["authority_crosswalk_455_totals"]
    enacting = summary["enacting_basis_repealed_totals"]

    lines: list[str] = [
        "# 全国性法律 ↔ 国务院行政法规 ↔ 两高司法解释三层联动级联与位阶汇总报告（阶段四）",
        "",
        f"> **基准日**：`{AS_OF_DATE}` · **固定语料锚点**：`lexifina/china-law@{PINNED_MIRROR_COMMIT[:10]}` · "
        "**方法论**：零大模型确定性三层聚合 + `CnLaw.Kernel.Organization` & `CnLaw.Kernel.InterpretiveAuthority` 纯内核证成（严格区分已证成事实、给定期限输入数值边界、机械候选与官本核校边界）",
        "> 本文件由 `scripts/cross_level_cascade_audit.py` 自动生成，严禁手改。",
        "",
        "## 一、三层规范全景基线与数据边界",
        "",
        "| 规范层级 | 固定镜像/目录规模 | 扫描/待核基线 | 纳入本阶段四三层联动项 | 口径与证据边界说明 |",
        "| --- | ---: | ---: | ---: | --- |",
        f"| **第一层：全国性法律** | {inv['national_law']['catalog_total']} 部（现行 {inv['national_law']['live_scanned']} + 废止 {inv['national_law']['repealed_in_mirror']}） | {inv['national_law']['articles_scanned']:,} 条 / {inv['national_law']['paragraphs_scanned']:,} 款 / {inv['national_law']['references_checked']:,} 引用 | **{by_tier['national_law']}** | 静态体检共 {inv['national_law']['static_faults_total']} 项；剔除 1 项纯单法内部标点失衡后全部 136 项纳入三层联动 |",
        f"| **第二层：国务院行政法规** | {inv['admin_regulation']['mirror_directories_total']} 目录（现行 {inv['admin_regulation']['lock_status_counts']['in_force']}、修正 {inv['admin_regulation']['lock_status_counts']['amended']}、废止 {inv['admin_regulation']['lock_status_counts']['repealed']}、待核 {inv['admin_regulation']['lock_status_counts']['undetermined']}） | {inv['admin_regulation']['articles_scanned']:,} 条 / {inv['admin_regulation']['paragraphs_scanned']:,} 款 / {inv['admin_regulation']['references_checked']:,} 引用 | **{by_tier['admin_regulation']}** | 含静态体检 {inv['admin_regulation']['static_faults_total']} 项（其中 {inv['admin_regulation']['enacting_basis_repealed_count']} 处制定依据第1条直指已废止上位法，已标注不重复计数；另显式标注 {inv['admin_regulation']['known_stale_mechanical_false_positives']} 处已知机械子串误报 `50c469f885fb`）+ Z3 期限数值下界对照 {inv['admin_regulation']['z3_upper_law_limitation_clashes']} 项；另记司法部库独有 {inv['admin_regulation']['official_only_not_in_mirror']} 部、上游勘误 {inv['admin_regulation']['upstream_errata_count']} 项及相邻版本数值回归 {vr_tot['adjacent_pairs']} 对（{vr_tot['threshold_changes']} 处门槛变化、{vr_tot['reversed_bounds']} 处历史倒挂） |",
        f"| **第三层：两高司法解释** | {inv['judicial_interpretation']['mirror_directories_total']} 末端目录（排除 {inv['judicial_interpretation']['historical_trees_excluded']} 个历史树） | 镜像筛选待核 **576 件**（{inv['judicial_interpretation']['articles_scanned']:,} 条 / {inv['judicial_interpretation']['references_checked']:,} 引用） | **{by_tier['judicial_interpretation']}** | **576 件系沿用 `#1769` 冻结覆盖表的镜像筛选待核集合，非官本全量现行有效证明**；阶段三全量 576 件经 `InterpretiveAuthority` 证成 `.pendingVerification`，`#455` 精选 {cw_tot['curated_total']}/{cw_tot['mirror_matched_total']} 精准衔接（{cw_tot['docno_stripped_in_mirror']} 件镜像缺字号）；阶段四官本核查识别 **5 件**已废止解释仍留冻结 576 集合（不宣称其余 571 件均已官本确认有效），将其下游 **8 项**引用从现行级联移入历史来源引用，保留静态跨层级 68 项 + 历史来源 8 项 + 基线废止勘误 5 项（剔除 4 项单件标点失衡） |",
        f"| **三层合计（去重不重计）** | — | — | **{summary['total_cascade_items']}** | `proved` **{summary['counts_by_basis'].get('proved', 0)}** + `mechanical` **{summary['counts_by_basis'].get('mechanical', 0)}** + `official_erratum` **{summary['counts_by_basis'].get('official_erratum', 0)}** |",
        "",
        "### 七类非重叠联动项统计总览（含来源效力纠偏对账）",
        "",
        "| 类别代码 | 中文含义 | 性质（basis） | 数量 | 证明/复核边界 |",
        "| --- | --- | --- | ---: | --- |",
        f"| `repeal_cascade_lag` | {CATEGORY_LABELS_ZH['repeal_cascade_lag']} | `proved` | **{by_cat['repeal_cascade_lag']}** | 上游原始 97 项剔除 7 项已废止历史来源后保留 **90 项**（含制定依据 **15 处** = 行政法规 12 + 司法解释 3）；证成目标上位规范已于基准日前废止，来源自身未做全量官本有效性证明 |",
        f"| `amendment_dangling_ref` | {CATEGORY_LABELS_ZH['amendment_dangling_ref']} | `proved` | **{by_cat['amendment_dangling_ref']}** | 上游原始 51 项剔除 1 项已废止历史来源（`23381085d8bf`）后保留 **50 项**；证成现行上位法实有款数严格少于被援引款号（`actualParas < citedPara`），具体移位/适用须复核 |",
        f"| `period_limitation_clash` | {CATEGORY_LABELS_ZH['period_limitation_clash']} | `proved`（仅限给定输入数值边界） | **{by_cat['period_limitation_clash']}** | 仅证成给定期限输入下 `15 < 60`（21 项）或 `15 < 180`（14 项，**180 日仅为法定“六个月”的保守算术下界**）及差值宽度；条文句法、复议/直接起诉并列修饰对象与特别法例外均留待法学复核 |",
        f"| `stale_institution_residual` | {CATEGORY_LABELS_ZH['stale_institution_residual']} | `mechanical` | **{by_cat['stale_institution_residual']}** | 跨三层 14 组旧机关名称映射（含 1 处显式标注的机械子串误报 `50c469f885fb`）；旧法清理与改革职责过渡衔接须法学复核 |",
        f"| `cross_tier_definition_divergence` | {CATEGORY_LABELS_ZH['cross_tier_definition_divergence']} | `mechanical` | **{by_cat['cross_tier_definition_divergence']}** | 严格遵循法律术语相对性原则：仅作同名异义机械候选打包，绝不直接定性为下位法抵触上位法 |",
        f"| `repealed_source_historical_ref` | {CATEGORY_LABELS_ZH['repealed_source_historical_ref']} | `official_erratum` | **{by_cat['repealed_source_historical_ref']}** | 从上游原始 `refToInactive`（7 项）与 `danglingRef`（1 项）中剔除的已废止历史司法解释引用（`3322cdf6b3ef` 6 项、`f7b5b9df53ed` 1 项、`23381085d8bf` 1 项），均证成 `sourceRepealedOn < referenceDay` |",
        f"| `frozen_baseline_status_lag` | {CATEGORY_LABELS_ZH['frozen_baseline_status_lag']} | `official_erratum` | **{by_cat['frozen_baseline_status_lag']}** | 显式单列阶段四核实已由最高法明文废止但仍留在冻结 576 集合的 **5 件**司法解释（`eda1324300e6`、`a1f065e3ab64`、`3322cdf6b3ef`、`f7b5b9df53ed`、`23381085d8bf`）；不宣称已穷尽其余 571 件 |",
        "",
        "## 二、上位法废止/法典化级联滞后清单（来源纠偏后 90 项 `proved`；原始 97 = 90 + 7 历史来源）",
        "",
        "| 立法废止/法典化节点 | 施行/废止日 | 全国性法律 | 行政法规（含制定依据） | 司法解释（纠偏后，含制定依据） | 已剔除已废止来源 | 纠偏后合计（原始） | 主要受波及已废止法源 |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for entry in anchor_timeline["repeal_anchors"]:
        bt = entry["by_tier"]
        eb = entry["enacting_basis_repealed_counts"]
        top_targets = "、".join(
            f"《{t}》({c})" for t, c in list(entry["by_repealed_target"].items())[:4]
        )
        adm_cell = (
            f"{bt['admin_regulation']}（制定依据 {eb['admin_regulation']}）"
            if eb["admin_regulation"]
            else str(bt["admin_regulation"])
        )
        ji_cell = (
            f"{bt['judicial_interpretation']}（制定依据 {eb['judicial_interpretation']}）"
            if eb["judicial_interpretation"]
            else str(bt["judicial_interpretation"])
        )
        tot_cell = (
            f"**{entry['total_hits']}**（原始 {entry['raw_upstream_hits']}）"
            if entry["excluded_repealed_source_hits"]
            else f"**{entry['total_hits']}**"
        )
        lines.append(
            f"| {entry['title_zh']} | `{entry['effective_date']}` | {bt['national_law']} | "
            f"{adm_cell} | {ji_cell} | {entry['excluded_repealed_source_hits']} | {tot_cell} | {top_targets} |"
        )

    lines.extend(
        [
            "",
            "### 关键口径对账：来源效力纠偏与 `#1729` `retired_title`（97 处）↔ `#1769` `refToInactive`（原始 17 / 纠偏后 10）",
            "",
            f"- **来源效力纠偏（不改写冻结基线，显式单列剔除）**：`#1769` 原始检出 `refToInactive` 共 **{src_adj['raw_ji_ref_to_inactive']} 处**（含序言制定依据 {enacting['raw_total'] - enacting['admin_regulation']} 处），"
            f"其中 **{src_adj['reclassified_repealed_source_ref_to_inactive']} 处**（含序言制定依据 {enacting['judicial_interpretation_historical_source']} 处）来自已于 `2026-08-15` 前经最高法明文废止的历史司法解释："
            "① `3322cdf6b3ef`（《环境侵权责任纠纷解释》，法释〔2015〕12号，已由[法释〔2023〕5号第29条](https://www.court.gov.cn/zixun/xiangqing/408932.html)自 `2023-09-01` 起废止，原产生 6 处引用含 1 处序言制定依据，新解释 `953047c9b726` 亦在冻结集合内）；"
            "② `f7b5b9df53ed`（《矿业权纠纷解释》，法释〔2017〕12号，已由[法释〔2026〕2号第23条](https://www.court.gov.cn/fabu/xiangqing/487001.html)自 `2026-02-01` 起废止，原产生 1 处序言制定依据引用，新解释 `a50ae5366978` 亦在冻结集合内）。"
            f"剔除后，三层现行级联滞后为 **{src_adj['adjusted_repeal_cascade_total']} 项**（其中司法解释 **{src_adj['adjusted_ji_ref_to_inactive']} 处**、制定依据 **{enacting['adjusted_total']} 处**）。",
            f"- **`#1729` `retired_title` 口径对账**：`results/judicial_links/` 在 `mirror_active`（583 目录）中共检出 **{jl_rec['judicial_links_mirror_active_retired_title_total']} 处** `retired_title` 引用："
            f"其中 **{jl_rec['in_1769_override_repealed_or_superseded']} 处**（6 件司法解释）已被 `#1769` 7 项废止/替代覆盖表排除；"
            f"其余 **{jl_rec['in_frozen_576_live_active']} 处**（15 件）留在冻结 576 集合内（含过渡适用条款与废止声明）。",
            "",
            "## 三、上位法修订条号/款项断链（纠偏后 50 项；原始 51 = 50 + 1 历史来源）与期限数值下界对照（35 项）",
            "",
            f"对照 `#1729` `edition_links` 全量 **{ed_tot['total']}** 条跨版本条号历史回查记录（`same_number` {ed_tot['same_number']}、`text_changed` {ed_tot['text_changed']}、`no_window` {ed_tot['no_window']}、`renumbered` {ed_tot['renumbered']}），"
            f"上游 51 项 `danglingRef` 剔除 1 项已由[法释〔2026〕7号第14条](https://www.court.gov.cn/zixun/xiangqing/497911.html)自 `2026-05-01` 起废止的旧解释（`23381085d8bf`，法释〔2021〕4号）后，保留 **50 项**（行政法规 1 + 司法解释 49），按目标上位法分布如下：",
            "",
            "| 目标上位全国性法律 | 所属法律部门 | 行政法规断链 | 司法解释断链（纠偏后） | 已剔除已废止来源 | 断链合计 | `#1729` 历史回查（移位/异文/缺窗） |",
            "| --- | --- | ---: | ---: | ---: | ---: | --- |",
        ]
    )
    for row in anchor_timeline["upper_law_amendment_dangling_targets"]:
        ed = row["edition_links_alignment"]
        ed_str = (
            f"总 {ed['total']}（移位 {ed['renumbered']} / 异文 {ed['text_changed']} / 缺窗 {ed['no_window']}）"
            if ed["total"] > 0
            else "未纳入 `#1729` 历史对齐子集"
        )
        lines.append(
            f"| 《{row['target_short_title']}》 | {row['department']} | {row['by_tier']['admin_regulation']} | "
            f"{row['by_tier']['judicial_interpretation']} | {row['excluded_repealed_source_hits']} | "
            f"**{row['total_hits']}** | {ed_str} |"
        )

    lines.extend(
        [
            "",
            "### 行政法规复议/起诉期限给定期限输入数值下界对照（35 项算术见证，法律适用待核）",
            "",
            "> **严格证据边界**：下表 `proved` 结论**仅限给定数值输入（行政法规抽取日数 vs 上位法基准下界）的严格算术不等式与差值宽度**。"
            "《行政诉讼法》第46条第1款法定一般直接起诉期限为**六个月**（自然月计算），`180` 日仅为保守算术下界，不等同于法定六个月；"
            "凡行政法规条文将申请复议与直接起诉并列规定（如《学校卫生工作条例》第37条中十五日是否同时约束直接起诉），或可能涉及特别法律例外时，具体法律适用结论一律保留为**待法学专家复核**。",
            "",
            "| 上位法期限基准 | 法定期限原文与模型下界 | 所属部门 | 条文输入数 | 涉及行政法规数 | 给定输入算术差值窗 | 法律适用状态 |",
            "| --- | --- | --- | ---: | ---: | --- | --- |",
        ]
    )
    for entry in anchor_timeline["upper_law_limitation_anchors"]:
        window = (
            "第 16–60 日（算术差值 45 日）"
            if entry["upper_floor_days"] == 60
            else "第 16–180 日（保守下界算术差值 165 日）"
        )
        lines.append(
            f"| 《{entry['target_statute']}》（`{entry['effective_date']}`） | {entry['statutory_period_text']} | "
            f"{entry['department']} | **{entry['total_hits']}** | {entry['distinct_regulations']} | {window} | 待法学复核 |"
        )

    lines.extend(
        [
            "",
            "## 四、机构改革失效名称残留（544 项 `mechanical`）、跨层级定义差异（54 项）与冻结基线废止勘误（5 项）",
            "",
            f"- **机构改革失效名称残留（{by_cat['stale_institution_residual']} 项 `mechanical`）**：跨三层共汇总全国性法律 98 处、行政法规 437 处、司法解释 9 处，收敛至 **{summary['stale_institution_mapping_count']} 组**「旧称 → 现行承继机构」映射：",
        ]
    )
    for entry in anchor_timeline["institutional_reform_anchors"]:
        top_pairs = "；".join(
            f"`{k}` ({v})" for k, v in list(entry["by_institution_mapping"].items())[:5]
        )
        fp_tail = (
            f"（其中显式标注已知机械子串误报 **{entry['known_mechanical_false_positives']} 处**：`50c469f885fb`，《海洋石油勘探开发环境保护管理条例》第4条「城乡建设环境保护部」被上游子串误匹配为「环境保护部」）"
            if entry["known_mechanical_false_positives"]
            else ""
        )
        lines.append(
            f"  - **{entry['anchor_id']}（`{entry['effective_date']}`）**：共 **{entry['total_hits']} 处**（法律 {entry['by_tier']['national_law']} / 行政法规 {entry['by_tier']['admin_regulation']} / 司法解释 {entry['by_tier']['judicial_interpretation']}）；高频映射：{top_pairs}{fp_tail}。"
        )
    lines.extend(
        [
            f"- **跨层级/跨法定义差异候选（{by_cat['cross_tier_definition_divergence']} 项 `mechanical`）**：含全国性法律跨法 15 组 + 行政法规对照上位全国性法律 39 组。全部严守「法律术语相对性」原则，仅列为机械候选打包移交部门法专家复核，不自动判定为下位法抵触上位法。",
            f"- **冻结镜像基线已知官方废止残留（{by_cat['frozen_baseline_status_lag']} 项 `official_erratum`）**：以下 5 件司法解释经最高法官网核实已于基准日前废止，但仍留在 `#1769`/`#2173` 冻结 576 集合内（**本表仅列阶段四已核实项，不代表其余 571 件均经官本确认为现行有效**）：",
            "",
            "| 镜像记录 ID | 原发文字号 | 官方废止日 | 废止依据与新旧并存情况 | 剔除的下游静态引用 |",
            "| --- | --- | --- | --- | ---: |",
        ]
    )
    for fe in anchor_timeline["frozen_baseline_ji_repeal_errata"]:
        coexist = (
            f"新解释 `{fe['successor_in_frozen_576_id']}` 亦在冻结 576 中"
            if fe["successor_in_frozen_576_id"]
            else (
                f"缺顿号异写副本 `{fe['sibling_repealed_record_id']}` 已标 `repealed`"
                if fe["sibling_repealed_record_id"]
                else "镜像未更新废止标记"
            )
        )
        lines.append(
            f"| `{fe['record_id']}` | {fe['document_number']} | `{fe['repealed_on']}` | "
            f"[{fe['repealing_instrument']}]({fe['repealing_official_url']})（{coexist}） | **{fe['reclassified_downstream_static_hits']}** |"
        )

    lines.extend(
        [
            "",
            "## 五、分部门法学专家评审包导航（零 Lean 代码，严格零硬猜路由）",
            "",
            "本阶段四在隔离目录 [`reports/expert_review_packets/cross_level/`](expert_review_packets/cross_level/README.md) 下按九大部门法及「跨部门或未标唯一上位法」单列分册输出（不覆写第一期全国 310 部法律评审包）：",
            "- **严格零硬猜部门路由口径**：全国性法律条目保留其法定所属部门；行政法规与司法解释的废止/断链/期限/定义项按目标上位法部门路由；机构旧称残留仅在**全部**明示制定依据均已解析且指向**唯一**部门时归入对应分册，凡缺少制定依据、跨多部门或存在未解析制定依据（如《最高人民法院关于北京金融法院案件管辖的规定》所引《全国人大常委会关于设立北京金融法院的决定》）者，一律诚实归入「跨部门或未标唯一上位法」分册。",
            "",
            "| 部门分册 | 废止滞后 | 条号断链 | 期限下界对照 | 机构旧称残留 | 定义差异候选 | 已废止来源引用 | 基线废止勘误 | 合计 | 评审包文件 |",
            "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
        ]
    )
    for zh, _, fn in DEPARTMENT_SLOTS:
        c = by_dc[zh]
        lines.append(
            f"| {zh} | {c['repeal_cascade_lag']} | {c['amendment_dangling_ref']} | {c['period_limitation_clash']} | "
            f"{c['stale_institution_residual']} | {c['cross_tier_definition_divergence']} | "
            f"{c['repealed_source_historical_ref']} | {c['frozen_baseline_status_lag']} | "
            f"**{c['total']}** | [{fn}](expert_review_packets/cross_level/{fn}) |"
        )

    lines.extend(
        [
            "",
            "## 六、`CnLaw/Generated/CrossLevelCascadeAudit.lean` 证明边界与纯内核定理",
            "",
            "- **离线一致性核验与信任边界（`python scripts/cross_level_cascade_audit.py --check`）**：校验全部 17 份上游承诺文件与 `summary.json` 中 `upstream_input_sha256` 的离线一致性（防止单边漂移；经授权的基线更新仍须结合 Git 差异审查核验）；拒绝 JSON 重复键、`bool`/`int` 类型混淆、杂项文件与非法子目录；逐字节比对三份 JSON/JSONL、本报告、全部 11 份分部门评审包及 Lean 证书文本；前向追踪全部 90+8+50+35 项见证 ID 并核对 `sync_registry` 公开定理清单。",
            "- **统计守恒与全量见证定理（零 `sorry`、零自定义 `axiom`、零 `native_decide`，共 24 条公开定理）**：`category_partition_sound`、`three_tier_item_partition_sound`、`source_status_reconciliation_sound`（证成 `90+7=97`、`50+1=51`、`7+1=8`、`15+2=17`）、`repeal_anchor_partition_sound`、`enacting_basis_repealed_partition_sound`、`limitation_clash_partition_sound`、`judicial_links_retired_reconciliation_sound`、`department_partition_sound`、`all_repeal_cascade_witnesses_valid` + `repeal_cascade_witness_counts`（90 项 / 15 项制定依据）、`all_repealed_source_historical_witnesses_valid` + `repealed_source_historical_witness_counts`（8 项逐项证成 `sourceRepealedOn < referenceDay`）、`all_dangling_ref_witnesses_valid` + `dangling_ref_witness_count`（50 项）、`all_limitation_clash_witnesses_valid` + `limitation_clash_witness_count`（35 项给定输入算术不等式）。",
            "- **`CnLaw.Kernel.Organization` 机构改革失效授权定理**：通用全称定理 `ended_grantee_never_authorized` 与 2018/2023 受控机构改革档案切换边界定理 `stale_reform_orgs_ended_at_as_of`、`stale_saic_grant_denied_post_2018_reform`、`stale_cbirc_grant_denied_and_nfra_tristate_post_2023`（挂牌日作受控档案切换点，过渡职责衔接仍依国发〔2018〕17号等规定另行核定）。",
            "- **`CnLaw.Kernel.InterpretiveAuthority` 废止时间窗级联定理**：通用全称定理 `inactive_ji_never_binding` 与 `法释〔2020〕10号`（`eda1324300e6`）被 `法释〔2025〕5号` 废止边界定理 `ip_criminal_ji3_repealed_at_20250426`、`ip_criminal_ji3_active_day_before_repeal`、`ip_criminal_ji3_mirror_unverified_stays_pending`。",
            "",
        ]
    )
    return "\n".join(lines)


def render_expert_review_packets(
    items: list[dict[str, Any]],
    summary: dict[str, Any],
) -> dict[str, str]:
    """Render zero-Lean-code departmental review packets under reports/expert_review_packets/cross_level/."""
    by_dc = summary["counts_by_department_and_category"]
    out: dict[str, str] = {}

    readme_lines: list[str] = [
        "# 跨层级「法律 ↔ 行政法规 ↔ 司法解释」分部门法学专家评审包（阶段四）",
        "",
        f"> **基准日**：`{AS_OF_DATE}` · **总计**：**{summary['total_cascade_items']} 项**跨层级联动记录（`proved` {summary['counts_by_basis'].get('proved', 0)} · `mechanical` {summary['counts_by_basis'].get('mechanical', 0)} · `official_erratum` {summary['counts_by_basis'].get('official_erratum', 0)}）。",
        "> 本目录完全屏蔽 Lean 代码，严格区分「已证成事实（含给定期限输入数值边界，条文适用待核）」「机械候选」与「官方废止勘误/历史来源」，供法学教授与实务专家直接批注；不改动上级目录既有的全国 310 部法律一期评审包。",
        "> 本目录全部文件由 `scripts/cross_level_cascade_audit.py` 自动生成，严禁手改。",
        "",
        "## 复核定性标准（对齐 `AGENTS.md` 第一条第 2 款）",
        "",
        "- `legislativeDefect`：立法技术瑕疵、上位法废止/修订后未同步清理造成的实质断链或期限下限倒挂；",
        "- `interpretiveGap`：有待司法解释、行政解释或实施细则进一步明确口径的规范衔接空白；",
        "- `constructiveLeave`：立法有意留白、按机构改革方案过渡承继或遵循法律术语相对性的合理作用域差异；",
        "- `falsePositive`：经核查官方最新文本、条文句法结构、过渡条款或配套解释后确认不存在问题的初筛误报。",
        "",
        "## 部门分册导航",
        "",
        "| 部门分册 | 废止滞后 | 条号断链 | 期限下界对照 | 机构旧称残留 | 定义差异候选 | 已废止来源引用 | 基线废止勘误 | 合计 | 文件 |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for zh, _, fn in DEPARTMENT_SLOTS:
        c = by_dc[zh]
        readme_lines.append(
            f"| {zh} | {c['repeal_cascade_lag']} | {c['amendment_dangling_ref']} | {c['period_limitation_clash']} | "
            f"{c['stale_institution_residual']} | {c['cross_tier_definition_divergence']} | "
            f"{c['repealed_source_historical_ref']} | {c['frozen_baseline_status_lag']} | "
            f"**{c['total']}** | [{fn}]({fn}) |"
        )
    readme_lines.append("")
    out["README.md"] = "\n".join(readme_lines)

    for zh, _, fn in DEPARTMENT_SLOTS:
        dept_items = [it for it in items if it["department"] == zh]
        c = by_dc[zh]
        plines: list[str] = [
            f"# 跨层级法学专家评审包：{zh}",
            "",
            f"> **基准日**：`{AS_OF_DATE}` · **本分册合计**：**{c['total']} 项**（废止滞后 {c['repeal_cascade_lag']} · 条号断链 {c['amendment_dangling_ref']} · 期限下界对照 {c['period_limitation_clash']} · 机构旧称残留 {c['stale_institution_residual']} · 定义差异候选 {c['cross_tier_definition_divergence']} · 已废止来源引用 {c['repealed_source_historical_ref']} · 基线废止勘误 {c['frozen_baseline_status_lag']}）",
            "> 本文件由 `scripts/cross_level_cascade_audit.py` 自动生成，零代码展示；返回总览见 [README.md](README.md) 与 [三层联动汇总报告](../../cross_level_cascade_audit.md)。",
            "",
        ]
        if not dept_items:
            plines.extend(
                [
                    "本部门在当前三层跨层级静态与 Z3 联动排查基线中 **无待复核候选（0 项）**。",
                    "",
                ]
            )
            out[fn] = "\n".join(plines)
            continue

        # 1. Proved & official_erratum items: list EVERY item exhaustively for expert sign-off
        high_signal_cats = (
            "repeal_cascade_lag",
            "amendment_dangling_ref",
            "period_limitation_clash",
            "repealed_source_historical_ref",
            "frozen_baseline_status_lag",
        )
        for cat in high_signal_cats:
            sub = [it for it in dept_items if it["category"] == cat]
            if not sub:
                continue
            plines.append(f"## {CATEGORY_LABELS_ZH[cat]}（共 {len(sub)} 项）")
            plines.append("")
            for idx, it in enumerate(sub, 1):
                tier_zh = TIER_LABELS_ZH[it["tier"]]
                extra = ""
                if cat == "repeal_cascade_lag" and it.get("enacting_basis_repealed"):
                    extra = " · **制定依据直指已废止上位法**"
                elif cat == "amendment_dangling_ref":
                    extra = f" · 援引第 {it['cited_article']} 条第 {it['cited_paragraph']} 款（现行仅 {it['actual_paragraphs']} 款）"
                elif cat == "period_limitation_clash":
                    if it["z3_kind"] == "litigation-limitation-clash":
                        extra = f" · 抽取输入 {it['reg_period_days']} 日 vs 保守下界 {it['upper_law_floor_days']} 日（法定六个月，算术差值 {it['conflict_window_days']} 日，适用待核）"
                    else:
                        extra = f" · 抽取输入 {it['reg_period_days']} 日 vs 法定 {it['upper_law_floor_days']} 日（算术差值 {it['conflict_window_days']} 日，适用待核）"
                elif cat == "repealed_source_historical_ref":
                    extra = f" · 来源解释已于 `{it['source_repealed_on']}` 废止（非现行滞后）"

                plines.extend(
                    [
                        f"### {idx}. `{it['item_id']}`｜[{tier_zh}] {it['citation']}{extra}",
                        "",
                        f"- **关联目标/锚点**：{it['target_citation']}（锚点 `{it['anchor_event_id']}`，日期 `{it['anchor_date']}`）",
                        f"- **出处链接**：<{it['official_url']}>",
                    ]
                )
                if cat == "period_limitation_clash":
                    plines.append(f"- **法定期限口径**：{it['statutory_upper_period_text']}")
                    plines.append(f"- **核查与算术边界说明**：{it['explanation']}")
                elif cat == "repealed_source_historical_ref":
                    plines.append(
                        f"- **来源废止依据**：{it['source_repealing_instrument']}（<{it['source_repealing_official_url']}>）"
                    )
                    plines.append(f"- **核查说明**：{it['explanation']}")
                else:
                    plines.append(f"- **核查说明**：{it['explanation']}")
                plines.extend(
                    [
                        f"- **证据边界**：{it['evidence_boundary']}",
                        "- **专家复核结论**：`[ ] legislativeDefect` / `[ ] interpretiveGap` / `[ ] constructiveLeave` / `[ ] falsePositive`",
                        "- **复核批注**：",
                        "",
                    ]
                )

        # 2. Cross-tier definition divergence (mechanical): list ALL items in this department
        def_sub = [it for it in dept_items if it["category"] == "cross_tier_definition_divergence"]
        if def_sub:
            plines.append(
                f"## {CATEGORY_LABELS_ZH['cross_tier_definition_divergence']}（共 {len(def_sub)} 项，严守法律术语相对性）"
            )
            plines.append("")
            for idx, it in enumerate(def_sub, 1):
                tier_zh = TIER_LABELS_ZH[it["tier"]]
                plines.extend(
                    [
                        f"### {idx}. `{it['item_id']}`｜[{tier_zh}] {it['citation']} ↔ {it['target_citation']}",
                        "",
                        f"- **出处链接**：<{it['official_url']}>",
                        f"- **机械比对摘要**：{it['explanation']}",
                        f"- **证据边界**：{it['evidence_boundary']}",
                        "- **专家复核结论**：`[ ] legislativeDefect` / `[ ] interpretiveGap` / `[ ] constructiveLeave` / `[ ] falsePositive`",
                        "- **复核批注**：",
                        "",
                    ]
                )

        # 3. Stale institution residuals (mechanical): grouped summary table + known FP disclosure
        stale_sub = [it for it in dept_items if it["category"] == "stale_institution_residual"]
        if stale_sub:
            plines.append(
                f"## {CATEGORY_LABELS_ZH['stale_institution_residual']}（共 {len(stale_sub)} 项，按改革映射汇总）"
            )
            plines.append("")
            plines.append(
                "> 注：机构旧称残留属批量机械初筛线索；下表按「旧机构名称 → 现行承继机构」聚合全部频次并附代表条文，完整逐条记录见 `results/cross_level_cascade/cascade_items.jsonl`。"
            )
            plines.append("")
            plines.append("| 旧机构名称 | 现行承继机构 | 改革节点 | 命中条文数 | 涉及规范数 | 代表条文示例（最多 3 处） |")
            plines.append("| --- | --- | --- | ---: | ---: | --- |")
            groups: dict[tuple[str, str, str], list[dict[str, Any]]] = defaultdict(list)
            for it in stale_sub:
                groups[(it["old_institution"], it["target_citation"], it["anchor_event_id"])].append(it)
            for (old_org, new_org, aid), gitems in sorted(
                groups.items(), key=lambda kv: (-len(kv[1]), kv[0])
            ):
                distinct_insts = len({g["source_instrument"] for g in gitems})
                samples = "；".join(
                    f"{g['citation']}（`{g['item_id']}`"
                    + ("，已知机械子串误报" if g["known_mechanical_false_positive"] else "")
                    + "）"
                    for g in gitems[:3]
                )
                plines.append(
                    f"| {old_org} | {new_org} | `{aid}` | **{len(gitems)}** | {distinct_insts} | {samples} |"
                )

            fps = [it for it in stale_sub if it["known_mechanical_false_positive"]]
            if fps:
                plines.append("")
                plines.append("### 本分册已知机械子串误报说明")
                plines.append("")
                for fp in fps:
                    plines.append(
                        f"- `{fp['item_id']}`（{fp['citation']}）：{fp['false_positive_note']}"
                    )

            plines.extend(
                [
                    "",
                    "- **本类统一复核意见**：`[ ] 建议批量修法更新名称（legislativeDefect）` / `[ ] 维持机构改革方案承继解释（constructiveLeave）` / `[ ] 存在实质职权切分争议需专案拆解（interpretiveGap）` / `[ ] 机械误报（falsePositive）`",
                    "",
                ]
            )

        out[fn] = "\n".join(plines)
    return out


def build_exports_payload(root: Path = ROOT) -> dict[str, bytes]:
    """Generate the complete deterministic map of relative path -> UTF-8 LF bytes."""
    items, anchor_timeline, summary = synthesize_cross_level_cascade(root)
    lean_text = generate_lean_certificate(items, anchor_timeline, summary)
    report_text = render_cross_level_report(items, anchor_timeline, summary)
    packets = render_expert_review_packets(items, summary)

    payload: dict[str, bytes] = {
        "results/cross_level_cascade/summary.json": _encode_json_bytes(summary),
        "results/cross_level_cascade/anchor_timeline.json": _encode_json_bytes(anchor_timeline),
        "results/cross_level_cascade/cascade_items.jsonl": _encode_jsonl_bytes(items),
        "reports/cross_level_cascade_audit.md": report_text.encode("utf-8"),
        "CnLaw/Generated/CrossLevelCascadeAudit.lean": lean_text.encode("utf-8"),
    }
    for fn, text in sorted(packets.items()):
        payload[f"reports/expert_review_packets/cross_level/{fn}"] = text.encode("utf-8")
    return payload


def extract_lean_witness_ids(lean_text: str) -> dict[str, list[str]]:
    """Extract witness itemIds embedded in CrossLevelCascadeAudit.lean chunk lists."""
    out: dict[str, list[str]] = {
        "repealCascadeWitnesses": [],
        "repealedSourceHistoricalWitnesses": [],
        "danglingRefWitnesses": [],
        "limitationClashWitnesses": [],
    }
    current_base: str | None = None
    for line in lean_text.splitlines():
        m_def = re.match(
            r"^private def (repealCascadeWitnesses|repealedSourceHistoricalWitnesses|danglingRefWitnesses|limitationClashWitnesses)_chunk\d+ : List ",
            line,
        )
        if m_def:
            current_base = m_def.group(1)
            continue
        if current_base is not None:
            if line.strip() == "]":
                current_base = None
                continue
            m_id = re.match(r'^\s*⟨"([0-9a-f]{12})",', line)
            if m_id:
                out[current_base].append(m_id.group(1))
    return out


def validate_item_schema_and_types(items: list[dict[str, Any]]) -> None:
    """Strictly validate exact runtime types (rejecting bool-for-int confusion) and invariants."""
    seen: set[str] = set()
    for idx, it in enumerate(items, 1):
        lbl = f"cascade_items.jsonl:{idx}"
        item_id = _require_type(it, "item_id", str, lbl)
        if not re.fullmatch(r"[0-9a-f]{12}", item_id):
            raise ValueError(f"{lbl}: invalid item_id format {item_id!r}")
        if item_id in seen:
            raise ValueError(f"{lbl}: duplicate item_id {item_id!r}")
        seen.add(item_id)
        cat = _require_type(it, "category", str, lbl)
        if cat not in CATEGORIES:
            raise ValueError(f"{lbl}: unknown category {cat!r}")
        tier = _require_type(it, "tier", str, lbl)
        if tier not in TIERS:
            raise ValueError(f"{lbl}: unknown tier {tier!r}")
        _require_type(it, "basis", str, lbl)
        _require_type(it, "anchor_event_id", str, lbl)
        _require_type(it, "anchor_date", str, lbl)
        dept = _require_type(it, "department", str, lbl)
        if dept not in DEPT_ORDER:
            raise ValueError(f"{lbl}: unknown department {dept!r}")
        _require_type(it, "department_routing_basis", str, lbl)
        _require_type(it, "source_artifact", str, lbl)
        _require_type(it, "source_id", str, lbl)
        _require_type(it, "source_instrument", str, lbl)
        _require_type(it, "citation", str, lbl)
        _require_type(it, "target_citation", str, lbl)
        _require_type(it, "official_url", str, lbl)
        _require_type(it, "explanation", str, lbl)
        _require_type(it, "evidence_boundary", str, lbl)

        if cat == "repeal_cascade_lag":
            _require_type(it, "enacting_basis_repealed", bool, lbl)
            _require_type(it, "target_short_title", str, lbl)
        elif cat == "repealed_source_historical_ref":
            _require_type(it, "upstream_fault_kind", str, lbl)
            _require_type(it, "source_record_id", str, lbl)
            _require_type(it, "source_document_number", str, lbl)
            _require_type(it, "source_repealed_on", str, lbl)
            sr = _require_type(it, "source_repealed_int", int, lbl)
            rd = _require_type(it, "reference_day_int", int, lbl)
            if not (sr < rd):
                raise ValueError(f"{lbl}: expected source_repealed_int < reference_day_int ({sr} vs {rd})")
            _require_type(it, "source_repealing_instrument", str, lbl)
            _require_type(it, "source_repealing_official_url", str, lbl)
            _require_type(it, "target_short_title", str, lbl)
            _require_type(it, "enacting_basis_repealed", bool, lbl)
        elif cat == "amendment_dangling_ref":
            _require_type(it, "target_short_title", str, lbl)
            ca = _require_type(it, "cited_article", int, lbl)
            cp = _require_type(it, "cited_paragraph", int, lbl)
            ap = _require_type(it, "actual_paragraphs", int, lbl)
            if not (ca >= 1 and ap < cp):
                raise ValueError(f"{lbl}: invalid dangling paragraph bounds ({ca}, {cp}, {ap})")
            ed_sum = _require_type(it, "edition_links_summary", dict, lbl)
            ed_total = _require_type(ed_sum, "total", int, f"{lbl}.edition_links_summary")
            ed_same = _require_type(ed_sum, "same_number", int, f"{lbl}.edition_links_summary")
            ed_ren = _require_type(ed_sum, "renumbered", int, f"{lbl}.edition_links_summary")
            ed_chg = _require_type(ed_sum, "text_changed", int, f"{lbl}.edition_links_summary")
            ed_nw = _require_type(ed_sum, "no_window", int, f"{lbl}.edition_links_summary")
            if ed_total != ed_same + ed_ren + ed_chg + ed_nw:
                raise ValueError(f"{lbl}: edition_links_summary partition mismatch")
        elif cat == "period_limitation_clash":
            _require_type(it, "target_short_title", str, lbl)
            _require_type(it, "z3_kind", str, lbl)
            _require_type(it, "lean_decl", str, lbl)
            _require_type(it, "proof_scope", str, lbl)
            _require_type(it, "legal_applicability_status", str, lbl)
            _require_type(it, "statutory_upper_period_text", str, lbl)
            _require_type(it, "upstream_z3_note", str, lbl)
            rd = _require_type(it, "reg_period_days", int, lbl)
            ud = _require_type(it, "upper_law_floor_days", int, lbl)
            wd = _require_type(it, "conflict_window_days", int, lbl)
            if not (rd < ud and wd == ud - rd):
                raise ValueError(f"{lbl}: invalid limitation clash bounds ({rd}, {ud}, {wd})")
        elif cat == "stale_institution_residual":
            _require_type(it, "old_institution", str, lbl)
            unres = _require_type(it, "unresolved_parent_laws", list, lbl)
            if any(type(x) is not str for x in unres):
                raise ValueError(f"{lbl}: unresolved_parent_laws must be list[str]")
            _require_type(it, "known_mechanical_false_positive", bool, lbl)
            _require_type(it, "false_positive_note", str, lbl)
        elif cat == "cross_tier_definition_divergence":
            _require_type(it, "target_short_title", str, lbl)
        elif cat == "frozen_baseline_status_lag":
            _require_type(it, "target_short_title", str, lbl)
            _require_type(it, "sibling_repealed_record_id", str, lbl)
            _require_type(it, "successor_in_frozen_576_id", str, lbl)
            _require_type(it, "mirror_provenance_url", str, lbl)
            linked = _require_type(it, "linked_national_law_ids", list, lbl)
            if not linked or any(type(x) is not str for x in linked):
                raise ValueError(f"{lbl}: linked_national_law_ids must be non-empty list[str]")


def _check_exact_directory_regular_files(directory: Path, expected_names: set[str], label: str) -> None:
    """Verify directory contains ONLY regular non-symlink files matching expected_names (rejects stray subdirs)."""
    if not directory.is_dir() or directory.is_symlink():
        raise ValueError(f"{label}: expected regular directory")
    entries = list(directory.iterdir())
    non_regular = sorted(p.name for p in entries if p.is_symlink() or not p.is_file())
    if non_regular:
        raise ValueError(
            f"Unexpected non-regular entries (subdirectories/symlinks) in {label}: {non_regular}"
        )
    actual_names = {p.name for p in entries}
    if actual_names != expected_names:
        raise ValueError(
            f"Unexpected file set in {label}: "
            f"extra={sorted(actual_names - expected_names)}, "
            f"missing={sorted(expected_names - actual_names)}"
        )


def verify_committed_artifacts(root: Path = ROOT) -> None:
    """Strict offline verification of all Phase 4 committed artifacts against pinned upstream inputs."""
    expected_payload = build_exports_payload(root)

    committed_summary_path = root / "results/cross_level_cascade/summary.json"
    committed_timeline_path = root / "results/cross_level_cascade/anchor_timeline.json"
    committed_items_path = root / "results/cross_level_cascade/cascade_items.jsonl"
    committed_lean_path = root / "CnLaw/Generated/CrossLevelCascadeAudit.lean"

    for rel in sorted(expected_payload):
        p = root / rel
        if not p.is_file() or p.is_symlink():
            raise ValueError(f"Missing committed regular file artifact: {rel}")

    # 1. Strict JSON/JSONL parse with duplicate-key rejection & exact runtime type validation
    committed_summary = _load_strict_json(committed_summary_path)
    committed_timeline = _load_strict_json(committed_timeline_path)
    committed_items = _load_strict_jsonl(committed_items_path)
    if type(committed_summary) is not dict or type(committed_timeline) is not dict:
        raise ValueError("Committed summary/anchor_timeline must be JSON objects")
    validate_item_schema_and_types(committed_items)

    # 2. Verify upstream input SHA-256 manifest completeness & match
    expected_summary = _strict_json_loads(
        expected_payload["results/cross_level_cascade/summary.json"].decode("utf-8"),
        label="expected_summary",
    )
    pinned_map = committed_summary.get("upstream_input_sha256")
    if type(pinned_map) is not dict:
        raise ValueError("summary.json: upstream_input_sha256 must be a dict")
    expected_pins = expected_summary["upstream_input_sha256"]
    if set(pinned_map.keys()) != set(expected_pins.keys()):
        raise ValueError(
            f"summary.json: upstream_input_sha256 key mismatch: "
            f"missing={sorted(set(expected_pins) - set(pinned_map))}, "
            f"extra={sorted(set(pinned_map) - set(expected_pins))}"
        )
    for rel, exp_hash in expected_pins.items():
        if pinned_map.get(rel) != exp_hash:
            raise ValueError(
                f"summary.json: upstream SHA-256 mismatch for {rel}: "
                f"committed={pinned_map.get(rel)} != live={exp_hash}"
            )

    # 3. Verify canonical byte-for-byte equality across ALL generated artifacts (no CRLF/BOM/drift)
    for rel, exp_bytes in sorted(expected_payload.items()):
        actual_bytes = (root / rel).read_bytes()
        if actual_bytes.startswith(b"\xef\xbb\xbf"):
            raise ValueError(f"{rel}: UTF-8 BOM is forbidden")
        if b"\r\n" in actual_bytes:
            raise ValueError(f"{rel}: CRLF line endings are forbidden")
        if actual_bytes != exp_bytes:
            raise ValueError(
                f"Committed artifact out of sync with deterministic regeneration: {rel}"
            )

    # 4. Reject stray files AND stray subdirectories/symlinks in output directories (N1)
    _check_exact_directory_regular_files(
        root / "results/cross_level_cascade",
        {"summary.json", "anchor_timeline.json", "cascade_items.jsonl"},
        "results/cross_level_cascade/",
    )
    _check_exact_directory_regular_files(
        root / "reports/expert_review_packets/cross_level",
        {"README.md"} | {fn for _, _, fn in DEPARTMENT_SLOTS},
        "reports/expert_review_packets/cross_level/",
    )

    # 5. Forward-check Lean witness IDs and sync_registry public theorem discovery
    lean_text = committed_lean_path.read_text(encoding="utf-8")
    lean_witnesses = extract_lean_witness_ids(lean_text)
    expected_repeal_ids = [
        it["item_id"] for it in committed_items if it["category"] == "repeal_cascade_lag"
    ]
    expected_hist_ids = [
        it["item_id"] for it in committed_items if it["category"] == "repealed_source_historical_ref"
    ]
    expected_dangling_ids = [
        it["item_id"] for it in committed_items if it["category"] == "amendment_dangling_ref"
    ]
    expected_clash_ids = [
        it["item_id"] for it in committed_items if it["category"] == "period_limitation_clash"
    ]
    if lean_witnesses["repealCascadeWitnesses"] != expected_repeal_ids:
        raise ValueError("Lean repealCascadeWitnesses IDs do not match cascade_items.jsonl")
    if lean_witnesses["repealedSourceHistoricalWitnesses"] != expected_hist_ids:
        raise ValueError("Lean repealedSourceHistoricalWitnesses IDs do not match cascade_items.jsonl")
    if lean_witnesses["danglingRefWitnesses"] != expected_dangling_ids:
        raise ValueError("Lean danglingRefWitnesses IDs do not match cascade_items.jsonl")
    if lean_witnesses["limitationClashWitnesses"] != expected_clash_ids:
        raise ValueError("Lean limitationClashWitnesses IDs do not match cascade_items.jsonl")

    public_thms = set(sync_registry.scan_public_theorems_in_source(lean_text))
    required_thms = {
        f"{LEAN_MODULE}.category_partition_sound",
        f"{LEAN_MODULE}.three_tier_item_partition_sound",
        f"{LEAN_MODULE}.source_status_reconciliation_sound",
        f"{LEAN_MODULE}.repeal_anchor_partition_sound",
        f"{LEAN_MODULE}.enacting_basis_repealed_partition_sound",
        f"{LEAN_MODULE}.limitation_clash_partition_sound",
        f"{LEAN_MODULE}.judicial_links_retired_reconciliation_sound",
        f"{LEAN_MODULE}.department_partition_sound",
        f"{LEAN_MODULE}.all_repeal_cascade_witnesses_valid",
        f"{LEAN_MODULE}.repeal_cascade_witness_counts",
        f"{LEAN_MODULE}.all_repealed_source_historical_witnesses_valid",
        f"{LEAN_MODULE}.repealed_source_historical_witness_counts",
        f"{LEAN_MODULE}.all_dangling_ref_witnesses_valid",
        f"{LEAN_MODULE}.dangling_ref_witness_count",
        f"{LEAN_MODULE}.all_limitation_clash_witnesses_valid",
        f"{LEAN_MODULE}.limitation_clash_witness_count",
        f"{LEAN_MODULE}.ended_grantee_never_authorized",
        f"{LEAN_MODULE}.stale_reform_orgs_ended_at_as_of",
        f"{LEAN_MODULE}.stale_saic_grant_denied_post_2018_reform",
        f"{LEAN_MODULE}.stale_cbirc_grant_denied_and_nfra_tristate_post_2023",
        f"{LEAN_MODULE}.inactive_ji_never_binding",
        f"{LEAN_MODULE}.ip_criminal_ji3_repealed_at_20250426",
        f"{LEAN_MODULE}.ip_criminal_ji3_active_day_before_repeal",
        f"{LEAN_MODULE}.ip_criminal_ji3_mirror_unverified_stays_pending",
    }
    if public_thms != required_thms:
        raise ValueError(
            f"Public theorem inventory mismatch in {LEAN_MODULE}: "
            f"missing={sorted(required_thms - public_thms)}, "
            f"extra={sorted(public_thms - required_thms)}"
        )


def write_all_artifacts(root: Path = ROOT) -> list[str]:
    payload = build_exports_payload(root)
    written: list[str] = []
    for rel, data_bytes in sorted(payload.items()):
        dest = root / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data_bytes)
        written.append(rel)
    return written


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="Regenerate all Stage 4 cross-level artifacts")
    mode.add_argument("--check", action="store_true", help="Verify committed Stage 4 artifacts offline")
    args = parser.parse_args(argv)

    if args.write:
        written = write_all_artifacts(ROOT)
        verify_committed_artifacts(ROOT)
        print(f"Wrote and verified {len(written)} Stage 4 cross-level artifacts.")
        return 0

    try:
        verify_committed_artifacts(ROOT)
    except (ValueError, FileNotFoundError) as exc:
        print(f"CROSS-LEVEL CASCADE CHECK FAILED: {exc}", file=sys.stderr)
        return 1
    print("Stage 4 cross-level cascade offline verification passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
