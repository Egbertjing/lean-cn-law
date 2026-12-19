"""Offline research regressions. Run from a checkout with the repository Lean toolchain."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PINS = {
    "64": ("人民法院不予支持", ("仅以", "合同约定不得对违约金进行调整", "主张不予调整违约金", "人民法院不予支持")),
    "1176": ("自愿参加", ("自愿参加", "一定风险", "其他参加者的行为", "不得请求其他参加者",
                       "故意或者重大过失的除外", "活动组织者的责任适用")),
    "90": ("应当主动停车让行", ("通行或者停留", "应当主动停车让行", "除非", "明确示意机动车先通过")),
    "189": ("可以根据", ("排他性合作条款", "未经直播平台同意", "其他平台从事类似业务",
                     "请求予以减少", "实际损失难以确定", "可以根据", "实际收益为参考基础")),
}


def ordered(text, anchors):
    """The deliberately weak baseline used only to reproduce the counterexamples."""
    at = 0
    for anchor in anchors:
        start = text.find(anchor, at)
        if start < 0:
            return False
        at = start + len(anchor)
    return True


def sites(old, new, cue):
    return [i for i in range(len(old) + 1)
            if new.startswith(cue, i) and new[:i] + new[i + len(cue):] == old]


def compare(ref, url, text, target):
    """Only permit reusing the pinned text. A diagnostic does not settle a new reading."""
    if url != ref["url"]:
        return "source"
    old = ref["text"]
    text = "".join(text.split())
    if text == old:
        return "same"
    for cue in ("并非", "并不是"):
        if old.count(target) == 1 and sites(old, text, cue) == [old.index(target)]:
            return "scope"
    return "unresolved"


def check_sources(docs):
    for key, (target, anchors) in PINS.items():
        ref = docs[key]
        old, url = ref["text"], ref["url"]
        assert ordered(old, anchors) and old.count(target) == 1
        inserted = old.replace(target, "并非" + target)
        assert ordered(inserted, anchors)
        other = docs["189" if key == "90" else "90"]["url"]
        assert compare(ref, other, old, target) == "source"
        assert compare(ref, url, old, target) == "same"
        assert compare(ref, url, old.replace(target, "\n " + target), target) == "same"
        assert compare(ref, url, inserted, target) == "scope"
        for replacement in ("", target * 2, "未必" + target, "并非并非" + target):
            assert compare(ref, url, old.replace(target, replacement), target) == "unresolved"
        print(key, "ordered anchors retained,", "source" if key == "189" else "scope", "blocked")
    text = docs["64"]["text"].replace("仅以", "以")
    assert not ordered(text, PINS["64"][1])
    assert compare(docs["64"], docs["64"]["url"], text, PINS["64"][0]) == "unresolved"

    # A request and the authority to decide on it have different subjects.
    for action in ("增加", "适当减少"):
        assert "当事人可以请求人民法院或者仲裁机构予以" + action in docs["114"]["text"]
        assert "人民法院或者仲裁机构可以根据当事人的请求予以" + action in docs["585"]["text"]
    assert "本案适用的" in docs["189ref"]["text"] and "合同法》第114条" in docs["189ref"]["text"]

    # Group true histories by observed texts before testing the inverse operation.
    histories = distinct = ambiguous = 0
    for doc in docs.values():
        old = doc["text"]
        for cue in ("不", "未", "并非", "不得"):
            edits = defaultdict(list)
            for i in range(len(old) + 1):
                edits[old[:i] + cue + old[i:]].append(i)
            for new, indices in edits.items():
                assert sites(old, new, cue) == indices
                histories += len(indices)
                distinct += 1
                ambiguous += len(indices) > 1
    assert (histories, distinct, ambiguous) == (8344, 8327, 17)
    print("insertions, distinct pairs, ambiguous pairs:", histories, distinct, ambiguous)


def check_pairs():
    """Compute each pair on one completion, never on a Cartesian product of answers."""
    counts = Counter()
    hidden = []
    for pattern in product("01*", repeat=4):
        pairs = set()
        for row in product("01", repeat=4):
            if all(p in ("*", x) for p, x in zip(pattern, row)):
                a, b, c, d = (x == "1" for x in row)
                refusal = a and b and not c and not d
                pairs.add((a and not refusal, a and not b and not (c or d)))
        assert pairs
        flips = {x != y for x, y in pairs}
        a, _, c, d = pattern
        assert (flips == {False}) == (a == "0" or c == d == "0")
        assert (flips == {True}) == (a == "1" and "1" in (c, d))
        counts["mixed" if len(flips) == 2 else "changed" if True in flips else "stable"] += 1
        if True in flips and {x for x, _ in pairs} == {y for _, y in pairs}:
            hidden.append("".join(pattern))
    assert counts == {"stable": 33, "changed": 15, "mixed": 33}
    assert len(hidden) == 9 and "1**0" in hidden and "**00" not in hidden
    print(dict(counts), "hidden:", *hidden)
    # Compare exact truth tables, not just numbers or marginal projections.
    return [(int(a and not (b and not (c or d))), int(a and not b and not c and not d))
            for a, b, c, d in product((False, True), repeat=4)]


def check_lean(expected):
    # Keep unrelated imports and bindings out of the replay. Stop on any slice drift.
    path = ROOT / "CnLaw/Semantics/CivilCommercial/Tort/LiabilityBoundaries.lean"
    lines = path.read_text(encoding="utf-8").splitlines()
    model = "\n".join(lines[24:48] + ["end CnLaw.Semantics.TortLiabilityBoundaries", ""])
    assert sha256(model.encode()).hexdigest() == "f00c6d3b892528bdee3df2191cdc98798eeff55f580701a9f96557b1d764c32d"
    study = (HERE / "Scope.lean").read_text(encoding="utf-8")
    names = ["InterpretationScope." + x for x in re.findall(r"^theorem (\w+)", study, re.M)]
    assert len(names) == 28
    bridge = """
open CnLaw.Semantics.TortLiabilityBoundaries
theorem attached (vol risk byParticipant intent gross : Bool) :
    ((selfRiskParticipantOutcome (!vol) risk byParticipant intent gross == .noLiability) ≠
      (!(vol && risk) && byParticipant && !intent && !gross)) ↔
      risk = false ∧ byParticipant = true ∧ intent = false ∧ gross = false := by
  cases vol <;> cases risk <;> cases byParticipant <;> cases intent <;> cases gross <;> decide
"""
    bridge += """
open InterpretationScope
#eval [false, true].flatMap fun a => [false, true].flatMap fun b =>
  [false, true].flatMap fun c => [false, true].map fun d =>
    2 * (passes16 a b c d).toNat + (flat a b (c || d)).toNat
"""
    names.append("attached")
    audit = "\n".join("#print axioms " + name for name in names)
    out = subprocess.check_output(["lean", "--stdin"], cwd=ROOT, encoding="utf-8",
                                  input=model + study + bridge + audit + "\n")
    assert json.loads(out.splitlines()[0]) == [2 * x + y for x, y in expected]
    for name in names:
        line = next(s for s in out.splitlines() if s.startswith("'" + name + "' "))
        if "does not depend on any axioms" not in line:
            deps = re.fullmatch(r"'.+' depends on axioms: \[(.+)\]", line)
            assert deps and set(deps[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, line
    print("checked:", len(names), "Lean proofs including the participant model bridge")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
    source = (HERE / "sources.json").read_text(encoding="utf-8")
    assert sha256(source.encode()).hexdigest() == "9177791c76e39c18b8e17298a772c476d4998bde071e0b473f9edfec1165b99c"
    check_sources(json.loads(source))
    check_lean(check_pairs())
