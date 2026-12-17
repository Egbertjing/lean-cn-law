# RuleGauge contributors · MIT · see data/government_procurement/LICENSE
"""Cross-check the Fraction oracle against integer predicates and pairwise order."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json

from oracle import evaluate, require
from scenarios import ROOT, change, config, offer, quotes, render


def int_flags(c, sample):
    """No sorting or division. Count levels at or below the scaled candidate."""
    prices = [b["price"] for b in sample]
    levels = set(prices) if c["distinct"] else prices
    ceiling = c["budget"] if c["limit"] == 0 else c["limit"]
    result = {}
    for b in sample:
        p100 = 100*b["price"]
        reasons = 8 if b["expert"] else 0
        if p100*len(prices) < c["meanPct"]*sum(prices):
            reasons |= 1
        if len(levels) >= 2 and sum(c["secondPct"]*p <= p100 for p in levels) <= 1:
            reasons |= 2
        if p100 < c["capPct"]*ceiling:
            reasons |= 4
        result[b["id"]] = reasons
    return result


def integer_reference(c):
    """Compute the independent expected trace without calling the oracle."""
    submitted = c["bids"]
    cleared = [b for b in submitted if b["qualified"]]
    pool = {b["id"]: b for b in cleared if b["conforming"] and
            b["price"] <= c["budget"] and (not c["limit"] or b["price"] <= c["limit"])}
    brands = {i: b["brand"] if c["goods"] else i for i, b in pool.items()}
    initial = dict(reference=[], flags=[], pending=[], rejected=[], valid=[],
                   base=0, selected=[], ranks=[], ties=[False, False])
    for stage, size in (("noOpen", len(submitted)), ("noEvaluate", len(cleared)),
                        ("shortPool", len(set(brands.values())))):
        if size < 3:
            return dict(initial, stage=stage)
    masks = int_flags(c, list(pool.values()))
    pending = [i for i in pool if masks[i] and pool[i]["review"] == 0]
    rejected = [i for i in pool if masks[i] and pool[i]["review"] == 2]
    valid = [i for i in pool if not masks[i] or pool[i]["review"] == 1]
    initial.update(reference=list(pool), flags=[list(e) for e in masks.items()],
                   pending=pending, rejected=rejected, valid=valid)
    if pending:
        return dict(initial, stage="review")
    if len({brands[i] for i in valid}) < 3:
        return dict(initial, stage="shortValid")

    price = {i: pool[i]["price"] for i in valid}
    net = {i: price[i]*100-int(pool[i]["sme"])*price[i]*c["discount"] for i in valid}
    minimum = min(net.values())
    initial["base"] = minimum

    def difference(i, j):
        return ((pool[i]["quality"]-pool[j]["quality"])*net[i]*net[j] +
                c["unit"]*c["weight"]*minimum*(net[j]-net[i]))

    leaders = [i for i in valid if all(brands[i] != brands[j] or difference(i, j) >= 0
                                       for j in valid)]
    tied_brands = {b for b, count in Counter(brands[i] for i in leaders).items() if count > 1}
    if tied_brands and not c["decisions"]:
        return dict(initial, stage="brandPending")
    need = set(tied_brands)
    for i in c["decisions"]:
        if i not in leaders or brands[i] not in need:
            return dict(initial, stage="invalidDecision")
        need.remove(brands[i])
    if need:
        return dict(initial, stage="invalidDecision")
    selected = [i for i in leaders if brands[i] not in tied_brands or i in c["decisions"]]

    def rank(i, by):
        return 1+sum((difference(j, i), by[i]-by[j]) > (0, 0) for j in selected)

    places = [[i, rank(i, price), rank(i, net)] for i in selected]
    return dict(initial, stage="ranked", selected=selected, ranks=places,
                ties=[sum(r[j] == 1 for r in places) > 1 for j in (1, 2)])


def check(c, label=""):
    got = evaluate(c)
    expected = integer_reference(c)
    if got != expected:
        raise AssertionError((label, c, got, expected))
    return got


def fixtures():
    raw = (ROOT/"scenarios.json").read_bytes()
    require(raw == render().encode(), "scenarios.json differs from generator")
    records = json.loads(raw)
    results = {}
    stage = Counter()
    hits = Counter()
    for item in records:
        key = item["key"]
        r = check(item["input"], key)
        require(r == item["expected"], key)
        results[key] = r
        stage[r["stage"]] += 1
        hits.update(mask for _, mask in r["flags"])
    require(len(stage) == 8 and len(hits) == 16, "incomplete coverage")

    def masks(key):
        return [n for _, n in results[key]["flags"]]

    for value in range(16):
        require(masks(f"mask_{value:02}") == [value, 0, 0, 0], "all masks")
    for family, bit in [("mean", 1), ("second", 2), ("cap", 4), ("all_three", 7)]:
        for suffix, want in [("below", bit), ("equal", 0), ("above", 0)]:
            key = f"{family}_{suffix}"
            require(masks(key)[0] == want and not any(masks(key)[1:]), key)
    for key, want in [("second_tied_multiplicity", [0, 0, 0, 0]),
                      ("second_tied_distinct", [2, 2, 0, 0]),
                      ("cap_above_machine_precision", [4, 0, 0]),
                      ("cap_sme_raw_price", [0, 0, 0]),
                      ("pending_before_short", [7, 4, 0, 0])]:
        require(masks(key) == want, key)
    for label, bit in [("second", 2), ("mean", 1)]:
        before, resampled = "frozen_"+label, "resampled_"+label
        require(masks(before)[:2] == [7, 0] and masks(resampled)[0] == bit, label)
        require(2 in results[before]["valid"] and 2 in results[resampled]["rejected"], label)
    require(results["frozen_second"]["stage"] == "ranked" and
            results["resampled_second"]["stage"] == "shortValid", "noncascade")
    for label in ("external", "same_y", "sme_expert"):
        pending, passed, failed = (results[f"flip_{label}_{i}"] for i in range(3))
        require(pending["stage"] == "review" and pending["pending"] == [5] and
                passed["base"] == 8800 and passed["ranks"][0] == [2, 1, 1] and
                failed["rejected"] == [5] and failed["base"] == 10000 and
                failed["ranks"][0] == [1, 1, 1], label)
    require(5 not in results["flip_same_y_1"]["selected"], "nonleading price setter")
    require(results["flip_sme_unflagged"]["base"] == 8800 and
            not any(masks("flip_sme_unflagged")), "discount used too early")
    require(results["gate_skip_multiple"]["reference"] == [5, 17, 3], "early filters")
    require(results["pending_before_short"]["stage"] == "review" and
            results["pending_before_short"]["valid"] == [1, 9], "pending before quantity")
    require(results["decision_lower_than_global"]["stage"] == "brandPending",
            "brand tie must be resolved even below the global leader")
    require(results["decision_two_exact"]["selected"] == [2, 4, 6], "ordering")
    require(results["decision_two_repeat"]["stage"] == "invalidDecision", "duplicate choices")
    require(results["rank_adjusted_only"]["ties"] == [False, True] and
            results["rank_original_only"]["ties"] == [True, False] and
            results["rank_reverse"]["ranks"] == [[9, 1, 2], [2, 2, 1], [7, 3, 3]],
            "ranking tie breaker")
    require(results["rank_three_tie"]["ranks"][-1] == [4, 4, 4], "competition ranks")
    return dict(cases=len(records), rows=sum(len(x["input"]["bids"]) for x in records),
                sha256=sha256(raw).hexdigest(), stages=stage,
                flags={str(i): hits[i] for i in range(16)})


def lattice():
    """Cartesian product of three variable offers, structural and policy controls."""
    prices = [20, 45, 46, 50, 80, 90, 99, 100]
    stats, stages = Counter(), Counter()
    for abc in product(prices, repeat=3):
        for shape in ("different", "paired", "service"):
            offers = quotes(*abc, 100)
            offers[0].update(quality=35, sme=True)
            offers[1].update(quality=35, sme=True)
            if shape != "different":
                offers[1]["brand"] = 1
            for one, two in product(range(3), repeat=2):
                offers[0]["review"], offers[1]["review"] = one, two
                offers[2]["review"] = offers[3]["review"] = 1
                previous = {}
                for strict, distinct in product((False, True), repeat=2):
                    c = config(offers, goods=shape != "service", distinct=distinct,
                               meanPct=65 if strict else 50, secondPct=65 if strict else 50,
                               capPct=65 if strict else 45)
                    r = check(c)
                    s = check(dict(c, discount=20))
                    for out in (r, s):
                        stages[out["stage"]] += 1
                    for k in ("reference", "flags", "pending", "rejected", "valid"):
                        require(r[k] == s[k], f"discount affected {k}")
                    stats["discountPairs"] += 1
                    if r["selected"] != s["selected"] or r["ranks"] != s["ranks"]:
                        stats["discountSelectionOrRankChanged"] += 1
                    current = dict(r["flags"])
                    if distinct:
                        old = previous[strict, False]
                        require(all((current[i] ^ old[i]) in (0, 2) for i in old),
                                "second-price policy leaked")
                        # The fourth bid is 100. If there is just one distinct price, no
                        # supplier would trigger the multiset second test either.
                        require(all(old[i] | current[i] == current[i] for i in old),
                                "second trigger lost")
                        stats["secondDefinitionPairs"] += 1
                        stats["secondDefinitionChanged"] += int(old != current)
                    if strict:
                        old = previous[False, distinct]
                        require(all(old[i] | current[i] == current[i] for i in old), "threshold order")
                        stats["raisedThresholdPairs"] += 1
                        stats["raisedThresholdChanged"] += int(old != current)
                    previous[strict, distinct] = current
                    if r["rejected"] and r["stage"] in ("ranked", "brandPending"):
                        approved = [x for x in offers if x["id"] in r["valid"]]
                        again = int_flags(c, approved)
                        stats["counterfactualResamples"] += 1
                        stats["newReviewIfResampled"] += int(any(
                            not current[i] and again[i] for i in again))
    require(stats["discountPairs"] == 55296 and sum(stages.values()) == 110592, "grid size")
    return dict(stats, stages=stages)


def switch_grid():
    """Hold the original four offers fixed. Compare adjudications for the fifth."""
    stats = Counter()
    original = [offer(1, 100, 35), offer(2, 125, 44, 1), offer(3, 110), offer(4, 120)]
    for price, kind, expert in product(range(75, 116), ("outside", "sameY", "small"),
                                       (False, True)):
        for d in (range(10, 21) if kind == "small" else [10]):
            extra = offer(5, price, 0 if kind == "sameY" else 20, 3 if kind == "sameY" else 4,
                          sme=kind == "small", expert=expert)
            c = config(original+[extra], budget=200, discount=d)
            pending, passed, failed = (check(dict(c, bids=change(c["bids"], 5, review=v)))
                                       for v in range(3))
            stats["triples"] += 1
            require(pending["flags"] == passed["flags"] == failed["flags"], "sample changed")
            triggered = price < 90 or expert
            require(pending["flags"][-1][1] == 4*(price < 90)+8*expert, "review trigger")
            net = price*(100-d if kind == "small" else 100)
            require(passed["base"] == min(net, 10000), "adjusted minimum")
            if net == 9000:
                require(passed["stage"] == "brandPending", "brand boundary")
            else:
                require(passed["selected"][0] == (2 if net < 9000 else 1), "brand threshold")
            if not triggered:
                require(pending == passed == failed, "untriggered review must be inert")
                stats["untriggered"] += 1
                continue
            stats["triggered"] += 1
            require(pending["stage"] == "review" and failed["base"] == 10000 and
                    failed["selected"] == [1, 3, 4], "review branches")
            if net == 9000:
                stats["tiedWhenApproved"] += 1
            if net < 9000:
                stats["strictBrandSwitches"] += 1
                stats["nonleaderSwitches"] += int(5 not in passed["selected"])
                stats["expertOnlySwitches"] += int(price >= 90)
                stats["strictOriginalWinnerSwitches"] += int(
                    passed["ranks"][0][1:] == [1, 1] and not any(passed["ties"]))
    require(stats["triples"] == 1066, "switch grid size")
    return stats


def extra_controls():
    anchors = [
        (config(quotes(4455, 8910, 8910), budget=9901), [4, 0, 0]),
        (config(change(quotes(46, 90, 90), 1, sme=True), budget=120, limit=100), [0, 0, 0]),
        (config(quotes(10, 46, 100, 100)), [7, 0, 0, 0]),
    ]
    for c, wanted in anchors:
        require([m for _, m in check(c)["flags"]] == wanted, "external control")
    normal = quotes(50, 80, 100)
    invalid = [config(normal, **{k: v}) for k, v in (
        ("meanPct", 49), ("meanPct", 66), ("secondPct", 49), ("secondPct", 66),
        ("capPct", 44), ("capPct", 66), ("limit", 101), ("budget", 0), ("unit", 0),
        ("weight", 29), ("weight", 101), ("discount", 9), ("discount", 21))]
    invalid += [config(change(normal, 1, **{k: v})) for k, v in (
        ("review", 3), ("price", 0), ("brand", 0), ("quality", 51), ("id", 2), ("expert", 1))]
    for item in invalid:
        try:
            evaluate(item)
        except ValueError:
            continue
        raise AssertionError("malformed input accepted")
    return dict(anchors=len(anchors), validationFailuresCaught=len(invalid))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = dict(scenarios=fixtures(), controls=extra_controls(),
                  switches=switch_grid(), lattice=lattice())
    text = json.dumps(report, ensure_ascii=False, indent=2)+"\n"
    path = ROOT/"results.json"
    if args.write:
        path.write_text(text, encoding="utf-8")
    require(path.read_text(encoding="utf-8") == text, "results.json differs from rerun")
    print("PASS", report["scenarios"]["cases"], report["switches"], report["lattice"])


if __name__ == "__main__":
    main()
