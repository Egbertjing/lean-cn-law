# RuleGauge contributors · MIT · see data/government_procurement/LICENSE
"""Differential checks and exhaustive tests on a disclosed finite grid."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json

from replay import ROOT, bid, encoded, evaluate, near_threshold, require


def check_market(w, d, xs, counters):
    """Compare rationals with integer cross products using independently built costs."""
    base, rows = evaluate(w, d, xs)
    require(len(rows) == len(xs), "row count")
    p = [100*x["price"]-d*x["price"]*int(x["sme"]) for x in xs]
    m = min(p)
    require(m == base, "benchmark")
    numerators = [x["quality"]*t+w*m for x, t in zip(xs, p)]
    scores = []
    for i, row in enumerate(rows):
        require(row["id"] == xs[i]["id"] and row["adjusted"] == p[i], "input order")
        require(row["den"] > 0 and row["num"]*p[i] == numerators[i]*row["den"], "score")
        require(0 < numerators[i] <= 100*p[i], "score cap")
        require((numerators[i] == (xs[i]["quality"]+w)*p[i]) == (p[i] == m), "full points")
        above = [j for j in range(len(xs)) if numerators[j]*p[i] > numerators[i]*p[j]]
        require(row["globalTop"] == (not above), "global max")
        require(row["brandTop"] == all(xs[i]["brand"] != xs[j]["brand"] for j in above),
                "brand max")
        scores.append(F(row["num"], row["den"]))
    counters["markets"] += 1
    counters["rows"] += len(rows)
    return p, scores


def tops(scores):
    best = max(scores)
    return {i for i, s in enumerate(scores) if s == best}


def audit_fixtures():
    raw = (ROOT / "replay.json").read_bytes()
    require(raw == encoded().encode("utf-8"), "out-of-date replay.json")
    cases = json.loads(raw)
    counters = Counter()
    pending, global_ties, digest = [], [], sha256(raw).hexdigest()
    key_scores = {}
    for case in cases:
        w, d, xs, key = (case[k] for k in ("weight", "discount", "bids", "key"))
        statuses = defaultdict(set)
        for x in xs:
            statuses[x["brand"]].add(x["sme"])
        require(len(statuses) >= 3 and all(len(s) == 1 for s in statuses.values()),
                "fixture brand assumptions")
        p, scores = check_market(w, d, xs, counters)
        require(case["base"] == min(p), key)
        require(sum(x["brandTop"] for x in case["expected"]) >= len(statuses), "brand coverage")
        if sum(x["brandTop"] for x in case["expected"]) > len(statuses):
            pending.append(key)
        if len(tops(scores)) > 1:
            global_ties.append(key)
        key_scores[key] = {x["id"]: s for x, s in zip(xs, scores)}
    for name in ("policy_permuted", "policy_scaled"):
        require(key_scores[name] == key_scores["policy_d19"], name)
    require(key_scores["all_sme_d10"] == key_scores["all_sme_d20"], "common multiplier")
    require(key_scores["brand_before"] == {1: F(85), 2: F(84), 3: F(720, 11), 4: F(185, 3)},
            "reference anchor")
    require(key_scores["brand_entry_p88"] ==
            {1: F(79), 2: F(396, 5), 3: F(60), 4: F(170, 3), 5: F(70)}, "entrant anchor")
    require(key_scores["brand_entry_loses_own_group"][5] == 50, "nonleader anchor")
    for key in ["brand_entry_p90", "all_tie", "three_way_brand_tie",
                "tied_below_global", "tie_break_by_entry"]:
        require(key in pending, f"missing brand tie: {key}")
    for d in (10, 15, 20):
        for suffix, sign in [("low", -1), ("tie", 0), ("high", 1)]:
            s = key_scores[f"cross_d{d}_{suffix}"]
            require((s[1] > s[2])-(s[1] < s[2]) == sign, "threshold")
    for d in range(10, 21):
        s = key_scores[f"policy_d{d}"]
        require(s[1]-s[2] == F(200-11*d, 100), "policy margin")
        require(s[3] == 72 and s[3] < min(s[1], s[2]), "policy third")
        s = key_scores[f"sme_pair_d{d}"]
        require((s[1] > s[2]) == (d >= 17), "favored pair reversal")
    return dict(counters, sha256=digest, brandTies=pending, globalTies=global_ties)


def check_discount(xs, previous, current, stats):
    for x, a, b in zip(xs, previous, current):
        require((a <= b) if x["sme"] else (a >= b), "individual discount monotonicity")
        stats["individuals"] += 1
    for i, j in combinations(range(len(xs)), 2):
        x, y = xs[i], xs[j]
        delta = (current[i]-current[j]) - (previous[i]-previous[j])
        if x["sme"] != y["sme"]:
            require(delta > 0 if x["sme"] else delta < 0, "strict cross-status advantage")
            stats["crossStatus"] += 1
        else:
            change = delta*(y["price"]-x["price"])
            require(change >= 0 if x["sme"] else change <= 0, "within-status direction")
            stats["sameStatus"] += 1
    stats["steps"] += 1


def check_entry(w, d, xs, p, initial, extra, totals, counters):
    new_prices, new = check_market(w, d, xs+[extra], totals)
    m, r = min(p), min(new_prices)
    require(all(a >= b for a, b in zip(initial, new)), "entry raised old score")
    counters["entries"] += 1
    if r == m:
        require(new[:-1] == initial, "unchanged benchmark")
        counters["sameBase"] += 1
    else:
        require(new[-1] == w+extra["quality"], "new minimum")
        counters["lowerBase"] += 1
    # Price-only threshold for the same-brand pair. It is applied to adjusted prices.
    gap = xs[1]["quality"]-xs[0]["quality"]
    for base, scores in ((m, initial), (r, new)):
        left = w*base*(p[1]-p[0])
        right = gap*p[0]*p[1]
        require((left >= right) == (scores[0] >= scores[1]), "linear threshold")
    if (initial[0]-initial[1])*(new[0]-new[1]) < 0:
        require(r < m and initial[0] > initial[1] and gap > 0, "wrong-way reversal")
        counters["strictBrandReversals"] += 1
    if initial[0] != initial[1] and new[0] == new[1]:
        counters["strictToTie"] += 1
    if initial[0] == initial[1] and new[0] != new[1]:
        counters["tieToStrict"] += 1
    old, now = tops(initial), tops(new)
    if len(old) == len(now) == 1 and old != now and len(xs) not in now:
        i, j = next(iter(old)), next(iter(now))
        require(r < m and p[i] < p[j] and xs[i]["quality"] < xs[j]["quality"],
                "wrong global direction")
        require(w <= 98, "unit-score bound")
        counters["strictGlobalReversalsToIncumbent"] += 1


def lattice():
    totals, steps, own, entry = (Counter() for _ in range(4))
    entry["tieToStrict"] = 0
    weights = [30, 50, 98, 99, 100]
    for w in weights:
        cap = 100-w
        qualities = sorted(q for q in {0, 1, 35, 44, cap} if q <= cap)
        for a, b in product(qualities, repeat=2):
            for sx, sy, sz in product([False, True], repeat=3):
                xs = [bid(1, 1, 100, a, sx), bid(2, 1, 125, b, sx),
                      bid(3, 2, 110, min(20, cap), sy), bid(4, 3, 120, min(20, cap), sz)]
                previous = None
                for d in range(10, 21):
                    p, initial = check_market(w, d, xs, totals)
                    if previous is not None:
                        check_discount(xs, previous, initial, steps)
                    previous = initial
                    _, lower = check_market(w, d, [dict(xs[0], price=99)]+xs[1:], totals)
                    require(lower[0] >= initial[0] and all(lower[j] <= initial[j]
                            for j in range(1, len(xs))), "own-price monotonicity")
                    own["steps"] += 1
                    own["ownUnchanged"] += int(lower[0] == initial[0])
                    for price, sme in product((88, 90, 100), (False, True)):
                        extra = bid(5, 4, price, min(20, cap), sme)
                        check_entry(w, d, xs, p, initial, extra, totals, entry)
    require(totals["markets"] == 45056 and entry["entries"] == 33792
            and steps["steps"] == 5120 and own["steps"] == 5632, "grid size")
    require(entry["strictBrandReversals"] and entry["strictGlobalReversalsToIncumbent"],
            "grid failed to exercise reversals")
    return dict(checked=totals, entries=entry, discount=steps, unilateral=own)


def threshold_family():
    counters = Counter()
    for w in range(30, 99):
        first, second = near_threshold(w)
        _, s = check_market(w, 10, first, counters)
        _, t = check_market(w, 10, second, counters)
        require(tops(s) == {0} and tops(t) == {1}, "global threshold")
        require(s[0]-s[1] == F(1, w) and t[1]-t[0] == F(w-1, 2*w*(w*w-w-1)),
                "threshold margin")
        require(t[1] == w+F(1, 2*w) and t[0] > t[-1], "entrant below both")
    return dict(counters, weights=69)


def negative_controls():
    xs = [bid(1, 1, 100, 30), bid(2, 2, 120, 45), bid(3, 3, 110, 20)]
    cases = [(29, 10, xs), (101, 10, xs), (50, 9, xs), (50, 21, xs), (50, 10, []),
             (50, 10, xs[:2]), (50, 10, [dict(xs[0], brand=2)]+xs[1:])]
    for field, value in [("id", 0), ("id", 2), ("brand", 0), ("price", 0), ("price", True),
                         ("quality", -1), ("quality", 51), ("sme", 1)]:
        cases.append((50, 10, [dict(xs[0], **{field: value})]+xs[1:]))
    for c in cases:
        try:
            evaluate(*c)
        except ValueError:
            continue
        raise AssertionError(c)
    return len(cases)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="replace this experiment's results.json")
    args = parser.parse_args()
    report = dict(fixtures=audit_fixtures(), lattice=lattice(),
                  sharpBoundary=threshold_family(), rejectedControls=negative_controls())
    path = ROOT / "results.json"
    payload = json.dumps(report, indent=2)+"\n"
    if args.write:
        path.write_text(payload, encoding="utf-8")
    require(path.read_text(encoding="utf-8") == payload, "stale results.json")
    print("PASS", report["lattice"], report["sharpBoundary"])


if __name__ == "__main__":
    main()
