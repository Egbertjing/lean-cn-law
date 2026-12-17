# RuleGauge contributors · MIT · see data/government_procurement/LICENSE
"""Exact benchmark for the supplied scoring model. Python 3.10+, no dependencies."""

from fractions import Fraction as F
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / 'data/government_procurement'


def require(ok, label):
    if not ok:
        raise ValueError(label)


def bid(i, brand, price, quality, sme=False):
    return dict(id=i, brand=brand, price=price, quality=quality, sme=sme)


def evaluate(weight, discount, bids):
    require(type(weight) is int and 30 <= weight <= 100, "weight")
    require(type(discount) is int and 10 <= discount <= 20, "discount")
    require(bool(bids), "empty input")
    prices = {}
    for b in bids:
        for field in ("id", "brand", "price"):
            require(type(b[field]) is int and b[field] > 0, field)
        require(b["id"] not in prices, "duplicate id")
        require(type(b["quality"]) is int and 0 <= b["quality"] <= 100-weight, "quality")
        require(type(b["sme"]) is bool, "sme")
        prices[b["id"]] = b["price"] * (100-discount if b["sme"] else 100)
    require(len({b["brand"] for b in bids}) >= 3, "fewer than three brands")
    base = min(prices.values())
    scores = {b["id"]: b["quality"] + F(weight*base, prices[b["id"]]) for b in bids}
    highest = max(scores.values())
    tops = {}
    for b in bids:
        tops[b["brand"]] = max(tops.get(b["brand"], 0), scores[b["id"]])
    results = []
    for b in bids:
        i = b["id"]
        score = scores[i]
        results.append(dict(id=i, adjusted=prices[i], num=score.numerator, den=score.denominator,
                            brandTop=score == tops[b["brand"]], globalTop=score == highest))
    return base, results


def example(key, weight, discount, bids):
    base, expected = evaluate(weight, discount, bids)
    return dict(key=key, weight=weight, discount=discount, bids=bids,
                base=base, expected=expected)


def near_threshold(w):
    # Creates a strict reversal, with the entrant below both incumbents.
    p = 2*w*w
    ordinary = [bid(1, 1, p-2*w-2, 1), bid(2, 1, p, 2),
                bid(3, 2, p, 0), bid(4, 3, p, 0)]
    return ordinary, ordinary + [bid(5, 4, p-4*w+1, 0)]


def fixtures():
    policy = [bid(1, 1, 100, 35), bid(2, 2, 125, 44), bid(3, 3, 110, 22, True)]
    for d in range(10, 21):
        yield example(f"policy_d{d}", 50, d, policy)

    group = [bid(1, 1, 100, 35), bid(2, 1, 125, 44),
             bid(3, 2, 110, 20), bid(4, 3, 120, 20)]
    yield example("brand_before", 50, 10, group)
    for p in (88, 90, 100):
        yield example(f"brand_entry_p{p}", 50, 10, group + [bid(5, 4, p, 20)])
    yield example("brand_entry_loses_own_group", 50, 10, group + [bid(5, 2, 88, 0)])

    # A raw third price of 9000 gives the exact score intersection at this scale.
    for d in (10, 15, 20):
        r = 100-d
        for change, label in [(-1, "low"), (0, "tie"), (1, "high")]:
            yield example(f"cross_d{d}_{label}", 50, d,
                          [bid(1, 1, 100*r, 35), bid(2, 2, 125*r, 44),
                           bid(3, 3, 9000+change, 22, True)])

    for d in range(10, 21):
        yield example(f"sme_pair_d{d}", 50, d,
                      [bid(1, 1, 100, 35, True), bid(2, 2, 125, 44, True),
                       bid(3, 3, 75, 0)])

    for w in (30, 31, 40, 50, 60, 70, 80, 90, 97, 98):
        before, after = near_threshold(w)
        yield example(f"weight_{w}_before", w, 10, before)
        yield example(f"weight_{w}_after", w, 10, after)

    for w in (99, 100):
        ordinary = [bid(1, 1, 100, 0), bid(2, 1, 102, 100-w),
                    bid(3, 2, 110, 0), bid(4, 3, 120, 0)]
        yield example(f"weight_{w}_before", w, 20, ordinary)
        yield example(f"weight_{w}_after", w, 20, ordinary + [bid(5, 4, 50, 0)])

    yield example("adjusted_tie", 50, 10,
                  [bid(31, 7, 90, 35), bid(3, 19, 100, 35, True), bid(19, 3, 130, 6)])
    yield example("all_tie", 30, 20, [bid(i, i if i < 4 else 1, 1, 70) for i in (4, 3, 1, 2)])
    yield example("three_way_brand_tie", 50, 15,
                  [bid(1, 1, 100, 35), bid(2, 1, 125, 44), bid(3, 1, 150, 50),
                   bid(4, 2, 90, 20), bid(5, 3, 120, 20)])
    yield example("tied_below_global", 50, 10, group + [bid(5, 4, 90, 35)])
    for d in (10, 20):
        yield example(f"all_sme_d{d}", 50, d, [dict(b, sme=True) for b in policy])
    yield example("policy_permuted", 50, 19, policy[::-1])
    yield example("policy_scaled", 50, 19, [dict(b, price=b["price"]*100003) for b in policy])
    yield example("own_price_before", 50, 15, group)
    yield example("own_price_after", 50, 15, [dict(group[0], price=80)] + group[1:])
    yield example("tie_break_by_entry", 50, 10,
                  [bid(1, 1, 100, 34), bid(2, 1, 125, 44),
                   bid(3, 2, 110, 20), bid(4, 3, 120, 20)])
    yield example("tie_break_after_entry", 50, 10,
                  [bid(1, 1, 100, 34), bid(2, 1, 125, 44),
                   bid(3, 2, 110, 20), bid(4, 3, 120, 20), bid(5, 4, 99, 20)])


def encoded():
    cases = list(fixtures())
    require(len(cases) == len({c["key"] for c in cases}) == 72, "fixture manifest")
    return "[\n" + ",\n".join(json.dumps(c, separators=(",", ":")) for c in cases) + "\n]\n"


if __name__ == "__main__":
    result = encoded()
    (ROOT / "replay.json").write_text(result, encoding="utf-8")
    print("Generated", len(json.loads(result)), "fixtures in replay.json")
