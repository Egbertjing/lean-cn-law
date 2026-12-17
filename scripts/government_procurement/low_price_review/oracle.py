# RuleGauge contributors · MIT · see data/government_procurement/LICENSE
"""Independent finite model of the specified low-price review stages.

Python 3.10+, standard library only. The API is evaluate(data).
"""

from collections import defaultdict
from fractions import Fraction


def require(ok, message):
    if not ok:
        raise ValueError(message)


def validate(c):
    def number(v, lo, hi=None):
        return type(v) is int and lo <= v and (hi is None or v <= hi)

    require(type(c["goods"]) is bool and type(c["distinct"]) is bool, "model switches")
    require(number(c["weight"], 30 if c["goods"] else 10, 100), "weight")
    require(number(c["discount"], 10, 20), "discount")
    require(number(c["unit"], 1), "score unit")
    require(number(c["budget"], 1) and number(c["limit"], 0, c["budget"]), "limit/budget")
    for key, floor in [("meanPct", 50), ("secondPct", 50), ("capPct", 45)]:
        require(number(c[key], floor, 65), key)
    require(isinstance(c["decisions"], list) and
            all(number(i, 0) for i in c["decisions"]), "decision format")
    require(isinstance(c["bids"], list), "bid list")
    seen = set()
    for b in c["bids"]:
        require(number(b["id"], 1) and b["id"] not in seen, "bidder id")
        seen.add(b["id"])
        require(number(b["brand"], int(c["goods"])), "brand")
        require(number(b["price"], 1), "price")
        require(number(b["quality"], 0, (100-c["weight"])*c["unit"]), "quality")
        require(number(b["review"], 0, 2), "review")
        for key in ("sme", "qualified", "conforming", "expert"):
            require(type(b[key]) is bool, key)


def reference(c):
    ceiling = c["limit"] or c["budget"]
    return [b for b in c["bids"] if b["qualified"] and b["conforming"] and b["price"] <= ceiling]


def flags(c, sample):
    """Compute thresholds once from the original, pre-deduction quotations."""
    prices = [b["price"] for b in sample]
    ordered = sorted(set(prices) if c["distinct"] else prices)
    mean = Fraction(sum(prices)*c["meanPct"], len(prices)*100)
    second = Fraction(ordered[1]*c["secondPct"], 100) if len(ordered) > 1 else 0
    cap = Fraction((c["limit"] or c["budget"])*c["capPct"], 100)
    return [[b["id"], (b["price"] < mean) + 2*(b["price"] < second)
             + 4*(b["price"] < cap) + 8*b["expert"]] for b in sample]


def group_key(b, goods):
    return b["brand"] if goods else b["id"]


def adjusted(c, b):
    return b["price"]*(100-c["discount"] if b["sme"] else 100)


def evaluate(c):
    validate(c)
    result = dict(stage="", reference=[], flags=[], pending=[], rejected=[], valid=[],
                  base=0, selected=[], ranks=[], ties=[False, False])

    def finish(stage):
        result["stage"] = stage
        return result

    def enough(pool):
        return len({group_key(b, c["goods"]) for b in pool}) >= 3

    if len(c["bids"]) < 3:
        return finish("noOpen")
    if sum(b["qualified"] for b in c["bids"]) < 3:
        return finish("noEvaluate")
    sample = reference(c)
    if not enough(sample):
        return finish("shortPool")
    result["reference"] = [b["id"] for b in sample]
    result["flags"] = flags(c, sample)
    valid = []
    for b, (i, why) in zip(sample, result["flags"]):
        if why and b["review"] == 0:
            result["pending"].append(i)
        elif why and b["review"] == 2:
            result["rejected"].append(i)
        else:
            valid.append(b)
            result["valid"].append(i)
    if result["pending"]:
        return finish("review")
    if not enough(valid):
        return finish("shortValid")

    base = min(adjusted(c, b) for b in valid)
    result["base"] = base
    groups = defaultdict(list)
    scores = {}
    for b in valid:
        i = b["id"]
        groups[group_key(b, c["goods"])].append(i)
        scores[i] = Fraction(b["quality"], c["unit"]) + Fraction(c["weight"]*base, adjusted(c, b))

    unique, tied = set(), []
    for ids in groups.values():
        top = max(scores[i] for i in ids)
        leaders = {i for i in ids if scores[i] == top}
        if len(leaders) == 1:
            unique.update(leaders)
        else:
            tied.append(leaders)
    decisions = c["decisions"]
    if tied and not decisions:
        return finish("brandPending")
    chosen = set(decisions)
    if len(decisions) != len(tied) or any(len(leaders & chosen) != 1 for leaders in tied):
        return finish("invalidDecision")
    selected = [b for b in valid if b["id"] in unique | chosen]
    result["selected"] = [b["id"] for b in selected]

    def ranks(price):
        keys = [(-scores[b["id"]], price(b)) for b in selected]
        order = sorted(keys)
        return [1+order.index(k) for k in keys]

    raw = ranks(lambda b: b["price"])
    net = ranks(lambda b: adjusted(c, b))
    result["ranks"] = [list(r) for r in zip(result["selected"], raw, net)]
    result["ties"] = [raw.count(1) > 1, net.count(1) > 1]
    return finish("ranked")
