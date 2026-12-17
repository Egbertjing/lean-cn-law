# RuleGauge contributors · MIT · see data/government_procurement/LICENSE
"""Generate deterministic, self-contained differential replay data."""

import json
from pathlib import Path
from oracle import evaluate, require


ROOT = Path(__file__).resolve().parents[3] / 'data/government_procurement/low_price_review'


def offer(i, p, q=20, brand=None, **changes):
    return dict(dict(id=i, brand=i if brand is None else brand, price=p, quality=q, sme=False,
                     qualified=True, conforming=True, expert=False, review=0), **changes)


def quotes(*values):
    return [offer(i, p) for i, p in enumerate(values, 1)]


def config(bids, **settings):
    return dict(dict(goods=True, weight=50, discount=10, unit=1, budget=100, limit=0,
                     meanPct=50, secondPct=50, capPct=45, distinct=False, decisions=[],
                     bids=bids), **settings)


def change(xs, i, **edits):
    return [dict(b, **edits) if b["id"] == i else b for b in xs]


def case(key, bids, **settings):
    c = config(bids, **settings)
    return dict(key=key, input=c, expected=evaluate(c))


def scenarios():
    normal = quotes(70, 80, 90, 100)
    # Submission, qualification, conformity, price ceiling, and brand counting.
    yield case("gate_empty", [])
    yield case("gate_two", normal[:2])
    yield case("gate_unqualified", change(normal[:3], 2, qualified=False))
    yield case("gate_unqualified_before_conformity",
               [offer(5, 40, qualified=False), offer(7, 102), offer(2, 45, conforming=False)])
    yield case("gate_nonconforming", change(normal[:3], 2, conforming=False))
    yield case("gate_over_budget", quotes(70, 80, 101))
    yield case("gate_over_limit", normal[:3], limit=89)
    repeated = [offer(i, 60+i, brand=1+i%2) for i in (5, 4, 1, 3)]
    yield case("gate_two_brands", repeated)
    yield case("gate_two_brands_services", repeated, goods=False, weight=10)
    yield case("gate_three_brands", repeated+[offer(10, 90, brand=3)])
    yield case("gate_at_limit", normal, budget=110, limit=90)
    yield case("gate_skip_multiple",
               [offer(8, 30, qualified=False, expert=True), offer(5, 70),
                offer(9, 40, conforming=False), offer(17, 100), offer(2, 101, sme=True),
                offer(3, 80)], budget=120, limit=100, discount=20)
    yield case("gate_original_above_limit_even_with_discount",
               change(quotes(95, 100, 110), 3, sme=True), budget=120, limit=100)

    # Equality is never a trigger. A single price step changes the intended bit only.
    for dx, tag in [(-1, "below"), (0, "equal"), (1, "above")]:
        yield case("mean_"+tag, quotes(48+dx, 72, 100, 100), meanPct=60)
        yield case("second_"+tag, quotes(48+dx, 96, 97))
        yield case("cap_"+tag, quotes(45+dx, 60, 80))
        yield case("all_three_"+tag, quotes(45+dx, 90, 99, 99, 99, 99, 99))
    yield case("cap_budget_default", quotes(50, 80, 90), budget=120)
    yield case("cap_limit_overrides_budget", quotes(50, 80, 90), budget=120, limit=100)
    yield case("cap_sme_raw_price", change(quotes(50, 80, 90), 1, sme=True), discount=20)
    yield case("cap_above_machine_precision", quotes(45*10**16-1, 60*10**16, 80*10**16),
               budget=100*10**16)
    # With raw prices 50,80,90,100 both mean and second price equal 80.
    for mask in range(16):
        bids = change(quotes(50, 80, 90, 100), 1, expert=bool(mask & 8), review=1)
        yield case(f"mask_{mask:02}", bids, meanPct=65 if mask & 1 else 50,
                   secondPct=65 if mask & 2 else 50, capPct=65 if mask & 4 else 45)

    for state in range(3):
        yield case(f"expert_{state}", change(normal, 3, expert=True, review=state))
        yield case(f"short_after_review_{state}", change(quotes(35, 80, 100), 1, review=state))
    yield case("inert_review_code", change(normal, 1, review=2))
    yield case("pending_before_short",
               [offer(8, 10, review=2), offer(2, 40), offer(1, 83), offer(9, 98)])
    yield case("pending_before_scoring", [offer(7, 10, review=2), offer(2, 40)] + normal[2:]
               + [offer(11, 85)])
    yield case("pending_two_together", quotes(10, 20, 90, 99))
    yield case("short_after_brand_removed",
               [offer(1, 30, review=2), offer(2, 80), offer(3, 90), offer(4, 93, brand=3)])

    for distinct, mode in [(False, "multiplicity"), (True, "distinct")]:
        tied = quotes(46, 46, 99, 100)
        yield case("second_tied_"+mode, tied, distinct=distinct)
        yield case("second_tied_rejected_"+mode,
                   change(change(tied, 1, review=2), 2, review=2), distinct=distinct)
        yield case("second_flat_"+mode, quotes(55, 55, 55), distinct=distinct)
    yield case("second_upper_tie", quotes(46, 98, 98))

    # Replacement-pool controls are NEW projects with the rejected bid absent at submission.
    for key, values, pct in [("second", [20, 46, 94, 99], 50),
                             ("mean", [20, 47, 72, 100, 100], 60)]:
        frozen = change(change(quotes(*values), 1, review=2), 2, review=2)
        yield case(f"frozen_{key}", frozen, meanPct=pct)
        yield case(f"resampled_{key}", frozen[1:], meanPct=pct)

    original = [offer(1, 100, 35), offer(2, 125, 44, 1), offer(3, 110), offer(4, 120)]
    yield case("flip_original", original, budget=200)
    for state in range(3):
        yield case(f"flip_external_{state}", original+[offer(5, 88, review=state)], budget=200)
        yield case(f"flip_same_y_{state}", original+[offer(5, 88, 0, 3, review=state)], budget=200)
        yield case(f"flip_sme_expert_{state}",
                   original+[offer(5, 110, sme=True, expert=True, review=state)],
                   budget=200, discount=20)
    yield case("flip_sme_unflagged", original+[offer(5, 110, sme=True)], budget=200, discount=20)
    yield case("flip_permuted", [offer(5, 88, review=1)] + original[::-1], budget=200)

    tied = change(original, 2, quality=45)
    for key, choices in [("pending", []), ("choose_first", [1]), ("choose_second", [2]),
                         ("extraneous", [3]), ("unknown", [90]), ("duplicate", [1, 1]),
                         ("choose_both", [1, 2])]:
        yield case("decision_"+key, tied, budget=200, decisions=choices)
    yield case("decision_unnecessary", original, budget=200, decisions=[1])
    yield case("decision_nonleader", tied+[offer(5, 140, 0, 1)], budget=200, decisions=[5])
    both = tied+[offer(6, 110, 20, 3)]
    for tag, choices in [("sparse", [2]), ("exact", [6, 2]), ("repeat", [1, 1])]:
        yield case("decision_two_"+tag, both, budget=200, decisions=choices)
    yield case("decision_after_rejection", tied+[offer(5, 88, 0, 3, review=2)], budget=200)
    yield case("decision_lower_than_global", tied+[offer(5, 100, 49)], budget=200)

    for tag, a, b, d in [("adjusted_only", (90, 35), (100, 35), 10),
                         ("original_only", (100, 45), (100, 40), 10),
                         ("reverse", (100, 45), (110, 39), 20)]:
        yield case("rank_"+tag, [offer(9, *a), offer(2, *b, sme=True), offer(7, 120, 5)],
                   budget=130, discount=d)
    yield case("rank_three_tie", quotes(70, 70, 70, 90))
    yield case("rank_fractional_unit", [offer(9, 80, 61), offer(1, 91, 71), offer(6, 99, 89)], unit=2)
    yield case("rank_services", [offer(4, 75, 74, 0), offer(2, 78, 74, 0), offer(7, 99, 80, 0)],
               goods=False, weight=10)


def render():
    cases = list(scenarios())
    require(60 <= len(cases) <= 100 and len(cases) == len({x["key"] for x in cases}), "case keys")
    return "[\n"+",\n".join(json.dumps(x, separators=(",", ":")) for x in cases)+"\n]\n"


if __name__ == "__main__":
    data = render()
    (ROOT/"scenarios.json").write_text(data, encoding="utf-8")
    print("wrote", len(json.loads(data)), "cases")
