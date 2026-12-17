#!/usr/bin/env python3
"""Evaluate Norm predictions against independent annotations offline.

用法  python3 scripts/norm_gold_eval.py --gold gold.jsonl --predictions predictions.jsonl

两份 UTF-8 JSONL 均沿用 norm_batch.py 的 cnlaw.norm.v1（每行一条规则）。
参考侧沿用 scripts/tests/fixtures/norm_candidates.jsonl 的标注约定，
model 填 hand-labelled-<标注批次>，prompt 填标注规范版本。来源标记不能
证明标注独立性，须另行复核。不要将模型试点当作参考标注。

请先截取同一评测范围，并提供该范围的穷尽标注。计入两份输入的全部
非空行，预测独有的位置也算多报。两侧均核验语料版本、位置、逐字引文、
引用及效力。无效输入或重复参考项仅报错，不给部分分数。

同一 as_of、corpus、sha256、article、suffix（默认 0）和完整 path 下，
kind、who、what、quote、when、amt、scope、cond、exc、external_facts、
refs 逐字段精确相等才命中。字符串保留空白，列表保留顺序与重复项，
可选字符串或列表缺省等于空值。model 和 prompt 不参与匹配。
每条参考最多命中一次，重复预测仅首行可命中。差异提示只比较同位置
尚未命中的不同规则，优先列出差异字段最少的例子，同分按字段值排序。

输出 JSON 到标准输出。行号从 1 起，含空行。precision = TP / 预测条数，
recall = TP / 参考条数，value 为精确分数或整数的字符串，零分母为 null。
退出码 0 表示评测完成（含多报或漏报），1 表示输入无效。结果只反映
给定样本上的字段一致性，不能证明法律解释正确或代表全库精度。

可选 --by-kind 输出按规范类型分组的摘要，替代默认逐行报告。匹配仍要求
同位置整条规则完全相等，不是只比类型；类型错报分别计入预测类型的 FP、
参考类型的 FN。micro 先汇总再计分，macro_f1 对任一侧出现过的类型等权
平均；只出现在一侧的类型 F1 为 0，两侧皆空时 macro_f1 为 null。
"""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path

from norm_batch import LIST_FIELDS, QUALIFIERS, TEXT_FIELDS, compile_lines
from norm_sources import CorpusIndex

RULE_FIELDS = ("kind", *TEXT_FIELDS, *QUALIFIERS, *LIST_FIELDS, "refs")
GOLD_PREFIX = "hand-labelled-"


def position_key(p):
    """The compiler has checked each component, including the complete path."""
    return p["corpus"], p["sha256"], p["article"], p.get("suffix", 0), tuple(p["path"])


def rule_key(row):
    return (row["kind"], *(row[k] for k in TEXT_FIELDS),
            *(row.get(k, "") for k in QUALIFIERS),
            *(tuple(row.get(k, [])) for k in LIST_FIELDS),
            tuple(position_key(p) for p in row["refs"]))


def group(lines, index, side):
    errors = []

    def utf8_lines():
        # json.loads(bytes) would also accept UTF-16/32. Keep physical line numbers.
        for number, line in enumerate(lines, 1):
            try:
                yield line.decode("utf-8") if isinstance(line, bytes) else line
            except UnicodeDecodeError:
                errors.append(dict(side=side, line=number, field="record", code="invalid_utf8"))
                yield ""

    batch = compile_lines(utf8_lines(), index)
    errors.extend(dict(side=side, **error) for error in batch["rejected"])
    groups = defaultdict(dict)
    for entry in batch["accepted"]:
        row, line = entry["rule"], entry["line"]
        if side == "gold" and (not row["model"].startswith(GOLD_PREFIX)
                               or not row["model"][len(GOLD_PREFIX):].strip()):
            errors.append(dict(side=side, line=line, field="model", code="expected_hand_label"))
            continue
        location = row["as_of"], position_key(row["source"])
        occurrences = groups[location].setdefault(rule_key(row), [])
        if side == "gold" and occurrences:
            errors.append(dict(side=side, line=line, field="rule", code="duplicate_gold",
                               first_line=occurrences[0]))
        occurrences.append(line)
    return groups, sorted(errors, key=lambda e: e["line"])


def explain(key, remaining, opposite, other_side):
    """An example of a discrepancy, never a partial match or a second hit."""
    if not opposite:
        return {"reason": f"no_{other_side}_at_position"}
    if not remaining:
        return {"reason": f"no_remaining_{other_side}"}

    def distance(other):
        return sum(a != b for a, b in zip(key, other)), other

    example = min(remaining, key=distance)
    return {"reason": "field_mismatch", f"compare_{other_side}_line": opposite[example][0],
            "fields": [k for k, a, b in zip(RULE_FIELDS, key, example) if a != b]}


def score_position(location, gold, predictions):
    date, (corpus, sha256, article, suffix, path) = location
    source = dict(corpus=corpus, sha256=sha256, article=article, suffix=suffix, path=list(path))
    hits = gold.keys() & predictions.keys()
    missed = gold.keys() - hits
    extra = predictions.keys() - hits

    matches = [dict(gold_line=gold[k][0], prediction_line=predictions[k][0]) for k in sorted(hits)]
    fn = [dict(gold_line=gold[k][0], **explain(k, extra, predictions, "prediction"))
          for k in sorted(missed)]
    fp = []
    for key, lines in sorted(predictions.items()):
        if key in extra:
            fp.append(dict(prediction_line=lines[0], **explain(key, missed, gold, "gold")))
        fp.extend(dict(prediction_line=line, reason="duplicate_prediction", first_line=lines[0])
                  for line in lines[1:])
    return dict(as_of=date, source=source, matches=matches, false_positives=fp, false_negatives=fn)


def ratio(hits, total):
    return dict(numerator=hits, denominator=total, value=str(Fraction(hits, total)) if total else None)


def kind_summary(gold, predictions):
    # Per kind: exact hits, annotated rows, predicted rows (including duplicates).
    counts = defaultdict(lambda: [0, 0, 0])
    for pos, rules in gold.items():
        predicted = predictions.get(pos, {})
        for key in rules:
            counts[key[0]][0] += key in predicted
            counts[key[0]][1] += 1
    for rules in predictions.values():
        for key, lines in rules.items():
            counts[key[0]][2] += len(lines)

    def metrics(hits, annotated, proposed):
        return dict(tp=hits, fp=proposed - hits, fn=annotated - hits,
                    precision=ratio(hits, proposed), recall=ratio(hits, annotated),
                    f1=ratio(2 * hits, annotated + proposed))

    by_kind = {k: metrics(*counts[k]) for k in sorted(counts)}
    totals = [sum(row[i] for row in counts.values()) for i in range(3)]
    # Every observed kind has a nonzero annotated + proposed denominator.
    f1s = [Fraction(2 * hits, annotated + proposed) for hits, annotated, proposed in counts.values()]
    macro = sum(f1s) / len(f1s) if f1s else None
    return dict(scope="all_input_rows_by_kind", by_kind=by_kind, micro=metrics(*totals),
                macro_f1=str(macro) if macro is not None else None)


def evaluate(gold_lines, prediction_lines, index, *, by_kind=False):
    gold, gold_errors = group(gold_lines, index, "gold")
    predictions, prediction_errors = group(prediction_lines, index, "prediction")
    if gold_errors or prediction_errors:
        return {"errors": gold_errors + prediction_errors}
    if by_kind:
        return kind_summary(gold, predictions)

    positions = [score_position(p, gold.get(p, {}), predictions.get(p, {}))
                 for p in sorted(gold.keys() | predictions.keys())]
    tp = sum(len(p["matches"]) for p in positions)
    fp = sum(len(p["false_positives"]) for p in positions)
    fn = sum(len(p["false_negatives"]) for p in positions)
    return dict(scope="all_input_rows", rule_fields=list(RULE_FIELDS), positions=positions,
                tp=tp, fp=fp, fn=fn, precision=ratio(tp, tp + fp), recall=ratio(tp, tp + fn))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--gold", type=Path, required=True, help="independently hand-labelled Norm JSONL")
    parser.add_argument("--predictions", type=Path, required=True, help="predicted Norm JSONL")
    parser.add_argument("--by-kind", action="store_true",
                        help="summarize exact rule matches by Norm kind instead of listing rows")
    args = parser.parse_args()
    try:
        with args.gold.open("rb") as gold, args.predictions.open("rb") as predictions:
            report = evaluate(gold, predictions, CorpusIndex(), by_kind=args.by_kind)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{parser.prog}: {exc}\n")
    # Error fields can contain arbitrary input keys, even on a legacy Windows pipe.
    print(json.dumps(report, indent=2))
    return int("errors" in report)


if __name__ == "__main__":
    raise SystemExit(main())
