# Six-Field Norm Evaluation from Compiled Lean Values

[Evaluation report](../../reports/element_evaluation.md) · [Sampling & field definitions](element-reference.md) · [Field-level differences](../../results/element_evaluation/differences.jsonl) · [中文](../element-evaluation.md)

This benchmark reads compiled `Norm` IR values directly back out of Lean 4 across all 300 national statutes (rather than re-parsing intermediate scripts) and scores six extracted fields—modality, actor, conditions, exceptions, time limits, and amounts/ratios—over 1,800 core paragraphs and 130 cross-departmental paragraphs. The same pipeline also provides a plug-and-play blind-review interface for human legal-expert adjudication.

## How to read the metrics

Before exporting a blind sheet or scoring, the evaluator checks each statute's title, effective date, article, paragraph and source file against the national index and skeleton. For all 1,800 core paragraphs it also verifies local corpus file digests and compares the full text, corpus ID, path and line number. Even one extra character in the last paragraph stops the export before the first row is written. LeanLawBench uses the same check for paragraph tasks.

For scoring, Lean exports the compiled `items` of all 300 statutes. The evaluator reconciles the statute inventory, paragraph count, rule count and modality breakdown against the coverage report. With `--mirror`, it also checks the full text, file and line number of each scored paragraph against the pinned mirror, including the 130 supplemental paragraphs when reproducing the baseline. It separately checks that each of the **48,546 quotations** occurs in its source paragraph, ignoring whitespace and retaining list items.

Next, the [independent reference set](element-reference.md) is scored separately on its 1,800-article core split and 130-paragraph nine-department supplement. Within each paragraph and field, predicted values across all compiled norms are stripped of whitespace and deduplicated into a set, and matches, extra items, and missing items are pooled across paragraphs:

- **Exact precision / recall / F1**: Values are matched within each paragraph and field after normalization. True positives, false positives and false negatives are pooled across paragraphs for each field. Omitted reference fields abstain. Missing predictions for labeled fields count as empty sets. Exact set equality is tracked separately.
- **Fragment recall**: Credits a reference span that appears verbatim inside a longer predicted span for the same field, while blocking false partial matches inside contiguous numbers (e.g., `5万元` does not match `15万元`). This measures text containment. Reviewers still need the source to assess meaning or omissions.
- **Presence precision / recall**: Checks only whether a field is non-empty in a paragraph, regardless of exact wording boundaries.

Per-department breakdowns and SHA-256 digests of both inputs are saved in [summary.json](../../results/element_evaluation/summary.json).

### Why presence scores can be high while exact-match scores look low

In the core split, 840 of the 854 paragraphs with a reference condition also have a predicted condition (high presence recall), yet only 116 of the 1,102 reference conditions match verbatim. Always inspect the statute text before interpreting a gap: for [Civil Code Article 1083](https://www.dg.gov.cn/zmt/zwgk/zdly/mzxx/content/post_4073040.html), the automated reference captures only “离婚后” (*after divorce*) and omits the substantive premise that both parties voluntarily resume their marriage. Entries marked `extra` or `missing` in `differences.jsonl` are measured strictly relative to the automated baseline and can reflect reference omissions, prediction errors, or granularity splits. In addition, `who` currently contains only positive labels, and these six fields exclude `what`, `scope`, `refs`, and intra-rule element pairing—so they cannot be read as an overall nationwide semantic accuracy score.

## Reproduction and plugging in human blind review

Using the pinned Lean 4 toolchain, run these commands from the repository root (substituting the local path to the pinned [mirror revision](element-reference.md)):

```sh
lake build CnLawNational
python scripts/element_reference.py --mirror /path/to/china-law --check
python scripts/evaluate_elements.py --mirror /path/to/china-law --check
```

`verify_national.py` automatically runs the offline `--check` right after the Lean axiom audit. Pass `--write` instead of `--check` to regenerate committed outputs, and always freeze any updated reference before examining predictions.

### Scoring independently annotated and adjudicated legal references

Two dedicated commands support external human adjudication without touching repository baselines:

```sh
python scripts/evaluate_elements.py --blind > blank.jsonl
python scripts/evaluate_elements.py --reviewed adjudicated.jsonl > reviewed.json
```

1. **Export a clean blind sheet (`--blind`)**: Emits only the 1,800 core source texts, locators, effective dates, and six `null` fields. The export omits both the baseline labels and Lean predictions.
2. **Independent double annotation & adjudication**: Two legal reviewers label independently and reconcile disagreements. Keep all source texts and locators untouched, assign a traceable `review_id`, and replace all six `null` values with string arrays matching the [field definitions](element-reference.md) (`[]` for confirmed absence; keep unresolved entries `null` until adjudicated).
3. **Scoring with completeness and source checks (`--reviewed`)**: Demands exactly one complete adjudicated row per core paragraph and refuses to score if any row is missing, duplicated, altered in text or date, incomplete, or uses an invalid modality. Scores print strictly to stdout, while maintainers verify reviewer independence and adjudication provenance.
