# M3.3 Paragraph-Level Norm Element Reference Set

[Evaluation guide & results](element-evaluation.md) · [Texts and labels](../../results/element_reference/source.jsonl) · [Generator](../../scripts/element_reference.py) · [Offline tests](../../scripts/tests/test_element_reference.py) · [中文](../element-reference.md)

Once the Layer-2 pipeline compiles all 300 national statutes into 48,546 Hohfeldian norms (`Norm` IR), a central empirical question follows: how accurately does it extract each paragraph's modality, actor, conditions, exceptions, time limits, and monetary or proportional figures? To measure extraction quality without peeking at model predictions, this benchmark constructs an independent **1,930-paragraph** reference set consisting of 1,800 core paragraphs plus 130 targeted cross-departmental paragraphs.

> **Honest scope note**: The Layer-3 verified corpus anchors source texts and exact locations for the main split, **but the six semantic labels themselves are independent rule-based and AI-assisted baselines not yet adjudicated paragraph-by-paragraph by legal scholars**. Sampling and annotation read only statute texts, catalogs, structural skeletons, and kernel enums—never the predictions being evaluated.

## Deterministic sampling and version anchors

1. **Corpus & mirror digests**: Verify local files against the [corpus manifest](../../corpus/manifest.json) and verify mirror inventory and statute digests against the [national skeleton index](../../reports/national_300_skeleton_index.json) (dated `2026-12-12`, pinned to [lexifina/china-law commit `8cfb75cfc5f3`](https://github.com/lexifina/china-law/tree/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f)).
2. **Exact paragraph alignment**: Strip book or excerpt qualifiers and require matching statute titles, effective dates, article numbers, paragraph indices, and character-identical parsed paragraph text, excluding paragraphs with enumerated items and unnumbered bodies. This yields 3,733 paragraphs across 2,482 articles; offline tests additionally verify that every core paragraph resolves to an in-force slot in `CnLaw/Generated`. Text alignment confirms provenance and location only—the depth of Layer-3 semantic modeling varies by provision.
3. **Core split (`core`, 1,800 paragraphs)**: Prior to annotation, compute the SHA-256 digest of the UTF-8 string `element-v1/{law_id}/{article}/{para}`. Keep the lowest-digest paragraph per article, then rank articles using paragraph index `0`. Reserve each statute's top-ranked article first and fill remaining slots in global digest order to reach 1,800 distinct articles across 15 laws (892 from the *Civil Code*).
4. **Targeted departmental split (`supplement`, 130 paragraphs)**: Drawn outside the core frame across all nine normative categories (the Constitution plus all eight legal departments). Within each department, take up to three distinct articles in order for monetary/proportional cues, time limits, provisos, conditions, and general prose (ranked by digest and requiring a final Chinese full stop), producing 10 rows for the Constitution and 15 for each of the other eight departments. This split is always scored separately from `core`.

### How to check that reviewers received the same sample

The sample includes paragraph 1 of Civil Code Article 18. Substituting paragraph 2 with its own text and line numbers would still give 1,800 distinct articles with valid sources, yet reviewers would see a different condition.

Before generating the reference, exporting a blind sheet or scoring, the scripts check separate SHA-256 digests for the core and supplemental samples. Each group is sorted by law ID, article string and paragraph number. The digests cover text, edition and source locations. They exclude `fields` and `kind_origin`, so reordering rows or revising annotations leaves them unchanged.

On `sample_drift`, rerun the pinned-mirror check below and compare the affected group's locations, texts and sources. For an intentional sample revision, rerun selection over the full candidate pool and review the changes before labeling. Then update `SAMPLE_SHA256` in `scripts/element_reference.py` and record the version. Reordering the submitted rows alone cannot reveal which original paragraph was displaced.

## Six-field schema and abstention semantics

Each JSONL record identifies a unique `(law_id, article, para)` (inserted articles use forms like `17-1`, paragraphs start at `1`). Mirror provenance uses `title`, `effective_date`, `mirror_path`, and `line`, while core rows add `corpus_id`, `corpus_path`, and `corpus_line`; `text` preserves the parsed paragraph. Every entry under `fields` is a deduplicated string array—modalities use kernel enum names, while the other five fields contain contiguous spans from the source paragraph.

**Confirmed absence vs. abstention**: An empty array `[]` records confirmed absence under the field definition, whereas **an omitted key marks an abstention and is skipped during scoring**.

| Field | Annotation scope | Core (labeled / positive) | Supplement (labeled / positive) |
|---|---|---:|---:|
| `who` | Explicit actors matched by role vocabulary and predicates (including actors in conditional clauses), preserving joint-actor wording | 968 / 968 | 36 / 36 |
| `kind` | Set of [kernel NKind](../../CnLaw/Kernel/Norm.lean) modalities (multiple modalities permitted per paragraph) | 1,800 / 1,800 | 130 / 130 |
| `cond` | Preconditions or triggering events from conditional clauses, keeping grammatical endings such as “的” and “时” | 1,068 / 854 | 69 / 62 |
| `exc` | Provisos, exclusions, and “unless otherwise provided” reservations, retaining lead-in markers where recognized | 1,785 / 222 | 126 / 28 |
| `when` | Explicit quantified deadlines, durations, and sentences, preserving start points and boundaries where recognized | 1,302 / 102 | 109 / 32 |
| `amt` | Monetary sums, multiples, fractions, and proportions (including voting shares), keeping each numeric range intact | 1,790 / 48 | 130 / 31 |

Rule-derived modalities carry `kind_origin=rule`. For the 482 core and 37 supplemental paragraphs lacking decisive surface markers, an AI annotator read the raw source text alone and recorded the modalities in `READINGS` (`kind_origin=ai_source_reading`), protected by a combined source-text digest check. The other five fields are rule-derived throughout. Comparison is strictly paragraph-local: it neither carries over implied subjects from neighboring paragraphs nor pairs elements across multiple norms within a paragraph.

Keep three caveats in mind when interpreting results: `who` currently contains no labeled negatives; `amt` and `when` are heavily negative-dominated; and surface rules can miss omitted subjects, nested clauses, non-numeric time limits, or ambiguous phrasing—or treat ordinary contrasts as exceptions—while slight span-boundary differences reduce exact-string scores. Always report labeled counts alongside positive counts and inspect disagreements directly against the statute text; neither split should be extrapolated as a nationwide accuracy estimate.

## Reproduction

Run from the repository root pointing to a local checkout of the pinned mirror:

```sh
python scripts/element_reference.py --mirror /path/to/china-law --check
python -m unittest scripts.tests.test_element_reference
```

Omit `--check` to regenerate `source.jsonl`. Offline unit tests require no mirror and verify corpus texts, skeleton slots, label invariants, and edge cases. Version any future policy changes and freeze the updated reference before inspecting predictions.
