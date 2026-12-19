# Boundaries of voluntary surrender and meritorious service: Criminal Law Art. 67(1) and Art. 68

[中文](../../../topics/criminal/criminal-surrender-merit.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SurrenderAndMerit.lean) · [Mapping](../../mapping/criminal/criminal-surrender-merit.md)

Ordinary surrender requires both voluntary surrender and truthful confession of one's own crime. Confessing after being questioned merely as a suspicious person counts as deemed voluntary surrender unless incriminating items were found; relatives' binding delivery is not voluntary surrender but may support discretionary leniency by reference to surrender. These distinctions determine whether the statutory permissions for lighter, mitigated or exempt punishment open. This topic models the current Criminal Law Arts. 67(1) and 68 together with the key boundaries in the 1998 interpretation and the 2010 opinion, keeping external facts and unresolved readings separate.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 67(1) and Article 68; complements the existing `OtherOffenceDisclosure` module on Article 67(2)–(3).
- [1998 Supreme People's Court interpretation](https://wb.flk.npc.gov.cn/sfjs/PDF/d8c117cba58444b2b6df1c7aee834017.pdf) (Fa Shi [1998] No. 8, effective 1998-05-09), Articles 1, 3, 5 and 7.
- [2010 Supreme People's Court opinion](https://www.court.gov.cn/fabu/xiangqing/2484.html) (Fa Fa [2010] No. 60, issued 2010-12-22), Parts 1, 2, 4, 5 and 8.

Not covered: Article 67(2)–(3) deemed surrender and confession; the 2009 special opinion on duty crimes; verification procedures (Part 6), evidence review (Part 7), sentence balance among joint offenders (end of Part 8), specific leniency ranges, and the substantive standard for a “minor crime”.

## Boundaries proved by the model

- **Ordinary surrender**: voluntary surrender and truthful confession of one's own crime must both hold; surrender permits lighter or mitigated punishment, and a minor crime additionally permits exemption; all are “may”, not “shall”.
- **Voluntary surrender**: questioning merely as a suspicious person followed by voluntary confession, without discovery of incriminating items, is deemed voluntary surrender; discovery of such items defeats the route. Relatives' persuasion, accompaniment, reporting or delivery is deemed voluntary surrender; relatives' binding delivery, or leading police when the suspect does not resist and truthfully confesses, is not voluntary surrender but may support discretionary leniency by reference to surrender. The two legal effects are recorded separately.
- **Truthful confession**: confessed circumstances heavier than unconfessed, or confessed amount greater than unconfessed, generally establishes main-fact confession; indistinguishable circumstances or equal amounts generally do not; voluntary disclosure before authorities master the main facts still does. An identity discrepancy not affecting conviction or sentencing does not prevent truthful confession; concealment affecting conviction or sentencing does. Recantation ordinarily defeats surrender, but truthful confession again before the first-instance judgment restores it. Joint offenders must confess known co-offenders; principals must also confess known joint-crime facts of other co-offenders.
- **Meritorious service**: exposing another's crime which is verified, providing important clues that solve another case, preventing another's crime, assisting arrest, or other outstanding contribution—any one establishes merit. Major merit distinguishes case-based and non-case contributions: case-based major conduct (exposing major crime, major clues, preventing major crime, assisting arrest of a major suspect) requires a case standard such as possible life imprisonment or above or significant influence in the province or nationally; non-case contributions such as other major contributions to the state and society do not require that case standard and establish major merit independently. Clues obtained illegally, in violation of supervision rules, through official duties, or provided by relatives cannot establish merit. Assisting arrest requires one of the listed acts and a resulting arrest; merely providing basic information or contacts/hiding places known before or during the crime does not count.
- **Leniency permissions**: ordinary merit permits lighter or mitigated punishment; major merit permits mitigated punishment or exemption. The model proves statutory permissions only and does not turn “may” into “must” or the 2010 opinion's “generally should” into a mandatory rule.

## Examples and boundaries

- Questioned as suspicious and voluntarily confessing, but incriminating items are found: the route fails.
- Relatives bind and deliver the suspect, who then truthfully confesses: not voluntary surrender, but eligible for discretionary leniency by reference to surrender.
- In repeated same-kind offences, confessed RMB 100,000 and unconfessed RMB 90,000 generally establish main-fact confession; RMB 100,000 and RMB 100,000 generally do not; voluntary disclosure before authorities master the main facts still counts.
- Recantation after surrender and truthful confession, then truthful confession again before first-instance judgment: surrender restored; without restoration: not restored.
- A non-principal joint offender who confesses their own crime and known co-offenders satisfies the scope; a principal must also confess known joint-crime facts of other co-offenders.
- Ordinary merit established while the major standard is undetermined: lighter and mitigated permissions are established; exemption remains undetermined.
- Merely providing a co-offender's name, address or appearance, or contacts/hiding places known before or during the crime, does not establish assisting arrest; arranging a lure, identifying in person or leading investigators to arrest, and thereby causing the arrest, does.

## Questions for legal review

1. **The practical boundary between the 2010 opinion's relatives-delivery rule and the 1998 interpretation's persuasion/accompaniment/reporting-delivery rule**: the model treats persuasion, accompaniment, reporting or delivery as deemed voluntary surrender and binding delivery or leading police (with no resistance and truthful confession) as not voluntary surrender but eligible for discretionary leniency. The facts may overlap in individual cases; is a finer ordering or evidentiary rule needed?
2. **The exception space in “generally” under the 2010 opinion Part 2**: when confessed and unconfessed circumstances cannot be distinguished or amounts are equal, “generally not” main-fact confession; the model defaults to not established. Should an open, rebuttable candidate or a duty to give reasons be modelled separately?
3. **The 2010 opinion Part 8's “generally should” versus the statute's “may”**: the model proves only statutory permissions and does not elevate “generally should” into a legal duty. Should this sentencing-policy statement be modelled separately, and how should “surrender leniency appropriately wider than merit leniency” interact with individual sentencing?

## Scope and verification

- Proofs establish logical consequences of the stated conditions on given facts; crime seriousness, truthfulness, verification, possible life imprisonment and aggravation are determined by the competent authorities, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderAndMerit` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SurrenderAndMerit.lean --check-downstream` kills 24/24 sampled mutants and 48/48 exhaustive mutants (0 survived).
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against the Criminal Law corpus, the Supreme People's Court 2010 opinion page and the official 1998 interpretation text; national coverage entries are in [`data/semantic_coverage/criminal-surrender-merit.json`](../../../../data/semantic_coverage/criminal-surrender-merit.json).
