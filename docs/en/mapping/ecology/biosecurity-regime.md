---

## Biosecurity risk assessment, reporting and human genetic resources

[Biosecurity Law of the People’s Republic of China](https://www.mee.gov.cn/ywgz/fgbz/fl/202612/t20261209_1189054.shtml) · cn_07_018 · Originally effective 2021-04-15. The [amendment](https://www.forestry.gov.cn/c/www/xxyd/559916.jhtml) took effect on promulgation, 2024-04-26. Checked 2026-12-17 against the official text and the pinned mirror. No differences found in the cited passages.

Module `CnLaw.Semantics.Ecology.Biosecurity.Regime` · Namespace `CnLaw.Semantics.Biosecurity.Regime`

| Article | Conditions and limits | Theorems |
| --- | --- | --- |
| 15.1–2 | Periodic assessment by the national coordination mechanism must draw on monitoring information. Any of four grounds independently triggers prompt departmental assessment and necessary measures, including possible risk identified through monitoring or a tip. | `assessment_iff` |
| 29.1–3 | For an unexplained cluster alone, prompt reporting and protective duties turn on medical or professional institution or staff status. Where reporting is mandatory, personal omission is listed. The instruction clause lists concealment, false reporting and delay. Obstruction is tested separately. | `cluster_only`, `reporting_ban_iff` |
| 44.1–2 | Formalities are assessed separately. Even a positive record of formalities leaves the ban on personal establishment intact. Personal experimental activity is also covered. | `personal_setup` |
| 45.2 | The specific prohibition requires both a lower grade and a catalogue requirement for a higher grade. General grade suitability remains separate. | `grade_iff` |
| 46.1 | For a high-grade laboratory, confirmed and suspected cases both require approval by the competent authority at provincial level or above and reporting to that authority. Denied approval paired with asserted reporting to the approving authority leaves completion unresolved. | `oversight_iff`, `suspected_requires_report`, `unknown_grade` |
| 56.1–2 | Collection grounds cover important genetic families, designated regions and prescribed types and quantities. Preservation and outbound transport, mailing or carriage of material are independent grounds. The purpose exclusion requires a related activity and allows other qualifying purposes. | `other_purpose`, `approval_iff`, `excluded_activity` |
| 56.1.3, 56.3 | For established international research cooperation outside paragraph 2, the exception requires domestic marketing authorization as the aim, a clinical trial institution, an international collaborative trial and no outbound transfer. Filing before the start must cover types, quantity and use. Late filing leaves the exception criteria unchanged. | `trial_iff`, `late_filing`, `cooperation_iff`, `outbound_boundary` |
| 56.4 | Overseas organizations and individuals and institutions they establish or actually control face a ban on domestic collection or preservation of Chinese human genetic resources and on provision abroad. The latter has no domestic-location condition. | `foreign_ban_iff` |
| 57.1 | Check the information recipient independently. Provision or access can trigger prior reporting and backup submission. Reporting alone is insufficient. | `access_only`, `backup_needed` |
| 59.2 | Even where the approval exception and filing conditions hold, the Chinese institution and its researchers must participate substantively throughout and share rights and interests according to law. | `participation_iff`, `filing_does_not_supply_participation` |

Each result answers one question. Missing or conflicting evidence stays unresolved. A negative trigger grants no permission. Article 29 sets no hour count here. Article 46 paragraph 2 is outside scope. The model takes official classifications, competence and timing as external facts.

Article 56 approval and filing and Article 57 reporting refer to the State Council health authority. [Implementing Rules, Articles 16 and 27](https://www.nhc.gov.cn/wjw/c100221/202611/af92912e6ad34535a25706c49b0b8b96/files/%E4%BA%BA%E7%B1%BB%E9%81%97%E4%BC%A0%E8%B5%84%E6%BA%90%E7%AE%A1%E7%90%86%E6%9D%A1%E4%BE%8B%E5%AE%9E%E6%96%BD%E7%BB%86%E5%88%99.pdf) further specify collection and clinical trial filing. Article 27 refers to materials and medical and health institutions. The model retains the statute’s terms and leaves their application to external review. Information access alone does not establish material export. No finding of a legislative defect is made. Independent text-to-rule comparison and legal review remain pending.
