# Lawyers Law on forming a firm and opening a branch

[Statutory text in Chinese](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107061), amended 2026-08-28, effective 2026-09-01. `cn_04_027`

Module and namespace `CnLaw.Semantics.Administrative.Lawyer.FirmFormation`

Each application is checked against common and form-specific requirements. Use legally determined full years and check the three-year suspension window separately. Missing counts remain unknown. Comparisons hold the common facts fixed. Documents, review procedure and licensing decisions are outside scope.

| Provision and model | Test and limits | Theorems |
|---|---|---|
| [Art. 17](../../../../CnLaw/Semantics/Administrative/Lawyer/FirmFormation.lean#L58) | Check the name, premises, charter, lawyers, founders’ experience and suspension history, and assets. An unknown suspension record cannot establish a clear record. | `CnLaw.Semantics.Administrative.Lawyer.FirmFormation.common_iff`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.unknown_suspension_not_cleared` |
| [Art. 18](../../../../CnLaw/Semantics/Administrative/Lawyer/FirmFormation.lean#L84) | A partnership requires at least three partners and three years of practice for every founder. Both minima leave the common conditions in force. | `CnLaw.Semantics.Administrative.Lawyer.FirmFormation.partnership_iff`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.two_partners_insufficient`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.partnership_at_minima` |
| [Art. 19](../../../../CnLaw/Semantics/Administrative/Lawyer/FirmFormation.lean#L109) | Four years can meet the partnership experience requirement. An individual firm requires five. A founder’s suspension within the window blocks both forms. | `CnLaw.Semantics.Administrative.Lawyer.FirmFormation.individual_iff`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.four_years_distinguish_forms`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.five_years_preserve_common`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.suspension_blocks_both` |
| [Art. 22](../../../../CnLaw/Semantics/Administrative/Lawyer/FirmFormation.lean#L147) | The parent partnership must have existed for three years and have at least twenty practicing lawyers. The test distinguishes nineteen from twenty. Extra staff cannot establish an unknown firm age. | `CnLaw.Semantics.Administrative.Lawyer.FirmFormation.branch_threshold_iff`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.branch_nineteen_twenty`<br>`CnLaw.Semantics.Administrative.Lawyer.FirmFormation.branch_age_unknown` |
