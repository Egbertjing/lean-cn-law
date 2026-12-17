## Blood collection, clinical checks and fee relief

The [Blood Donation Law of the People's Republic of China](https://www.fxxq.gov.cn/xqq/file/2023-11-16/17001036281374028e4928a108a34198018bd612a5691edf.pdf) (cn_04_032) was adopted and promulgated on 1997-12-29 and took effect on 1998-10-01. The [NPC catalogue](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=12) lists the original edition. The cited passages match the pinned mirror `lexifina/china-law@8cfb75cf/法律/献血法`.

[CnLaw.Semantics.Administrative.BloodDonation.ClinicalSafety](../../../../CnLaw/Semantics/Administrative/BloodDonation/ClinicalSafety.lean) · `CnLaw.Semantics.BloodDonation.ClinicalSafety`

| Provision | Scope and boundary | Proof |
| --- | --- | --- |
| 2.2, 9.1 | For healthy citizens volunteering to donate, ages 18 through 55 in completed years are included, 17 and 56 excluded. Stations still owe a free necessary examination. Medical ineligibility triggers explanation and a bar on collection. Unknown fitness leaves that trigger open. | `encouraged_iff`, `screening_triggers`, `encouragement_no_clearance` |
| 9.2 | The usual volume is 200 mL. Both 199 and 201 depart from it without exceeding the cap. Volumes of 399 and 400 are within the cap, 401 exceeds it. A missing or 0 reading leaves both checks open. | `volume_limits`, `missing_records` |
| 9.2 | Repeat whole blood collections must be at least 6 calendar months apart. From 2023-08-31, 2024-02-28 is early, while 2024-02-29 and 2024-03-01 meet the minimum. Missing, invalid or reversed dates leave the result open. | `interval_result`, `cutoff_inclusive` |
| 10.3, 13 | Stations must withhold untested blood and blood that failed testing. Missing evidence differs from confirmed omission. A station test can pass even when the institution skips its check. Blood below national standards cannot be used clinically. | `supply_bar`, `separate_checks` |
| 14.1, 14.2 | Check collection, storage, separation and testing costs individually. Other items need separate evidence. An unpaid donor in clinical need is exempt. A spouse or lineal relative needs support under applicable provincial rules for the waiver or reduction requested. Both grounds can coexist. | `named_relief`, `unresolved_relief` |
| 19, 22 | A station collecting in breach of operating rules and medical staff using substandard blood on a patient each trigger correction. Compensation also requires resulting harm to the donor or patient respectively. An unconfirmed or wrong actor, or denial of use coupled with harm attributed to that use, leaves both outcomes open. | `collection_triggers`, `patient_triggers`, `unconfirmed_actor`, `conflicting_use`, `harm_pending` |

The model compares whole blood volumes in integer millilitres. It uses the last day of the target month when the corresponding day is absent, with no holiday adjustment. These are modelling conventions. The model does not decide platelet intervals, actual eligibility, provincial rates or monetary awards. Articles 11, 18 and 20 remain in existing work. A volume finding alone does not establish illegal collection.
