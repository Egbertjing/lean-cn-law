---

## Fishing licences, operating areas and vessel inspection

[Fisheries Law of the People’s Republic of China](https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml) · cn_07_004 · revised 2025-12-27 · effective 2026-05-01 · checked 2026-12-17

Module `CnLaw.Semantics.Ecology.Fisheries.Licensing` · namespace `CnLaw.Semantics.Fisheries.Licensing`

| Article | Conditions and limits | Proofs |
| --- | --- | --- |
| 31.3 | Where a vessel requires a vessel and gear allocation, applying for inspection before obtaining it breaches the required sequence. | `premature_iff` |
| 32.1–3 | The minimum is county level generally and provincial level for designated grounds. The fisheries authority under the State Council must issue high seas licences. Unverified issuance differs from confirmed absence. | `county_limit`, `special_levels`, `issuer_evidence` |
| 32.4 | Fishing in waters under foreign jurisdiction requires separate verification of approval by that central authority. Treaties, agreements and foreign law require further review. | `foreign_approval_iff` |
| 33.1–2 | Vessel use requires ownership registration, nationality and inspection certificates. Without a vessel, gear, methods and other requirements still apply. If only the inspection certificate is missing and vessel use is unknown, eligibility remains unresolved. Local issuance also requires consistency with the assigned catch quota. | `vessel_requirements`, `boatless_requirements`, `missing_document`, `local_quota` |
| 34.1 | Check operation type, location, time, gear quantity, catch quota and any further licence conditions. Fishing outside the licensed area fails this check. | `compliance_iff`, `outside_place` |
| 35.2 | Sailing or operating beyond the inspection certificate’s navigation zone is prohibited. Even with the correct issuing level, either geographical limit can be breached independently. | `zone_iff`, `separate_limits` |
| 36.1 | A vessel built, modified, purchased or imported must pass inspection by a vessel inspection body before launch or operation. An allocation cannot replace inspection. Scope remains unresolved unless at least one category is confirmed. | `inspection_iff`, `inspection_scope`, `separate_steps` |

The quoted passages match the Ministry of Ecology and Environment text and the pinned mirror. Each check concerns one application or event within its stated scope. Record disputed or unverified facts as unknown. A decisive failure can still rule out a conjunction. Check Article 32(6) exclusions before applying the licence tests. These results do not determine entitlement, refusal procedure or penalties.

Crossing a boundary alone does not determine the issuing level or a breach. For context, see Articles 25, 31 and 33 of the [2022 text of the fishing licence regulations](https://fgs.moa.gov.cn/flfg/202201/t20220127_6387843.htm) for territorial restrictions, special approvals and refusal grounds. Check applicability separately. The model uses the actual licence conditions. Independent comparison with extracted rules and legal review remain pending. No legislative defect is asserted.
