## Measurement standards, production and liability for measuring instruments

[Metrology Law of the People’s Republic of China](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_5fde74a478f44491a30b1fefcca087d7.html) · cn_05_005 · [Fifth amendment effective 2018-10-26](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html). The excerpts match the pinned mirror `lexifina/china-law@8cfb75cf/法律/计量法`. The [2026-11-06 decision](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F) does not amend this law. No later amendment was found in the search covering the period after 2026-08-28.

[Module and namespace](../../../../CnLaw/Semantics/Economic/Metrology/ProductionControl.lean) `CnLaw.Semantics.Economic.Metrology.ProductionControl`

| Article | Conditions and limits | Proofs |
| --- | --- | --- |
| 8 | Enterprises and public institutions may establish standards for their own needs. Under the general rule the highest standard in each category must pass assessment chaired by the relevant government metrology department before use. Uncertain pilot coverage leaves this requirement unresolved. | `highest_use_iff`, `establishment_and_pilot` |
| 12 | Manufacture or repair requires suitable facilities, staff and verification equipment. Repair alone still requires the equipment. | `capacity_iff`, `repair_needs_equipment` |
| 13 | For a new product never made by that enterprise or public institution, sample performance must pass assessment before production by a government metrology department at or above provincial level. A provincial assessment counts. A lower level does not suffice. | `prior_assessment_iff`, `first_and_level` |
| 14 | An instrument using non-statutory units must also be manufactured, sold or imported contrary to the rules. Import alone leaves a breach unresolved if compliance is unknown. | `prohibited_iff`, `import_rule_unresolved` |
| 15 | Manufacturers and repairers must verify instruments and ensure metrological conformity. Conforming products also require certificates. A certificate cannot replace verification. Its absence alone does not establish nonconformity. A finding of conformity inconsistent with failed performance leaves certification unresolved. | `verification_iff`, `certificate_independent`, `conflicting_quality`, `missing_certificate_alone` |
| 17(1) | Individual businesses have express permission to make or repair simple instruments. No prohibition follows from a missed condition. Check scope and management under paragraph 2 separately. | `simple_work_iff`, `outside_unit` |
| 23 | Making or selling an unapproved new product gives grounds to stop manufacture and sale of that type and confiscate illegal gains. An additional fine is discretionary. A seller need not be a first-time producer. | `stop_iff`, `sale_routes` |
| 24 | Making, repairing or selling a nonconforming instrument gives grounds to confiscate illegal gains with a discretionary additional fine. Repair alone can trigger this provision without triggering Article 23. | `defective_iff`, `repair_routes` |

Check each actor, instrument and event separately. Unverified or conflicting evidence on a fact remains unresolved. Actor-specific checks return no determination for an unconfirmed or different actor. A negative result on a ground establishes no general exemption.

For Article 8, externally check the [pilot extension through 2027-10-22](https://www.samr.gov.cn/xw/zj/art/2024/art_b601b21f5beb4a7e900e4971d18094dd.html) for internal enterprise standards in Beijing, Shanghai, Chongqing, Hangzhou, Guangzhou and Shenzhen. Where applicable, the assessment requirement falls away. The model takes pilot applicability as an input and does not calculate dates or extend the exception to public institutions.

Check [Implementing Rules, Articles 10, 14 and 15](https://www.samr.gov.cn/jls/zcfg/jlfg/art/2023/art_41061647ce67439b948f1a7ff833bd97.html) for jurisdiction, business conditions, type identification and prototype testing. [New Product Measures, Article 3](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_8f47e47edcff49e9a2eb2bab7b74fca9.html) links type approval to production for sale, catalogue inclusion and the regulatory method. Article 13 tests the statutory conditions alone. For Article 23, leave assessment status unresolved if no applicable assessment is identified. Assess at the time of the act.

For the same sale, failed assessment and individual nonconformity may occur separately or together. The model identifies grounds only. It does not decide cumulative penalties, amounts or liability for use under Articles 25–26. Independent text-to-rule comparison and legal review remain pending.
