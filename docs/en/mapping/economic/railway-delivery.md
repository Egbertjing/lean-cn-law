## Railway delivery, collection and sale of unclaimed items

The [Railway Law of the People's Republic of China](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=6948) (national catalogue `cn_05_009`) originally took effect on 1991-05-01. The [second amendment](https://source.nra.gov.cn/jglz/apjc/zcfg/202106/t20210624_198499.shtml) took effect on promulgation on 2015-04-24. Checked on 2026-12-17. The [consultation draft](https://www.nra.gov.cn/xxgk/gkml/ztjg/zqyj/202611/t20261123_352405.shtml) is excluded.

For Article 16(1), the [National Railway Administration copy](https://source.nra.gov.cn/xxgk/gkml/ztjg/gfzd/fl/202111/t20211111_261214.shtml) reads “全国约定的期限”. The Ministry of Commerce text and the repository snapshot both read “合同约定的期限” (the contractual period). The model quotes the latter. Selection between a contractual and a regulatory period requires separate verification.

Module and namespace: `CnLaw.Semantics.Economic.Railway.Delivery`.

| Provision | Facts and legal effect | Proof |
| --- | --- | --- |
| 15(2–3) | Relief supplies or other designated goods have priority. Local traffic requiring national rail transit must enter the national transport plan. Either duty can arise alone. | `independent_plans` |
| 16(1–2) | Arrival beyond the applicable limit triggers liquidated damages. After 30 days overdue without delivery, the consignor, consignee or passenger may claim as for loss. Standing outside these roles or unverified leaves entitlement undecided. | `arrival_boundary`, `request_iff`, `request_evidence` |
| 19(1) | After inspection of goods or parcels, an accurate declaration puts inspection costs and inspection damage on the carrier. A mismatch shifts costs to the consignor and leaves damages unresolved. | `inspection_split` |
| 20(1) | Where packing is needed, the proper-packing fallback requires both national and industry standards to be absent. Ruling out just one does not suffice. | `fallback_iff` |
| 21 | After arrival the consignee or passenger owes unpaid amounts and shortfalls. Late collection triggers storage charges even without arrears. | `storage_without_arrears` |
| 22(1) | After 30 days uncollected from dispatch of the collection notice, or on written refusal by the consignee, the carrier must notify the consignor. Sale follows 30 days without reply from receipt. Conflicting collection and refusal records preserve the notice trigger but cannot establish sale authority. | `freight_iff`, `refusal_needs_receipt`, `conflicting_collection` |
| 22(2) | The first 90 days run from dispatch of notice for parcels and arrival for baggage. If uncollected, public notice is mandatory. Sale is optional after another 90 days uncollected from publication. Excess time in the first stage cannot replace the second. | `announcement_iff`, `missing_period` |
| 22(3–4) | Dangerous or restricted items require handover and bar sale by the carrier. If a shorter period may apply to items unsuitable for long storage, that stage remains unresolved before the ordinary threshold. | `no_self_sale`, `earlier_processing` |
| 22(1–2) | For a net balance of at least 1 fen, day 180 after sale is included. Remittance to the treasury starts no earlier than day 181 if unclaimed in time. Goods also require inability to refund the consignor. For parcels and baggage check recovery by the consignor, consignee or passenger. | `treasury_iff`, `treasury_missing` |

Each assessment concerns one stage of a single consignment. Counted days, service, collection, standing and causation require external evidence. A completed period includes equality, and a recovery window includes its last day. Missing counts cannot establish expiry. Written refusal independently triggers notice. The second count runs only from actual receipt or publication following initiation of the procedure. The model does not validate calendar dates or reconstruct chronology. Withholding a sale finding on conflicting collection and refusal records is an evidentiary convention.

Articles 40 and 42 of the [Railway Freight Transport Rules](https://xxgk.mot.gov.cn/jigou/fgs/202602/t20260226_4200973.html) (effective 2026-05-01) address notice and disclosure of free storage when the carrier unloads, and handling of non-collection or written refusal. Article 22 waiting periods do not set the free storage period under Article 21. The Article 16 claim test leaves amounts and exemptions to separate assessment under Articles 17 and 18 in `LossCompensation`. No legislative defect is asserted.
