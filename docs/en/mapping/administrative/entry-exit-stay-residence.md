## Foreign nationals’ stay, residence and accommodation registration

[Exit and Entry Administration Law of the People’s Republic of China](https://www.nia.gov.cn/n741440/n741547/c1013311/content.html) · `cn_04_058` · adopted 2012-06-30 · effective 2013-07-01. The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=14) identifies the 2012 text. On 2026-12-17 all 13 paragraphs of the 6 articles matched the National Immigration Administration page and the pinned mirror after layout whitespace was removed.

Module `CnLaw.Semantics.Administrative.EntryExit.StayAndResidence` · namespace `CnLaw.Semantics.EntryExit.StayAndResidence`.

| Article | What changes the result | Proofs |
| --- | --- | --- |
| 29.2, 32 | With the right office and materials, filing 7 to 29 days early meets the visa stay extension threshold. A residence extension requires at least 30 days’ notice. The offices correspond to the place of stay and residence respectively. | `extension_requirements`, `visa_only_band`, `missing_lead` |
| 29.3 | Prior extensions plus the proposed days may equal the original visa duration. Adding 0 days cannot cure an existing excess. | `cumulative_cap` |
| 30.1 | For a foreigner whose visa requires a residence permit after entry, filing with the designated office at the intended residence on counted day 30 from entry is timely. Day 31 is late. | `filing_window` |
| 30.2 | From receipt of materials, review must finish by the decision, which is due by counted day 15. Same-day events qualify. Reversed or missing records remain unresolved. | `ordered_decision`, `incomplete_record` |
| 30.3 | Work-category residence permits have a 90-day minimum and non-work residence permits a 180-day minimum. Both have a 5-year maximum. Both endpoints count. Invalid dates or unknown categories leave the result open. | `term_bounds`, `term_unresolved` |
| 33.2 | The holder has through counted day 10 from a change in registered particulars to apply at the designated residence office. Which particulars qualify is an external fact. | `change_window` |
| 34.1–2 | Visa-free entry coupled with a need to stay longer, a foreign crew member or accompanying family member needing to leave the port city, or another applicable ground triggers the duty. The stay permit ceiling and non-work residence permit floor meet at 180 days. | `stay_grounds`, `other_ground_open`, `stay_ceiling`, `shared_endpoint` |
| 39.1–2 | Hotels must register and report to local police. Elsewhere the guest or host registers with police at the place of residence. Exactly 24 hours from check-in qualifies, 1 second later fails. Unknown venue leaves both checks unresolved. | `hotel_pair`, `registration_requirements`, `venue_unresolved` |

For Articles 29, 30(1), 32 and 33, the office check covers the exit-entry administration of the public security organ of the local people’s government at or above county level at the specified location. Evidence about the subject and each event is assessed externally. Unconfirmed scope leaves the corresponding check unresolved (`outside_scope`). A known failed requirement can settle a conjunction despite other missing facts. The checks do not decide issuance, liability or the special regimes in Article 91.

“Within” includes the endpoint. Advance filing uses the stated lead time as a minimum, counting backwards from expiry. Negative lead means filing after expiry. Day counts are supplied after determining the applicable starting day and calendar. The [2025 revision of the regulations on foreigners’ entry and exit](https://gaj.pingliang.gov.cn/zfxxgk/fdzdgknr/lzyj/zysjzc/art/2025/art_9119a7fa3c734e5a8a06ad5b1b57ed05.html), Articles 13, 18 and 36, separately covers acceptance receipts valid for up to 7 or 15 working days and decisions within their validity. These rules do not supply a general conversion for every statutory day count in this model.

For Article 30(3), duration is measured as the date difference from a verified reference date. The model uses the corresponding calendar anniversary, clamping to month-end when absent. From 2024-02-29 to 2029-02-28 this gives 1826 days. This convention needs confirmation for individual documents. Article 34’s ceiling alone gives no minimum. The shared endpoint confers no right to switch documents.
