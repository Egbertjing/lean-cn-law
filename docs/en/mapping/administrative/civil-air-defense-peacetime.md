## Peacetime use of civil air defense works, demolition and siren test notices

The [Civil Air Defense Law of the People’s Republic of China](https://gfdy.sh.gov.cn/zwgk/jcgk/zcfg/flfg/20201109/b234528bfc4646b9b2c3131ea430d007.html) (national identifier `cn_04_031`) took effect on 1997-01-01. The [amending decision](https://www.caac.gov.cn/PHONE/XXGK_17/XXGK/FLFG/201601/t20160112_26500.html) took effect upon promulgation on 2009-08-27. The [National People’s Congress list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=12) records that amendment. The quoted passages match both the Shanghai Municipal National Defense Mobilization Office text and the repository’s fixed copy.

Module `CnLaw.Semantics.Administrative.PeacetimeCivilAirDefense.WorksAndNotices`, namespace `CnLaw.Semantics.CivilAirDefense.Peacetime`.

| Article | Facts that change the result | Proof |
| --- | --- | --- |
| 4(2) | The central share enters the central budget. Each local people’s government at or above county level budgets its own share. A lower or unknown level leaves the local allocation open without changing the central result. | `budget_split` |
| 5(2), 26 | Investors use and manage the works in peacetime and receive the proceeds. The funds must come from that peacetime use. Both rights can coexist with a breach if the use impairs air defense effectiveness. | `proceeds_iff`, `rights_with_limit`, `impairment_iff` |
| 25(3) | For a unit responsible under national rules, either construction or use suffices. Maintenance can be required before first use. | `upkeep_iff`, `unused_project` |
| 27, opening clause | Work by an organization or individual is prohibited if it impairs use or reduces protective capacity. Discharge, dumping and hazardous items are outside this check. | `work_iff` |
| 28 | For works under Article 21, check necessity and prior approval by the competent civil air defense department separately from compliant reconstruction or compensation by the demolishing unit. Compensation cannot replace approval. Approval alone does not prove performance. | `removal_iff`, `payment_without_approval`, `approval_without_performance` |
| 35(2) | The host unit maintains the siren facility. A finding of unauthorized removal requires actual removal and lack of authorization. Unverified authorization leaves that finding open. | `host_cannot_self_authorize` |
| 35(3) | Local people’s governments may organize tests as needed starting at county level. Lower levels fall outside this grant. An unknown organizer leaves authority open. Timely notice cannot supply authority. | `organizer_edges`, `unknown_actor` |
| 35(3) | Published notice 4 days ahead falls short, while 5 and 6 days suffice. Confirmed nonpublication without an interval fails. A missing interval after publication or an interval contradicting nonpublication leaves the result open. | `notice_iff`, `short_notice`, `notice_edges`, `no_interval` |

The level threshold includes the named level. To model a minimum notice period, the last permissible publication day is taken to be day 5 before the test. This is a modeling interpretation. The input is the externally verified test day minus the publication day. Negative values indicate later publication. The model does not choose between working and calendar days. The notice check concerns an actual test.

Article 5 does not establish title to the works in this model. Under Article 28, a payment receipt alone cannot establish that applicable rules recognize compensation as performance. If both reconstruction and compensation remain unverified, performance remains open. An actor outside the specified class is not presumed exempt. The existing `Liability` module covers construction and sanctions under Articles 22, 48 and 49. Demolition alone does not establish refusal to rebuild here.
