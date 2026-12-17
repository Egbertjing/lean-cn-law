# Government procurement legal review queue

The [Chinese review register](../../../topics/economic/government-procurement-review.md) keeps the original 132 identifiers. There are 120 open questions and 12 withdrawn claims. Each entry separates the model's default from alternatives and gives its sources, reasoning and relevant proof names. These are requests for review. No entry is presented as an independently confirmed legislative defect.

## Six priority questions

| ID | Sources | Question to check | Evidence |
|---:|---|---|---|
| 1 | Implementing Regulations, Arts. 18 and 20 | Where only a subsidiary bids, does the designer exclusion extend to it? What additional facts trigger another exclusion? | [designer_affiliate_gap](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Party/Joint.lean) |
| 2 | Procurement Law, Arts. 46, 52, 53 and 55 | Can the last complaint date follow the signing deadline on the same calendar? What changes if the last day rolls over? | [every_timely_signing_precedes_rolled](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Cross/Timeline.lean) |
| 3 | Procurement Law, Arts. 56–57 and Order 94, Arts. 26–28 and 42 | Can a 30-day suspension cover an entire 30-working-day decision period? Check the starting event and exclusions. | [pause_cannot_span](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Cross/Timeline.lean) |
| 52 | Implementing Regulations, Art. 68, Procurement Law, Art. 71 and Order 94, Art. 36 | In a non-serious case of no reply, does a warning follow automatically? Compare N3ca-03 and N3ca-05. | [warning_for_silence](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Readings.lean) |
| 124 | Implementing Regulations, Art. 25 and Cai Ku [2014] 214, Art. 3 | Is competitive consultation among the options for works exempt from mandatory tendering? Compare N3cb-04. | [works_consultation](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Readings.lean) |
| 17 | Procurement Law, Art. 36 and Order 87, Art. 31 | Do three responsive bidders of two brands meet the threshold under comprehensive scoring? N3cb-08 gives an additional, non-dispositive reason. | [brand_count](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Readings.lean) |

## Finding an entry

The register groups the open entries by procurement method and publication (24), qualification and collusion (14), tender procedure and time (10), challenges and complaints (18), preferences and low-price review (29), contract and payment (10), experts and oversight (9), and external instruments (6). The six priority items are included in those totals.

Withdrawn IDs are 47, 49, 50, 51, 62, 64, 77, 81, 82, 85, 94 and 120. The appendix keeps the reason for each withdrawal so that the absence of a live claim can be checked. For historical drafts and secondary reports, check the operative text and effective date before relying on an interpretation.

[Source codes](../../../../data/government_procurement/sources.csv) · [Issue-level case checks](government-procurement-cases.md) · [Regression examples](../../../../CnLaw/Examples/GovernmentProcurement/Defaults)
