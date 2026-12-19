## Museum acquisitions, exhibitions and commercial activities

[Regulations on Museums](https://xzfg.moj.gov.cn/front/law/detail?LawID=418), State Council Order No. 659, promulgated 2015-02-09 and effective 2015-03-20. Module `CnLaw.Semantics.Administrative.Museum.Penalties`, namespace `CnLaw.Semantics.Museum.Penalties`. Assess established facts separately for museums within scope. An unknown gain cannot be entered as zero.

| Provision | Result | Proof |
| --- | --- | --- |
| 39 | Unclear or unlawful provenance requires acquisition. A serious adverse impact caused by the exhibition theme or content independently triggers the provision. | `article39_iff` |
| 40(1)–(2) | Commercial activity involving only cultural relics in the collection refers out to cultural heritage rules. Commercial activity involving non-relic collection items independently triggers paragraph 2. | `relics_only`, `non_relic_measures` |
| 19(2), 40(2) | Article 19 separately prohibits departing from the museum’s purpose and harming visitors’ interests. Article 40 lists the two together. Requiring either breach or both changes the outcome exactly when another business activity breaches just one duty and there is no trade in non-relic collection items. Both readings await review. | `other_business`, `business_split` |
| 39, 40(2) | A trigger entails correction and a fine of RMB 5,000–20,000 at zero gain or two to five times positive gain plus confiscation of the gain. In serious cases the registration authority revokes registration. | `no_measures_iff`, `measures_exact` |
| Same | Compared with zero gain, the minimum fine drops for positive gains below RMB 2,500 and the maximum drops below RMB 4,000. For positive gain the ranges intersect exactly from RMB 1,000 through 10,000 inclusive. | `endpoint_drops`, `shared_fine_iff` |
| Same | In whole fen, confiscation plus the maximum fine stays below RMB 5,000 for positive gains through RMB 833.33. At RMB 833.34 the sum is RMB 5,000.04. | `confiscation_plus_max` |

This extends the [Article 39](https://lean-cn-law.com/review.html#6d77a43c21d6) and [Article 40](https://lean-cn-law.com/review.html#34029c7cc073) leads using `museumReg_art39_art40_complete_inversion`. Even one fen of gain yields a fine of two to five fen. Neither provision specifies a fixed band for small positive gains. The comparison covers statutory ranges only. Individual discretion, relief, jurisdiction, concurrent violations and overall severity remain outside scope. The two readings warrant review under the Article 40 lead. No divergence in practice is presumed.

Under Article 40, trading in both classes of objects still triggers the referral for cultural relics (`referral_iff`). With no business activity, neither sanction reading applies. For all inputs, `business_iff` characterizes each outcome and `candidate_directions` fixes the scope of each candidate and its corresponding result.
