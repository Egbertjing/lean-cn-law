## Price Law: pricing catalogues, pricing authorities and liability for ultra vires pricing (`CnLaw/Semantics/Economic/Price/PricingAuthority.lean`)

[Formal model](../../../../CnLaw/Semantics/Economic/Price/PricingAuthority.lean)

This topic covers Articles 19, 20, 22(1), 44, 45 and 47(2) of the Price Law of the People's Republic of China (adopted 29 December 1997, in force 1 May 1998, never amended; `cn_05_030`). It separates three questions: who drafts a pricing catalogue, who sets prices under it, and what follows when a government body prices beyond its authority. Quotations match the pinned mirror `lexifina/china-law@8cfb75c` verbatim. All 32 public theorems compile under the Lean 4.36.0 kernel and depend only on `{propext, Classical.choice, Quot.sound}`. Facts that are not established are kept as `FactStatus.undetermined` rather than forced to true or false.

The topic complements open PRs and does not remodel their articles: Arts. 14, 18, 23, 30, 31, 39, 40 and 41 are in #2247 (`PriceConduct`), Arts. 34 and 43 in #1817 (`PriceInspection`), and Art. 42 in `FixedFines.Economic` on main.

| Provision | Question clarified | Key theorems |
|---|---|---|
| Art. 19(2)–(3) | Drafting and approval belong to different bodies. The central catalogue is drafted by the State Council pricing department and approved by the State Council. A local catalogue is drafted by the provincial pricing department, agreed by the provincial government and reviewed by the State Council pricing department. Approving bodies do not thereby become drafters | `only_state_council_price_dept_drafts_central`, `only_provincial_price_dept_drafts_local`, `central_catalog_iff`, `local_catalog_iff`, `provincial_approval_without_central_review_insufficient`, `provincial_government_approves_but_does_not_draft` |
| Art. 19(3) | A local catalogue must follow the powers and scope set in the central catalogue; if that is unverified, the result stays undetermined | `unverified_central_scope_left_open` |
| Art. 19(4) | The express ban covers local governments below the provincial level. Departments are not named; they lack catalogue power because paragraphs 2–3 do not grant it, not because paragraph 4 bans them | `banned_governments_also_ungranted`, `city_dept_ungranted_but_not_expressly_banned` |
| Art. 20 | Three listed pricing authorities, each confined to its catalogue. Central prices for "important" goods and services also need State Council approval; if importance is unclassified and there is no approval, the result is undetermined | `catalog_scope_is_necessary`, `important_central_price_needs_state_council`, `unclassified_importance_without_approval_left_open`, `state_council_approval_settles_importance` |
| Art. 20(3) | City and county governments need both provincial authorisation and the local catalogue scope. Township governments appear in no paragraph | `city_county_pricing_iff`, `city_county_without_authorization_not_listed`, `township_never_listed` |
| Arts. 19(4) and 20(3) | Catalogue power and pricing power diverge: a county government may not draft a catalogue but may set prices when authorised | `catalog_power_differs_from_pricing_power` |
| Art. 20(2)–(3) | The provincial government itself is not listed as a pricing authority, yet it is the authorising body in paragraph 3 | `provincial_government_authorizes_but_is_not_listed` |
| Art. 22(1) | Price-and-cost investigation and consultation are both required; neither replaces the Art. 23 hearing | `pricing_procedure_iff` |
| Art. 45 | Covers ultra vires setting or adjusting of prices and failure to implement statutory intervention or emergency measures. The body must be ordered to correct and may be publicly criticised; responsible officials receive administrative sanctions. No fine, confiscation or revocation | `article45_three_conducts`, `criticism_discretionary_correction_mandatory`, `no_property_sanction_against_government` |
| Arts. 45 and 20 | Unauthorised city/county pricing and township pricing fall under Art. 45. When the Art. 20 result is undetermined, Art. 45 does not follow automatically. Pricing by the provincial government itself or by city/county departments is undetermined | `unauthorized_city_pricing_triggers_45`, `authorized_city_pricing_not_45`, `township_pricing_triggers_45`, `open_pricing_question_no_automatic_45`, `unlisted_government_actor_left_open` |
| Art. 44 | Correction order and warning do not wait for the deadline. A fine "may" be imposed only after failure to correct within the deadline. The Law sets no amount or range | `warning_does_not_wait_for_deadline`, `corrected_in_time_no_fine`, `article44_fine_iff`, `article44_sets_no_amount` |
| Art. 47(2) | Interest rates, exchange rates, insurance premium rates, securities and futures prices are expressly excluded; whether other prices fall under the Law is still decided by Art. 2 | `exclusion_iff` |

**Boundaries and worked examples**

- **Catalogue power is not pricing power.** A county government that drafts its own pricing catalogue breaches Art. 19(4). The same county government, authorised by the provincial government and acting within the local catalogue, may set a local water price under Art. 20(3). The model decides these separately (`catalog_power_differs_from_pricing_power`).
- **Missing authorisation triggers Art. 45.** Without provincial authorisation, none of the three paragraphs of Art. 20 covers the county's pricing, so the model finds Art. 45 "beyond pricing authority" established (`unauthorized_city_pricing_triggers_45`); with authorisation it does not (`authorized_city_pricing_not_45`).
- **No pecuniary sanction under Art. 45.** The model records fines, confiscation and revocation as unavailable and adds nothing the text does not say.
- **Two stages in Art. 44.** An operator who refuses to supply inspection records may be ordered to correct and warned before the deadline expires, but not fined; one who corrects in time is not fined; only failure to correct by the deadline opens a discretionary fine. The Law sets no amount, so the model fills in none (`art44StatutoryFineRange` is `none`).

**For legal review (not presumed to be legislative defects)**

1. Art. 20 does not list the provincial government itself as a pricing authority, although paragraph 3 makes it the authorising body. Whether it may set government prices directly, or only through its pricing department, is left undetermined (`unlisted_government_actor_left_open`). Possible classification: `interpretiveGap` or `constructiveLeave`, depending on institutional-function rules.
2. Art. 20(3) authorises city and county governments, not their pricing departments, which usually draft the prices in practice. Whether departmental pricing is "beyond pricing authority" under Art. 45 is likewise undetermined.
3. Whether implementing regulations or rules set a range for the Art. 44 fine was not checked in this topic.

**Out of scope**: the substantive pricing criteria in Art. 21; the duty of units to supply information in Art. 22(2); liability of pricing staff in Art. 46; government fees in Art. 47(1).
