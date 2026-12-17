## Regulations Article 35 and PIPL Article 38: where the lists of outbound conditions differ

PIPL Article 38(1) requires one of four conditions for a necessary outbound transfer of personal information: security assessment, certification, standard contract, and "other conditions prescribed by laws, administrative regulations, or the national cyberspace authority". Article 35 of the Regulations lists eight: the first three are again assessment, certification and standard contract; items 4–7 are necessity for a contract with the individual, cross-border HR, statutory duties or obligations, and emergencies; item 8 is other conditions.

Taking each condition as an external input and modeling both readings in parallel via `LegalModel` and `CnLaw.Interpretation`, the model proves three things:

1. Whatever the literal PIPL list permits, the Regulations list permits (`pipl_subset_regulation`).
2. Comparing the conditions each list enumerates on its face, the difference is exactly items 4–7 of the Regulations (`difference_iff`).
3. If items 4–7 are read as the "other conditions prescribed by administrative regulations" in PIPL item 4, the difference disappears (`absorbing_reading_agrees`), while the literal and absorbing candidates exhibit a proven `DisagreeOn` divergence whenever only one of the added grounds holds (`candidates_disagree_on_added_grounds`).

Point 3 has textual support: the PIPL item expressly includes conditions prescribed by administrative regulations, and the Regulations are one. Whether it means items 4–7 may leave the country without assessment, contract or certification also depends on the 2024 Provisions. Article 5(1)–(3) of those Provisions exempts contract necessity, cross-border HR and emergencies, but does not list statutory duties or obligations. The status of Article 35(6) is therefore left for legal review, the same question as open question 1 in [the outbound-transfer exemptions note](data-export-exemption-routes.md).

The model does not cover treaties (Regulations Article 36, PIPL Article 38(2)), notice or separate consent (PIPL Article 39).
