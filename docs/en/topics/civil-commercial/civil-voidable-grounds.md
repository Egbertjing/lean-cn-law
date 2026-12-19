# When can a juristic act be revoked? Boundaries of Civil Code Arts. 147, 148 and 151

[中文](../../../topics/civil-commercial/civil-voidable-grounds.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/VoidableGrounds.lean) · [Mapping](../../mapping/civil-commercial/civil-voidable-grounds.md)

Material mistake, fraud by one party and manifest unfairness are three grounds for revocation in the Civil Code General Part. When do they apply, what facts are required, and how do they differ from third-party fraud and duress? This topic decomposes Articles 147, 148 and 151 into checkable elements and links them to the existing third-party fraud, duress and revocation-period modules.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 147, 148 and 151.
- Third-party fraud (Article 149), duress (Article 150) and revocation periods (Article 152) are handled by `ThirdPartyFraudVoidable`, `DuressRevocableWindow` and `CivilTimeLimits`; this topic does not duplicate them.
- Not covered: the object and materiality of mistake, fraudulent intent and causation, findings of distress/lack of judgment/manifest unfairness, burden of proof, revocation procedure, restitution and compensation after revocation (Article 155 et seq.).

## Boundaries proved by the model

- **Material mistake (Article 147)**: a misunderstanding, materiality, and the act being based on that mistake must all hold for the right of revocation.
- **Party fraud (Article 148)**: fraud by one party, causing the other to act against true intent, and performance of the juristic act must all hold for the right of revocation.
- **Manifest unfairness (Article 151)**: taking advantage of the other party's distress or lack of judgment, that exploitation causing manifest unfairness at formation, and performance of the juristic act must all hold; either distress or lack of judgment suffices, but the exploitation must cause the unfairness at formation. “Other circumstances” remain an open category.

## Examples and boundaries

- A misunderstanding exists and the act is based on it, but the mistake is not material: no Article 147 right of revocation.
- A party commits fraud and causes the other to act against true intent: the defrauded party has a right of revocation; fraud without causing acting against true intent: no right under Article 148.
- A party exploits the other's distress and thereby causes the act to be manifestly unfair at formation and performed: the injured party has a right of revocation; exploitation established without causing unfairness or with causation undetermined is respectively negated or undetermined; neither distress nor lack of judgment established: no right under Article 151.

## Questions for legal review

1. The object and standard of “material mistake” (nature of the act, counterparty, subject matter's variety/quality/quantity, etc.) and its relationship with the General Part interpretation.
2. The boundary between party fraud (Article 148), third-party fraud (Article 149) and duress (Article 150), including fraudulent intent, causation and burden of proof.
3. The open category of “distress, lack of judgment and other circumstances” in Article 151, the timing of “manifestly unfair at formation”, and the subjective/objective elements.

## Scope and verification

- Proofs establish logical consequences of the elements in Articles 147, 148 and 151 on given facts; mistake, fraud, distress, causation, unfairness and evidentiary facts are determined externally, and the model does not replace individual adjudication. The module distinguishes establishment of a ground, continued existence of the right and actual revocation: it decides neither whether the right survives the limitation period nor whether a court or arbitral tribunal actually revokes the act.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.VoidableGrounds` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/VoidableGrounds.lean --check-downstream` kills 8/8 exhaustive mutants (0 survived).
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-voidable-grounds.json`](../../../../data/semantic_coverage/civil-voidable-grounds.json).
