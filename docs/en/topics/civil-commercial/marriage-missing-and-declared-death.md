# Cross-Checking Marital Status Under Declaration of Missingness and Death

[中文](../../../topics/civil-commercial/marriage-missing-and-declared-death.md) · [National audit proofs](../../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean) · [Litigation divorce model](../../../../CnLaw/Semantics/CivilCommercial/Family/DivorceLitigation.lean)

This note documents statutory, administrative, and formal-model cross-checks for two unreviewed family-law questions in the repository review ledger (AI-assisted preparation; substantive legal classification remains reserved for independent legal reviewers):

1. Precedence between Article 1079(4) and Article 1081 of the [PRC Civil Code](../../../../corpus/civil_code_family.md) when an active-duty service member is declared missing (candidate `b250192e1269`, [screening record](../../../../reports/national_300_semantic_audit/03_civil_commercial.md#L556), [practice screening note](../../../../reports/practice-review/records-001-150/README.md#L517)).
2. Interaction between Article 49 and Article 51 of the [PRC Civil Code](../../../../corpus/civil_code_general.md) when a person declared dead remarries while the original spouse neither remarried nor declared an objection in writing (candidate `9761e68739d0`, [screening record](../../../../reports/national_300_semantic_audit/03_civil_commercial.md#L532), [practice screening note](../../../../reports/practice-review/records-001-150/README.md#L493)).

---

## 1. Divorce Where an Active-Duty Service Member Is Declared Missing (`b250192e1269`)

### Statutory and Regulatory Basis Checked

- **PRC Civil Code (effective 1 January 2021)**:
  - Article 40: Where a natural person's whereabouts have been unknown for two full years, an interested person may apply to a people's court to declare that person missing.
  - Article 1079(4): Where one spouse is declared missing and the other spouse files a divorce action, the divorce shall be granted.
  - Article 1081: Where the spouse of an active-duty service member requests a divorce, the consent of the service member shall be obtained, unless the service member has committed a major fault.
- **Supporting Judicial Interpretations**:
  - Article 64 of [Interpretation (I) on the Book of Marriage and Family](../../../../corpus/civil_code_family_interp1.md) (Fa Shi [2020] No. 22, effective 1 January 2021) links major fault under Article 1081 to the first three items of Article 1079(3) and other major faults causing breakdown of mutual affection. It does not classify unknown whereabouts or a declaration of missingness as a major fault, nor does it state a priority rule between Article 1079(4) and Article 1081.
  - Neither [Interpretation (II) on the Book of Marriage and Family](../../../../corpus/civil_code_family_interp2.md) (Fa Shi [2025] No. 1, effective 1 February 2025) nor Articles 14–15 of the [Interpretation on the General Provisions](../../../../corpus/civil_code_general_interp.md) (Fa Shi [2022] No. 6, effective 1 March 2022) establishes an explicit exception to military consent upon a declaration of missingness.

### Comparison Against Existing Formal Models

- `civilCode_art1079_art1081_missing_military_clash` in `CnLaw/Findings/NationalAudit/CivilCommercial.lean` models two side-by-side boolean predicates showing that `declaredMissing = true`, `isMilitary = true`, `majorFault = false`, and `militaryConsent = false` satisfy both the grant trigger under Article 1079(4) and the denial restriction under Article 1081.
- `CnLaw/Semantics/CivilCommercial/Family/DivorceLitigation.lean` models `shouldGrantLitigationDivorce` (Article 1079) and `militarySpouseDivorceAllowed` (Article 1081) as separate functions, without composing them into one adjudication function or modeling whether prolonged absence changes active-duty status.

### Single-Fact Comparison Matrix and Open Legal Question

| Changed Fact | Article 1079(4) | Article 1081 | Outcome & Boundary |
|---|---|---|---|
| Absent for two years, not yet judicially declared missing | Not triggered | Applies | No clash yet; military consent or major fault required |
| Declared missing, and discharged or major fault proven | Triggered | Restriction lifted | Both articles allow divorce; clash dissolves |
| Declared missing by effective judgment, still active duty, no major fault, unable to consent | Shall grant divorce | Consent required | **Core interpretive split**: statutory precedence must be decided |

**Key Question for Independent Legal Review**: Where an active-duty service member has been judicially declared missing without evidence of major fault and retains active-duty status, does Article 1079(4) prevail as a specific mandatory divorce ground (or restrict Article 1081 due to objective impossibility of consent), or does military-marriage protection continue to bar unilateral divorce until discharge or a declaration of death?

**Search Boundary**: Public statutes, judicial interpretations, and open summary searches did not yield a verified final court judgment carrying an official case number that directly adjudicates the precedence between an effective declaration of missingness and Article 1081 consent.

---

## 2. Restoration of Prior Marriage When the Person Declared Dead Remarries (`9761e68739d0`)

### Statutory and Regulatory Basis Checked

- **PRC Civil Code (effective 1 January 2021)**:
  - Article 49: A declaration of death of a natural person who is not dead does not affect the validity of civil juristic acts performed by that person during the period of the declaration of death.
  - Article 51: The marriage relationship of a person declared dead terminates from the date of the declaration. If the declaration is revoked, the marriage relationship is automatically restored from the date of revocation, unless the person's spouse has remarried or has declared in writing to the marriage registration authority an unwillingness to restore it.
  - Articles 1051(1) and 1054: Bigamy renders a marriage void from the outset, and the party without fault may claim damages.
- **Supporting Judicial Interpretations and Administrative Regulations**:
  - Neither Articles 16–17 of the Interpretation on the General Provisions (Fa Shi [2022] No. 6) nor the Marriage and Family Interpretations extend Article 51's proviso to remarriage by the person declared dead.
  - Under Articles 4, 8, and 10 of the revised [Marriage Registration Regulations](https://www.gov.cn/zhengce/content/202504/content_7018215.htm) (State Council Order No. 804, effective 10 May 2025), mainland marriage registration authorities rely on a national marriage database linked with public security and court records and verify resident ID cards and marital status online. While household deregistration generally prevents domestic re-registration, a subsequent marriage under Article 49 can still arise via two factual paths: **Path A**, a valid marriage registered abroad and recognized under Articles 21–22 of the Law on Choice of Law for Foreign-Related Civil Relations; or **Path B**, domestic registration completed before record synchronization.

### Comparison Against Existing Formal Models

- `civilCode_art49_art51_bigamy_clash` in `CnLaw/Findings/NationalAudit/CivilCommercial.lean` models the literal wording of Article 51 (`!origSpouseRemarried && !origSpouseRefused`) alongside Article 49 (`declaredDeadRemarried = true`), without adding downstream checks under Articles 1051(1) and 1054 or separating competing doctrinal readings.

### Single-Fact Comparison Matrix and Open Legal Question

| Changed Fact | Post-Declaration Marriage (Art. 49) | Original Marriage (Art. 51) | Outcome & Boundary |
|---|---|---|---|
| Original spouse remarried or filed written objection | Valid | Not restored | No bigamy conflict |
| Original spouse did not remarry/object; domestic registration blocked by database sync | No valid subsequent marriage | Restored | No bigamy conflict |
| Original spouse did not remarry/object; valid foreign or pre-sync subsequent marriage exists | Valid or subject to annulment | Literally restored | **Core interpretive split**: two marriages cannot coexist |

**Key Question for Independent Legal Review**: When a person declared dead has entered into a valid subsequent marriage and the original spouse has neither remarried nor filed a written objection, should systematic interpretation purposively expand Article 51's proviso so that remarriage by either party blocks automatic restoration, or should the original marriage restore first while the subsequent marriage is invalidated for bigamy under Articles 1051(1) and 1054?

**Search Boundary**: Public case summaries reviewed so far concern remarriage by the left-behind spouse; no verified official case judgment directly resolving remarriage by the person declared dead themselves was located.
