import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农业机械化促进法》农机选购、推广、作业与质量责任
2018-10-26 修正施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9871703936d2418bb4a931fd52d463b6.html

第4、15条分别查强迫购买和认证。第16、18条区分公布检测结果与推广目录申请。
第20、21条核对作业防护和有偿服务。第14、32条分别追踪销售者追偿和鉴定致损。
每次只问列出的条件，否定不表示全面免责。证据不足或冲突的单项事实输入未定。
-/

namespace CnLaw.Semantics.Economic.AgriculturalMechanization.QualityAndUse
open CnLaw CnLaw.Organization

/-- 分别记录农民和农业生产经营组织身份。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | farmer | enterprise
  deriving DecidableEq, Repr

@[legal_model] def buyers : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 4, "1"⟩,
        "任何单位和个人不得强迫农民和农业生产经营组织购买其指定的农业机械产品。"⟩
     methods := [.literal]
     conclusion := "两类购买者分别受保护。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.farmer, .enterprise]⟩

@[legal_model] def buyersMapping : LegalModel.EnumerationMapping buyers :=
  { entries := [("农民", [.farmer]), ("农业生产经营组织", [.enterprise])] }

@[legal_model] def forcedPurchase : LegalModel ((Recipient → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 4, "1"⟩,
        "任何单位和个人不得强迫农民和农业生产经营组织购买其指定的农业机械产品。"⟩
     methods := [.literal]
     conclusion := "任何单位或个人强迫受保护者购买其指定产品，才符合本句禁止情形。"
     scopeNote := "仅查强迫指定购买。购买是否成交不作条件。"
     externalFacts := ["购买者身份、是否强迫购买、产品是否由强迫者指定。"] },
   fun buyer forced designated =>
     if buyers.expected.any (fun r => buyer r == .established) then forced.and designated
     else .undetermined⟩


@[legal_auxiliary "仅化简带未定默认值的条件表达式"]
private theorem guard_yes (p : Prop) [Decidable p] (x : FactStatus) :
    (if p then x else FactStatus.undetermined) = .established ↔
      p ∧ x = .established := by
  by_cases h : p <;> simp [h]

theorem coercion_iff (b : Recipient → FactStatus) (f d : FactStatus) :
    forcedPurchase.expected b f d = .established ↔
      (b .farmer = .established ∨ b .enterprise = .established) ∧
      f = .established ∧ d = .established := by
  simp [forcedPurchase, buyers, guard_yes, FactStatus.and_eq_established_iff]

theorem outside_buyer (f d : FactStatus) :
    forcedPurchase.expected (fun _ => .negated) f d = .undetermined := by rfl

@[legal_model] def certificationBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 15, "1"⟩,
        "列入依法必须经过认证的产品目录的农业机械产品，未经认证并标注认证标志，禁止出厂、销售和进口。"⟩
     methods := [.literal]
     conclusion := "出厂、销售和进口共用同一禁止条件。列入强制认证目录后，认证与标志缺一即触及本款。"
     scopeNote := "只核对本款文字条件。免办、特殊进口及实际处罚另查，不从标志倒推已认证。"
     externalFacts := ["强制认证目录归属、已认证、已标注认证标志。"] },
   fun listed certified marked => listed.and (certified.and marked).not⟩

theorem certification_iff (l c m : FactStatus) :
    certificationBar.expected l c m = .established ↔
      l = .established ∧ (c = .negated ∨ m = .negated) := by
  cases l <;> cases c <;> cases m <;> decide

theorem missing_mark (c : FactStatus) :
    certificationBar.expected .established c .negated = .established ∧
    certificationBar.expected .established .established .undetermined = .undetermined := by
  cases c <;> decide

@[legal_model] def saleBars : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 15, "2"⟩,
        "禁止生产、销售不符合国家技术规范强制性要求的农业机械产品。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨certificationBar.reading.source, .relatedProvision, "第十五条第一款的销售限制。"⟩]
     conclusion := "销售同时检查第一款认证条件和第二款强制技术要求，任一禁止事由成立即可。"
     scopeNote := "仅汇总两款文字上的销售禁止事由，认证目录外仍查强制性要求。"
     externalFacts := ["第一款的三项事实及是否符合国家技术规范强制性要求。"] },
   fun listed certified marked conforms =>
     (certificationBar.expected listed certified marked).or conforms.not⟩

theorem sale_iff (l c m t : FactStatus) :
    saleBars.expected l c m t = .established ↔
      (l = .established ∧ (c = .negated ∨ m = .negated)) ∨ t = .negated := by
  cases l <;> cases c <;> cases m <;> cases t <;> decide

theorem unlisted_sale (c m t : FactStatus) :
    saleBars.expected .negated c m t = t.not := by
  cases t <;> rfl

/-- 同一指标在不同程序中分别取证。先进性、适用性、安全性、可靠性依次列出。 -/
@[legal_model, legal_non_action] inductive Criterion where
  | advanced | suitable | safe | reliable
  deriving DecidableEq, Repr

@[legal_model] def publicationTests : LegalModel (List Criterion) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 16, "2"⟩,
        "农业机械试验鉴定机构应当公布具有适用性、安全性和可靠性的农业机械产品的检测结果，为农民和农业生产经营组织选购先进适用的农业机械提供信息。"⟩
     methods := [.literal]
     conclusion := "公布检测结果所指产品须同时具有三项性质。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.suitable, .safe, .reliable]⟩

@[legal_model] def publicationTestsMapping : LegalModel.EnumerationMapping publicationTests :=
  { entries := [("适用性", [.suitable]), ("安全性", [.safe]), ("可靠性", [.reliable])] }

@[legal_model] def publication : LegalModel ((Criterion → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 16, "2"⟩,
        "农业机械试验鉴定机构应当公布具有适用性、安全性和可靠性的农业机械产品的检测结果，为农民和农业生产经营组织选购先进适用的农业机械提供信息。"⟩
     methods := [.literal]
     conclusion := "逐项核实检测结果公布义务的产品条件。"
     scopeNote := "限农业机械试验鉴定机构已经检测的产品。未满足不表示禁止公布。"
     externalFacts := ["该次检测对各指标的认定。"] },
   fun test => FactStatus.all (publicationTests.expected.map test)⟩

@[legal_model] def catalogueTests : LegalModel (List Criterion) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 18, "2"⟩,
        "并通过农业机械试验鉴定机构进行的先进性、适用性、安全性和可靠性鉴定。"⟩
     methods := [.literal]
     conclusion := "入目录的鉴定范围还包括先进性。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.advanced, .suitable, .safe, .reliable]⟩

@[legal_model] def catalogueTestsMapping : LegalModel.EnumerationMapping catalogueTests :=
  { entries := [("先进性", [.advanced]), ("适用性", [.suitable]), ("安全性", [.safe]), ("可靠性", [.reliable])] }

@[legal_model] def catalogue : LegalModel (FactStatus → FactStatus → (Criterion → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 18, "2"⟩,
        "列入前款目录的产品，应当由农业机械生产者自愿提出申请，并通过农业机械试验鉴定机构进行的先进性、适用性、安全性和可靠性鉴定。"⟩
     methods := [.literal]
     conclusion := "国家和省级支持推广目录均要求生产者自愿申请且通过四项鉴定。"
     scopeNote := "只核对本款必要条件，不推出已入目录、强制认证或补贴资格。"
     externalFacts := ["生产者已申请、生产者有无自主申请意愿（不代表已经递交）、农业机械试验鉴定机构各项鉴定是否通过。"] },
   fun applied voluntary assessed =>
     (applied.and voluntary).and (FactStatus.all (catalogueTests.expected.map assessed))⟩

theorem publication_iff (t : Criterion → FactStatus) :
    publication.expected t = .established ↔
      t .suitable = .established ∧ t .safe = .established ∧ t .reliable = .established := by
  simp [publication, publicationTests, FactStatus.all_eq_established_iff]

theorem catalogue_iff (a v : FactStatus) (t : Criterion → FactStatus) :
    catalogue.expected a v t = .established ↔
      (a = .established ∧ v = .established) ∧ t .advanced = .established ∧
      t .suitable = .established ∧ t .safe = .established ∧ t .reliable = .established := by
  simp [catalogue, catalogueTests, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff]

/-- 合成对照仅令两次评定的共同指标相同，不推定两份证据通用。 -/
theorem advanced_matters (x : FactStatus) :
    let t : Criterion → FactStatus := fun c => if c = .advanced then x else .established
    publication.expected t = .established ∧
    catalogue.expected .established .established t = x := by
  cases x <;> decide

theorem involuntary_application (t : Criterion → FactStatus) :
    catalogue.expected .established .negated t = .negated := by rfl

/-- 按危险部位及作业现场分别核对。每个位置均可选择装置或标志。 -/
@[legal_model, legal_non_action] inductive Place where
  | hazard | site
  deriving DecidableEq, Repr

@[legal_model] def places : LegalModel (List Place) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 20, "2"⟩,
        "在有危险的部位和作业现场设置防护装置或者警示标志。"⟩
     methods := [.literal]
     conclusion := "两处均须检查。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.hazard, .site]⟩

@[legal_model] def placesMapping : LegalModel.EnumerationMapping places :=
  { entries := [("有危险的部位", [.hazard]), ("作业现场", [.site])] }

@[legal_model] def operation : LegalModel (FactStatus → (Place → FactStatus) → (Place → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 20, "2"⟩,
        "农业机械使用者作业时，应当按照安全操作规程操作农业机械，在有危险的部位和作业现场设置防护装置或者警示标志。"⟩
     methods := [.literal]
     conclusion := "遵守规程与防护并行。按位置检查装置或警示，允许不同位置采用不同措施。"
     scopeNote := "限农业机械使用者正在作业。危险部位逐处代入，不以一处结果代表其余部位。"
     externalFacts := ["操作是否符合规程，所查危险部位和现场各自有无防护装置、警示标志。"] },
   fun follows guard sign =>
     follows.and (FactStatus.all (places.expected.map fun p => (guard p).or (sign p)))⟩

@[legal_auxiliary "三值析取的通用化简引理"]
private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem operation_iff (f : FactStatus) (g s : Place → FactStatus) :
    operation.expected f g s = .established ↔ f = .established ∧
      (g .hazard = .established ∨ s .hazard = .established) ∧
      (g .site = .established ∨ s .site = .established) := by
  simp [operation, places, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, either_yes]

theorem site_sign_decisive (x : FactStatus) :
    operation.expected .established
      (fun p => if p = .hazard then .established else .negated)
      (fun p => if p = .site then x else .negated) = x := by
  cases x <;> decide

/-- 提供服务的农民与农业机械作业组织，不能把作业组织等同于受服务的生产经营组织。 -/
@[legal_model, legal_non_action] inductive Provider where
  | farmer | operator
  deriving DecidableEq, Repr

@[legal_model] def providers : LegalModel (List Provider) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 21, "1"⟩,
        "农民、农业机械作业组织可以按照双方自愿、平等协商的原则，为本地或者外地的农民和农业生产经营组织提供各项有偿农业机械作业服务。"⟩
     methods := [.literal]
     conclusion := "按提供方核对两种身份。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.farmer, .operator]⟩

@[legal_model] def providersMapping : LegalModel.EnumerationMapping providers :=
  { entries := [("农民", [.farmer]), ("农业机械作业组织", [.operator])] }

@[legal_model] def clients : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 21, "1"⟩,
        "农民、农业机械作业组织可以按照双方自愿、平等协商的原则，为本地或者外地的农民和农业生产经营组织提供各项有偿农业机械作业服务。"⟩
     methods := [.literal]
     conclusion := "本地、外地均适用，受服务者另核身份。"
     scopeNote := "仅列本句明示范围，事实认定另核。" },
   [.farmer, .enterprise]⟩

@[legal_model] def clientsMapping : LegalModel.EnumerationMapping clients :=
  { entries := [("农民", [.farmer]), ("农业生产经营组织", [.enterprise])] }

@[legal_model] def service : LegalModel ((Provider → FactStatus) → (Recipient → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 21, "1"⟩,
        "农民、农业机械作业组织可以按照双方自愿、平等协商的原则，为本地或者外地的农民和农业生产经营组织提供各项有偿农业机械作业服务。"⟩
     methods := [.literal]
     conclusion := "双方身份各至少确认一类，才核对双方自愿和平等协商。"
     scopeNote := "只查有偿作业服务首句，身份未匹配时未决，作业质量标准另核。"
     externalFacts := ["双方各自身份、是否双方自愿、是否平等协商。"] },
   fun provider client willing equal =>
     if providers.expected.any (fun p => provider p == .established) then
       if clients.expected.any (fun r => client r == .established) then willing.and equal
       else .undetermined
     else .undetermined⟩

theorem service_iff (p : Provider → FactStatus) (c : Recipient → FactStatus) (w e : FactStatus) :
    service.expected p c w e = .established ↔
      (p .farmer = .established ∨ p .operator = .established) ∧
      (c .farmer = .established ∨ c .enterprise = .established) ∧
      w = .established ∧ e = .established := by
  simp [service, providers, clients, guard_yes, FactStatus.and_eq_established_iff]

theorem unmatched_service (p : Provider → FactStatus) (c : Recipient → FactStatus)
    (w e : FactStatus) :
    service.expected (fun _ => .negated) c w e = .undetermined ∧
    service.expected p (fun _ => .negated) w e = .undetermined := by
  simp [service, clients, providers]

@[legal_model] def recourse : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 14, "1"⟩,
        "农业机械销售者赔偿后，属于农业机械生产者的责任的，农业机械销售者有权向农业机械生产者追偿。"⟩
     methods := [.literal]
     conclusion := "销售者已经赔偿且该损失属生产者责任，才满足向生产者追偿的条件。"
     scopeNote := "限本款质量不合格损失的同一赔偿事项。仅收到使用者先赔请求不算已赔。"
     externalFacts := ["销售者实际赔偿、该项生产者责任。"] },
   fun paid liable => paid.and liable⟩

theorem recourse_iff (p l : FactStatus) :
    recourse.expected p l = .established ↔ p = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff p l

theorem before_payment (l : FactStatus) :
    recourse.expected .negated l = .negated ∧
    recourse.expected .established l = l := by cases l <;> decide

@[legal_model] def appraisalLoss : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_036", "2018-10-26", 32, "1"⟩,
        "农业机械试验鉴定机构在鉴定工作中不按照规定为农业机械生产者、销售者进行鉴定，或者伪造鉴定结果、出具虚假证明，给农业机械使用者造成损失的，依法承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "不按规定鉴定、伪造鉴定结果或出具虚假证明均须另查对使用者损失的因果关系。"
     scopeNote := "限农业机械试验鉴定机构的同一鉴定事件。损失须由所查行为造成，行为全否而致损为真时未定，不计算赔偿额。"
     externalFacts := ["不按规定为生产者或销售者鉴定、伪造结果、出具虚假证明、上述行为致使用者损失。"] },
   fun improper forged falseProof caused =>
     let act := (improper.or forged).or falseProof
     if act = .negated ∧ caused = .established then .undetermined else act.and caused⟩

theorem appraisal_iff (i f p c : FactStatus) :
    appraisalLoss.expected i f p c = .established ↔
      ((i = .established ∨ f = .established) ∨ p = .established) ∧ c = .established := by
  cases i <;> cases f <;> cases p <;> cases c <;> decide

theorem inconsistent_cause (i f p : FactStatus)
    (h : (i.or f).or p = .negated) :
    appraisalLoss.expected i f p .established = .undetermined := by
  simp [appraisalLoss, h]

theorem false_proof_alone (c : FactStatus) :
    appraisalLoss.expected .negated .negated .established c = c := by cases c <;> decide

example : service.expected (fun p => if p = .operator then .established else .negated)
    (fun r => if r = .enterprise then .established else .negated)
    .established .negated = .negated := by decide

-- 法源定位回归。防止条号或款号改变而计算结果恰好不变。
example :
    [forcedPurchase.reading.source, buyers.reading.source, recourse.reading.source,
     certificationBar.reading.source, saleBars.reading.source,
     publicationTests.reading.source, publication.reading.source,
     catalogueTests.reading.source, catalogue.reading.source,
     places.reading.source, operation.reading.source,
     providers.reading.source, clients.reading.source, service.reading.source,
     appraisalLoss.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(4, "1"), (4, "1"), (14, "1"), (15, "1"), (15, "2"),
     (16, "2"), (16, "2"), (18, "2"), (18, "2"), (20, "2"), (20, "2"),
     (21, "1"), (21, "1"), (21, "1"), (32, "1")] := by decide

end CnLaw.Semantics.Economic.AgriculturalMechanization.QualityAndUse
