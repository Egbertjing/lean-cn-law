import CnLaw.Semantics.Economic.Tourism.ScenicEntry
import CnLaw.Semantics.Economic.Tourism.PackageTourContract

/-!
# 《中华人民共和国旅游法》包价旅游的订约、履行与求偿
2018-10-26 第二次修正并施行。复用 ScenicEntry 的版别及 PackageTourContract 的期间判断。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html
第35、58、63、69至71条。按第111条核实角色及包价合同关系后逐笔判断。
主体、归因或材料互相冲突时，对应事实传未定。否定仅针对所查要件。
日期沿用既有模型的已核公历日序（从1起），不接收年月日编码。金额单位为分。
-/
namespace CnLaw.Semantics.Tourism.ContractPerformance
open CnLaw CnLaw.Organization CnLaw.Semantics.PackageTourContract

/-! ## 低价招徕及与该违法行为有关的请求 -/

/-- 后两项分别是经购物、经另行付费项目取得不正当利益的事实。 -/
@[legal_model] def lowPrice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 35 "1"
       "旅行社不得以不合理的低价组织旅游活动，诱骗旅游者，并通过安排购物或者另行付费旅游项目获取回扣等不正当利益。"
     methods := [.literal]
     conclusion := "不合理低价组织、诱骗、经至少一种所列途径获不正当利益须并存。"
     scopeNote := "限旅行社同次组织行为。不以低于成本直接认定违法。"
     externalFacts := ["低价的不合理性、诱骗及两种获利因果关系。"] },
   fun low lure goods project => low.and (lure.and (goods.or project))⟩

theorem low_price_iff (l i g p : FactStatus) :
    lowPrice.expected l i g p = .established ↔
      l = .established ∧ i = .established ∧ (g = .established ∨ p = .established) := by
  simp only [lowPrice, FactStatus.and_eq_established_iff]
  cases g <;> cases p <;> simp [FactStatus.or]

/-- 针对所请求的商品或项目分别核实关联。第二款违法可独立触发，不要求兼有低价。 -/
@[legal_model] def requestGround : LegalModel (FactStatus → FactStatus → FactStatus → Option Bool) :=
  ⟨{ source := ScenicEntry.family.source .v2018 35 "3"
       "发生违反前两款规定情形的，旅游者有权在旅游行程结束后三十日内，要求旅行社为其办理退货并先行垫付退货货款，或者退还另行付费旅游项目的费用。"
     supporting := [⟨lowPrice.reading.source, .relatedProvision, "第一款违法。"⟩,
       ⟨ScenicEntry.family.source .v2018 35 "2"
         "旅行社组织、接待旅游者，不得指定具体购物场所，不得安排另行付费旅游项目。但是，经双方协商一致或者旅游者要求，且不影响其他旅游者行程安排的除外。",
        .relatedProvision, "另核指定购物或另行付费及其例外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第一款违法与请求有关，或已有相关第二款违法，即具备请求的违法前提。"
     scopeNote := "仅向既有退货退费期间模型提供前提。未核定关联不能径作有关。"
     externalFacts := ["第一款判定、与本请求的关联、已计及例外的相关第二款违法。"] },
   fun first linked second => match (first.and linked).or second with
     | .established => some true
     | .negated => some false
     | .undetermined => none⟩

theorem independent_grounds (a b : FactStatus) :
    requestGround.expected a b .established = some true ∧
    requestGround.expected .established .undetermined .negated = none ∧
    requestGround.expected a .negated .negated = some false := by
  cases a <;> cases b <;> decide

/-- 无顺延且末日未过截止时刻。以行程结束日的次日为第1日。 -/
theorem linked_request_window (s : RemedySubject) (d : Nat) (hd : 0 < d) (second : FactStatus) :
    let v := requestGround.expected (lowPrice.expected .established .established
      .established .undetermined) .established second
    shoppingRemedy s v (some ⟨d, d+29, d+30, none⟩) = .applies (remedyFor s) ∧
    shoppingRemedy s v (some ⟨d, d+30, d+30, some false⟩) = .applies (remedyFor s) ∧
    shoppingRemedy s v (some ⟨d, d+31, d+30, none⟩) = .outside := by
  have h : requestGround.expected (lowPrice.expected .established .established
      .established .undetermined) .established second = some true := by cases second <;> rfl
  simp only [h]
  exact ⟨shopping_before_last_day s _ hd (by simp) (by simp) (by simp),
    shopping_last_day s d (d+30) (some false) hd (by omega),
    shopping_after_last_day s _ hd (by simp) (by simp)⟩

/-! ## 合同应载事项及订约时详细说明的范围 -/

/-- 按印刷项号排列，每项以完整内容为核定单位。 -/
@[legal_model, legal_non_action] inductive Term where
  | parties | itinerary | minimum | services | activities | freeTime | payment | remedies | other
  deriving DecidableEq

@[legal_model] def terms : LegalModel (List Term) :=
  ⟨{ source := ScenicEntry.family.source .v2018 58 "1" "包价旅游合同应当采用书面形式，包括下列内容："
     supporting := [
       ⟨ScenicEntry.family.source .v2018 58 "1.1" "（一）旅行社、旅游者的基本信息；", .relatedProvision, "第1项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.2" "（二）旅游行程安排；", .relatedProvision, "第2项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.3" "（三）旅游团成团的最低人数；", .relatedProvision, "第3项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.4" "（四）交通、住宿、餐饮等旅游服务安排和标准；", .relatedProvision, "第4项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.5" "（五）游览、娱乐等项目的具体内容和时间；", .relatedProvision, "第5项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.6" "（六）自由活动时间安排；", .relatedProvision, "第6项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.7" "（七）旅游费用及其交纳的期限和方式；", .relatedProvision, "第7项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.8" "（八）违约责任和解决纠纷的方式；", .relatedProvision, "第8项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.9" "（九）法律、法规规定和双方约定的其他事项。", .relatedProvision, "第9项。"⟩]
     methods := [.literal]
     conclusion := "按原序核对九类内容，开放事项随适用规范和约定确定。"
     scopeNote := "限包价旅游合同，不判断欠缺的效力。" },
   [.parties, .itinerary, .minimum, .services, .activities, .freeTime, .payment, .remedies, .other]⟩

@[legal_model] def termMap : LegalModel.EnumerationMapping terms where
  entries := [
    ("旅行社、旅游者的基本信息", [.parties]),
    ("旅游行程安排", [.itinerary]),
    ("旅游团成团的最低人数", [.minimum]),
    ("交通、住宿、餐饮等旅游服务安排和标准", [.services]),
    ("游览、娱乐等项目的具体内容和时间", [.activities]),
    ("自由活动时间安排", [.freeTime]),
    ("旅游费用及其交纳的期限和方式", [.payment]),
    ("违约责任和解决纠纷的方式", [.remedies]),
    ("法律、法规规定和双方约定的其他事项", [.other])]

@[legal_model] def document : LegalModel (FactStatus → (Term → FactStatus) → FactStatus) :=
  ⟨{ source := terms.reading.source
     supporting := terms.reading.supporting
     methods := [.literal]
     conclusion := "书面形式与各项内容均满足才通过。"
     scopeNote := "第九项经核实无其他应载事项时视为满足。"
     externalFacts := ["书面形式及逐项完整性。"] },
   fun written present => written.and (FactStatus.all (terms.expected.map present))⟩

@[legal_model] def explanation : LegalModel ((Term → FactStatus) → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 58 "2" "订立包价旅游合同时，旅行社应当向旅游者详细说明前款第二项至第八项所载内容。"
     supporting := [⟨terms.reading.source, .relatedProvision, "依前款项序确定范围。"⟩] ++
       terms.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "从第二项起连续取七项，包含第八项。"
     scopeNote := "只核订约时旅行社向旅游者详细说明的特定义务。"
     externalFacts := ["逐项说明是否达到详细程度。"] },
   fun explained => FactStatus.all (((terms.expected.drop 1).take 7).map explained)⟩

theorem written_complete_iff (w : FactStatus) (f : Term → FactStatus) :
    document.expected w f = .established ↔ w = .established ∧ ∀ t, f t = .established := by
  simp only [document, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
    List.forall_mem_map]
  exact and_congr_right fun _ => ⟨fun h t => h t (by cases t <;> decide), fun h t _ => h t⟩

theorem explanation_iff (f : Term → FactStatus) :
    explanation.expected f = .established ↔
      ∀ t, t ≠ .parties → t ≠ .other → f t = .established := by
  simp only [explanation, FactStatus.all_eq_established_iff, List.forall_mem_map]
  constructor
  · intro h t hp ho
    apply h
    cases t <;> first | contradiction | decide
  · intro h t ht
    apply h t <;> intro he <;> subst t <;> revert ht <;> decide

example : let f : Term → FactStatus := fun t => if t = .other then .undetermined else .established
          document.expected .established f = .undetermined ∧
          explanation.expected f = .established := by decide

/-! ## 不成团时分别审查解除通知和委托可能性 -/

/-- 同一不能成团事实下并排比较两个方案，不表示已同时解除和委托。 -/
@[legal_model] def alternatives : LegalModel (Option Bool → Option TripKind → Nat →
    Option Notice → Option DelegationConsent → Result Bool × Result Delegation) :=
  ⟨{ source := ScenicEntry.family.source .v2018 63 "1" "旅行社招徕旅游者组团旅游，因未达到约定人数不能出团的，组团社可以解除合同。但是，境内旅游应当至少提前七日通知旅游者，出境旅游应当至少提前三十日通知旅游者。"
     supporting := [⟨ScenicEntry.family.source .v2018 63 "2" "因未达到约定人数不能出团的，组团社经征得旅游者书面同意，可以委托其他旅行社履行合同。组团社对旅游者承担责任，受委托的旅行社对组团社承担责任。旅游者不同意的，可以解除合同。",
       .relatedProvision, "另查委托及不同意时的解除选择。"⟩]
     methods := [.literal, .systematic]
     conclusion := "至少包括本数。通知及时与否不代替书面同意。"
     scopeNote := "限旅行社招徕组团，首项仅核组团社解除通知，不判断解除效力。"
     externalFacts := ["因未达约定人数不能出团、行程类别、出发与有效通知日序、同意形式。"] },
   fun short kind departure notice consent =>
     (shortfallNotice short kind departure notice, shortfallDelegation short consent)⟩

/-- 固定法定日数，防止阈值函数与测试一起漂移。 -/
theorem notice_days (d : Nat) (hd : 0 < d) (c : Option DelegationConsent) :
    let ok := fun k n => (alternatives.expected (some true) (some k) (d+n)
      (some (.given d)) c).1 = .applies true
    ¬ ok .domestic 6 ∧ ok .domestic 7 ∧ ok .domestic 8 ∧
    ¬ ok .outbound 29 ∧ ok .outbound 30 ∧ ok .outbound 31 := by
  have step (k : TripKind) (n : Nat) := notice_timely_iff k (d+n) d (by omega) (by omega)
  simp only [alternatives, step, noticeDays]
  omega

theorem consent_routes (k : Option TripKind) (d : Nat) (n : Option Notice) :
    let route := fun c => (alternatives.expected (some true) k d n c).2
    route (some .written) = .applies (.allowed [.organizerToTourist, .delegateToOrganizer]) ∧
    route (some .oralOnly) = .applies .writtenConsentMissing ∧
    route (some .disagrees) = .applies .touristMayCancel ∧ route none = .pending := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 委托接待的书面合同、副本和付款 -/

/-- 已实际委托接待业务。逐项核查本款列举的手续和给付，未满足适用前提时不推出免责。 -/
@[legal_model] structure Reception where
  consent : FactStatus
  qualified : FactStatus
  writtenMandate : FactStatus
  rightsAndDuties : FactStatus
  copyDelivered : FactStatus
  paid : Option Nat
  cost : Option Nat

@[legal_model] def reception : LegalModel (Reception → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 69 "2" "经旅游者同意，旅行社将包价旅游合同中的接待业务委托给其他具有相应资质的地接社履行的，应当与地接社订立书面委托合同，约定双方的权利和义务，向地接社提供与旅游者订立的包价旅游合同的副本，并向地接社支付不低于接待和服务成本的费用。"
     methods := [.literal]
     conclusion := "经同意并具备相应资质时，委托合同须书面且约定权利义务，另须交副本和足额付款。"
     scopeNote := "只核旅行社对地接社的手续及给付。不套用不能成团时的书面同意要求。"
     externalFacts := ["旅游者同意、地接社资质、合同及副本事实、实付额与接待和服务成本（分）。"] },
   fun r => match r.consent, r.qualified with
     | .established, .established =>
       let enough := match r.paid, r.cost with
         | some p, some c => FactStatus.ofBool (decide (c ≤ p))
         | _, _ => .undetermined
       FactStatus.all [r.writtenMandate, r.rightsAndDuties, r.copyDelivered, enough]
     | _, _ => .undetermined⟩

theorem reception_iff (r : Reception) :
    reception.expected r = .established ↔
      r.consent = .established ∧ r.qualified = .established ∧
      r.writtenMandate = .established ∧ r.rightsAndDuties = .established ∧
      r.copyDelivered = .established ∧ ∃ p c, r.paid = some p ∧ r.cost = some c ∧ c ≤ p := by
  rcases r with ⟨a,b,w,t,f,p,c⟩
  cases a <;> cases b <;> simp [reception, FactStatus.all, FactStatus.and_eq_established_iff]
  cases p <;> cases c <;> simp [FactStatus.ofBool]
  split <;> simp_all

theorem reception_floor (n : Nat) :
    let check := fun p c => reception.expected
      ⟨.established, .established, .established, .established, .established, p, c⟩
    check (some n) (some (n+1)) = .negated ∧ check (some n) (some n) = .established ∧
    check (some (n+1)) (some n) = .established ∧
    check none (some n) = .undetermined ∧ check (some n) none = .undetermined ∧
    check none none = .undetermined := by
  simp [reception, FactStatus.all, FactStatus.established_and, FactStatus.and_established, Nat.not_succ_le_self, FactStatus.ofBool]

theorem reception_scope (r : Reception) (h : r.consent ≠ .established ∨ r.qualified ≠ .established) :
    reception.expected r = .undetermined := by
  simp only [reception]
  split <;> simp_all

/-! ## 自行活动、违约与人身或财产损害分开核查 -/

/-- 同一损害。自身原因指第2款排除事由，不把旅游者有过失直接等同于该事由。 -/
@[legal_model] def selfActivity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 70 "3" "在旅游者自行安排活动期间，旅行社未尽到安全提示、救助义务的，应当对旅游者的人身损害、财产损失承担相应责任。"
     supporting := [⟨ScenicEntry.family.source .v2018 70 "2" "由于旅游者自身原因导致包价旅游合同不能履行或者不能按照约定履行，或者造成旅游者人身损害、财产损失的，旅行社不承担责任。",
       .relatedProvision, "核对同一损害的自身原因抗辩。"⟩]
     methods := [.literal, .systematic]
     conclusion := "自行活动期间有相关损害且未尽义务时，另核自身原因。两项依据并存不直接裁定。"
     scopeNote := "仅查相应责任，否定表示本款积极要件不齐，不推断一般免责或赔偿比例。"
     externalFacts := ["自行安排活动期间、未尽安全提示或救助义务的综合认定、相关人身或财产损害、自身原因。"] },
   fun during failure harm own =>
     let basis := during.and (failure.and harm)
     match own, basis with
     | .negated, _ => basis
     | _, .negated => .negated
     | _, _ => .undetermined⟩

theorem activity_liability_iff (d f h o : FactStatus) :
    selfActivity.expected d f h o = .established ↔
    d = .established ∧ f = .established ∧ h = .established ∧ o = .negated := by
  cases d <;> cases f <;> cases h <;> cases o <;> decide

theorem competing_causes (own : FactStatus) (h : own ≠ .negated) :
    selfActivity.expected .established .established .established own = .undetermined := by
  cases own <;> first | contradiction | rfl

/-- 输入分别为地接社原因致违约、履行辅助人原因致违约、组团社已就此承担责任。
第二项只核本款追偿条件。 -/
@[legal_model] def breach : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 71 "1" "由于地接社、履行辅助人的原因导致违约的，由组团社承担责任；组团社承担责任后可以向地接社、履行辅助人追偿。"
     methods := [.literal]
     conclusion := "任一所列原因致违约，组团社承担责任。其后方核对致责方的追偿。"
     scopeNote := "只查违约及其追偿，不据此给出损害赔偿对象的选择权。"
     externalFacts := ["各主体原因致违约的归因、组团社已承担该责任。"] },
   fun localCause assistant borne =>
     let basis := localCause.or assistant
     (basis, basis.and borne)⟩

theorem breach_recourse (l a b : FactStatus) :
    (breach.expected l a b).2 = .established ↔
      (l = .established ∨ a = .established) ∧ b = .established := by
  simp only [breach, FactStatus.and_eq_established_iff]
  cases l <;> cases a <;> simp [FactStatus.or]

/-- 对同一项人身损害或财产损失。选择权指致害地接社或辅助人与组团社之间的选择。
公共交通一栏单列经营者赔偿及旅行社协助索赔的触发事实，不分配最终责任。 -/
@[legal_model] structure Claims where
  choice : FactStatus
  recourse : FactStatus
  carrierAndAssistance : FactStatus
  deriving DecidableEq

@[legal_model] def injury : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus → Claims) :=
  ⟨{ source := ScenicEntry.family.source .v2018 71 "2" "由于地接社、履行辅助人的原因造成旅游者人身损害、财产损失的，旅游者可以要求地接社、履行辅助人承担赔偿责任，也可以要求组团社承担赔偿责任；组团社承担责任后可以向地接社、履行辅助人追偿。但是，由于公共交通经营者的原因造成旅游者人身损害、财产损失的，由公共交通经营者依法承担赔偿责任，旅行社应当协助旅游者向公共交通经营者索赔。"
     supporting := [⟨ScenicEntry.family.source .v2018 70 "2" "由于旅游者自身原因导致包价旅游合同不能履行或者不能按照约定履行，或者造成旅游者人身损害、财产损失的，旅行社不承担责任。",
       .relatedProvision, "同一损害有自身原因争议时不径定旅行社责任。"⟩]
     methods := [.literal, .systematic]
     conclusion := "非公共交通的地接社或辅助人致害可择一请求，组团社承担后可追偿。公共交通致害另走经营者赔偿及旅行社协助路径。"
     scopeNote := "公共交通按特别规定归类，不重复计入一般原因。多因并存时不判最终分担。不由未触发推定免责。"
     externalFacts := ["地接社、辅助人的非公共交通致害原因，公共交通经营者致害，自身原因，组团社已承担责任。"] },
   fun localCause assistant publicCause own borne =>
     match localCause.or assistant, publicCause, own with
     | .established, .negated, .negated => ⟨.established, borne, .negated⟩
     | .negated, _, _ => ⟨.negated, .negated, publicCause⟩
     | _, _, _ => ⟨.undetermined, .undetermined, publicCause⟩⟩

theorem choice_iff (l a p o b : FactStatus) :
    (injury.expected l a p o b).choice = .established ↔
      (l = .established ∨ a = .established) ∧ p = .negated ∧ o = .negated := by
  cases b <;> cases l <;> cases a <;> cases p <;> cases o <;> decide

theorem injury_routes (b : FactStatus) :
    injury.expected .negated .established .negated .negated b = ⟨.established, b, .negated⟩ ∧
    injury.expected .negated .negated .established .negated b = ⟨.negated, .negated, .established⟩ ∧
    injury.expected .established .negated .established .negated b =
      ⟨.undetermined, .undetermined, .established⟩ ∧
    injury.expected .established .negated .negated .established b =
      ⟨.undetermined, .undetermined, .negated⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 交叉核对主引和辅引位置，防止同法相邻条款误挂。 -/
example :
    let readings := [lowPrice.reading, requestGround.reading, terms.reading, explanation.reading,
      alternatives.reading, reception.reading, selfActivity.reading, breach.reading, injury.reading]
    let key := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    readings.map (fun r => key r.source) =
      [(35,"1"), (35,"3"), (58,"1"), (58,"2"), (63,"1"), (69,"2"), (70,"3"), (71,"1"), (71,"2")] ∧
    terms.reading.supporting.map (fun e => key e.source) =
      [(58,"1.1"), (58,"1.2"), (58,"1.3"), (58,"1.4"), (58,"1.5"),
       (58,"1.6"), (58,"1.7"), (58,"1.8"), (58,"1.9")] ∧
    [requestGround.reading, alternatives.reading, selfActivity.reading, injury.reading].map
      (fun r => r.supporting.map (fun e => key e.source)) =
      [[(35,"1"), (35,"2")], [(63,"2")], [(70,"2")], [(70,"2")]] := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Tourism.ContractPerformance
