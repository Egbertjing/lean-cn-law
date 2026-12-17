import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国禁毒法》检测、社区戒毒与强制隔离戒毒决定
2007-12-29 通过，2008-06-01 施行，按全国目录施行日定位。
https://xz.spb.gov.cn/xzyzglj/c100065/c100066/202306/18b41a8d9a364a7f95e8ca43b44051d6.shtml

第32、33、35条先查检测权限、社区戒毒方案和报告义务。第38、39条
分开核对决定事由与不适用效果。第40条再查制作与送达时序。
每次核对同一人同一事项。事实冲突由核实者标为未定，不能由检测推定成瘾。
-/

namespace CnLaw.Semantics.DrugControl.Treatment
open CnLaw CnLaw.Organization

/-- 公安机关对涉嫌吸毒人员的必要检测与强制检测，批准分别来自法定两类负责人。 -/
@[legal_model] def testing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_051", "2008-06-01"⟩ 32 "1"
       "公安机关可以对涉嫌吸毒的人员进行必要的检测，被检测人员应当予以配合；对拒绝接受检测的，经县级以上人民政府公安机关或者其派出机构负责人批准，可以强制检测。"
     methods := [.literal]
     conclusion := "强制检测另须拒绝和批准。县级本级在内，其派出机构负责人批准也可。"
     scopeNote := "只查公安机关检测权限，不推定已经实施或拒绝即为吸毒。"
     externalFacts := ["涉嫌吸毒、检测必要性、拒绝、县级以上人民政府公安机关负责人及其派出机构负责人各自批准情况。"] },
   fun suspected necessary refusal principal branch =>
     let ordinary := suspected.and necessary
     (ordinary, ordinary.and (refusal.and (principal.or branch)))⟩

theorem forced_test_iff (s n r p b : FactStatus) :
    (testing.expected s n r p b).2 = .established ↔
      (s = .established ∧ n = .established) ∧ r = .established ∧
      (p = .established ∨ b = .established) := by
  simp only [testing, FactStatus.and_eq_established_iff]
  cases p <;> cases b <;> simp [FactStatus.or]

theorem approval_pending (p : FactStatus) (h : p ≠ .established) :
    testing.expected .established .established .established p .undetermined =
      (.established, .undetermined) := by
  cases p <;> first | contradiction | rfl

/-! ## 社区戒毒。方案期限按完整日历月和有无余量核对，不推算解除日。 -/

@[legal_model] def communityTerm : LegalModel (Option (Nat × Bool) → FactStatus) :=
  ⟨{ source := testing.reading.source.atPosition 33 "1" "社区戒毒的期限为三年。"
     methods := [.literal]
     conclusion := "三年是固定期限，少一个月或多出余日都不相符。"
     scopeNote := "核对拟定期限，不计算起算、中止或终止。"
     assumptions := ["一年十二个日历月。真表示另有不足整月的正余量。"]
     externalFacts := ["拟定期间的完整月数与余量，任一未核则整体未知。"] },
   fun term => match term with
    | none => .undetermined
    | some (m, extra) => .ofBool (decide (m = 36) && !extra)⟩

theorem exact_term (t : Option (Nat × Bool)) :
    (communityTerm.expected t = .established ↔ t = some (36, false)) ∧
    (communityTerm.expected t = .undetermined ↔ t = none) := by
  rcases t with _ | ⟨m, e⟩
  · decide
  cases e <;> by_cases h : m = 36 <;> simp [communityTerm, h, FactStatus.ofBool]

/-- 拟执行地是否为户籍地，或同时为本人现居住地且有固定住所。 -/
@[legal_model] def venue : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := testing.reading.source.atPosition 33 "2"
       "戒毒人员应当在户籍所在地接受社区戒毒；在户籍所在地以外的现居住地有固定住所的，可以在现居住地接受社区戒毒。"
     methods := [.literal]
     conclusion := "户籍地是通常地点，异地选择须同时满足现居住和固定住所。"
     scopeNote := "只查社区戒毒地点，不决定管辖或实际变更。"
     externalFacts := ["拟执行地与户籍地、现居住地的关系及当地固定住所。"] },
   fun home current fixed => home.or (current.and fixed)⟩

theorem plan_iff (t : Option (Nat × Bool)) (h c f : FactStatus) :
    (communityTerm.expected t).and (venue.expected h c f) = .established ↔
      t = some (36, false) ∧ (h = .established ∨ c = .established ∧ f = .established) := by
  rw [FactStatus.and_eq_established_iff, (exact_term t).1]
  cases h <;> cases c <;> cases f <;> simp [venue, FactStatus.and, FactStatus.or]

example : [some (35, false), some (36, false), some (36, true), some (37, false), none].map
    communityTerm.expected = [.negated, .established, .negated, .negated, .undetermined] := by decide

/-- 第35条第2款后段。限参与社区戒毒的工作人员，仅判断及时报告义务。 -/
@[legal_model] def report : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := testing.reading.source.atPosition 35 "2"
       "对严重违反社区戒毒协议或者在社区戒毒期间又吸食、注射毒品的，应当及时向公安机关报告。"
     methods := [.literal]
     conclusion := "严重违约或期间复吸各自足以触发报告义务。"
     scopeNote := "一般违约的批评教育另查，报告不代表已经作出强制隔离决定。"
     externalFacts := ["严重违反协议、期间再次吸食或注射毒品。"] },
   fun serious reuse => serious.or reuse⟩

theorem report_iff (s u : FactStatus) :
    report.expected s u = .established ↔ s = .established ∨ u = .established := by
  cases s <;> cases u <;> decide

/-! ## 第38条。先核对法定事由，暂不合并第39条的排除与裁量。 -/

/-- 第1款的四类决定事由，分别按各项完整条件取证。 -/
@[legal_model, legal_non_action] inductive Ground where
  | refusal | useDuring | seriousBreach | relapseAfter
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := testing.reading.source.atPosition 38 "1"
       "吸毒成瘾人员有下列情形之一的，由县级以上人民政府公安机关作出强制隔离戒毒的决定："
     methods := [.literal]
     conclusion := "四项为选择关系，县级包括在内。"
     scopeNote := "限第一款，具体决定机关另核。"
     supporting := [
       ⟨testing.reading.source.atPosition 38 "1.1" "（一）拒绝接受社区戒毒的；", .relatedProvision, "拒绝社区戒毒。"⟩,
       ⟨testing.reading.source.atPosition 38 "1.2" "（二）在社区戒毒期间吸食、注射毒品的；", .relatedProvision, "期间吸毒。"⟩,
       ⟨testing.reading.source.atPosition 38 "1.3" "（三）严重违反社区戒毒协议的；", .relatedProvision, "严重违约。"⟩,
       ⟨testing.reading.source.atPosition 38 "1.4" "（四）经社区戒毒、强制隔离戒毒后再次吸食、注射毒品的。", .relatedProvision, "戒毒后复吸，既往措施事实及其适格性另核。"⟩] },
   [.refusal, .useDuring, .seriousBreach, .relapseAfter]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds where
  entries := [("拒绝接受社区戒毒的", [.refusal]), ("在社区戒毒期间吸食、注射毒品的", [.useDuring]),
    ("严重违反社区戒毒协议的", [.seriousBreach]),
    ("经社区戒毒、强制隔离戒毒后再次吸食、注射毒品的", [.relapseAfter])]

@[legal_model] def listed : LegalModel (FactStatus → (Ground → FactStatus) → FactStatus) :=
  ⟨{ grounds.reading with
     conclusion := "成瘾与至少一项已核定事由共同构成第一款的事实基础。"
     externalFacts := ["成瘾认定和逐项核定结果，第二项不另加再次要求。"] },
   fun addicted evidence =>
     addicted.and ((grounds.expected.map evidence).foldr FactStatus.or .negated)⟩

theorem listed_iff (a : FactStatus) (e : Ground → FactStatus) :
    listed.expected a e = .established ↔ a = .established ∧ ∃ g, e g = .established := by
  have either (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [listed, grounds, FactStatus.and_eq_established_iff, either]
  intro _
  constructor
  · rintro (h | h | h | h)
    · exact ⟨.refusal, h⟩
    · exact ⟨.useDuring, h⟩
    · exact ⟨.seriousBreach, h⟩
    · exact ⟨.relapseAfter, h⟩
  · rintro ⟨g, h⟩
    cases g <;> simp [h]

/-- 第四项的对照事实。两项经历都以本次吸食、注射之前为准。 -/
@[legal_model] structure History where
  community : FactStatus
  isolation : FactStatus
  usedAgain : FactStatus

/-- 把顿号读为列举替代途径，或读为须兼有两项经历。两项均仅供复核。 -/
@[legal_model] def histories :
    LegalModel (Interpretation.Candidate History × Interpretation.Candidate History) :=
  ⟨{ source := testing.reading.source.atPosition 38 "1.4"
       "（四）经社区戒毒、强制隔离戒毒后再次吸食、注射毒品的。"
     methods := [.literal]
     conclusion := "比较任选一种与两种均须经历对第四项成立的影响，不预选读法。"
     scopeNote := "只比对成立条件。未核定时第四项证据应传未定，不由未证成推出否定。"
     externalFacts := ["两种既往经历及其后再次吸食、注射毒品的事实。"] },
   ({ id := "prior-either"
      provisionId := "cn_04_051:2008-06-01:38.1.4"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "《中华人民共和国禁毒法》第三十八条第一款第四项"
                 scopeNote := "把两种戒毒措施读作并列途径。" }
      status := .unverified
      applies := fun _ => True
      holds := fun h => (h.community.or h.isolation).and h.usedAgain = .established },
    { id := "prior-both"
      provisionId := "cn_04_051:2008-06-01:38.1.4"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "《中华人民共和国禁毒法》第三十八条第一款第四项"
                 scopeNote := "检验把两种既往经历累积要求的读法。" }
      status := .unverified
      applies := fun _ => True
      holds := fun h => (h.community.and h.isolation).and h.usedAgain = .established })⟩

/-- 仅经社区戒毒后复吸即可区分两种假设。其他项均否定时，第四项待核会传至第一款。 -/
theorem history_difference :
    Interpretation.DisagreeOn (fun h : History => h.usedAgain = .established)
      histories.expected.1.holds histories.expected.2.holds ∧
    histories.expected.1.isCurrent = false ∧ histories.expected.2.isCurrent = false ∧
    listed.expected .established (fun g =>
      if g = .relapseAfter then .undetermined else .negated) = .undetermined := by
  refine ⟨?_, rfl, rfl, rfl⟩
  exact ⟨⟨.established, .negated, .established⟩, rfl, .inl ⟨rfl, by intro h; cases h⟩⟩

/-- 对成瘾人员，严重违约在报告和决定两处具有不同作用。 -/
theorem breach_link (e : Ground → FactStatus) (h : e .seriousBreach = .established)
    (reuse : FactStatus) :
    report.expected (e .seriousBreach) reuse = .established ∧
      listed.expected .established e = .established :=
  ⟨(report_iff _ _).2 (.inl h), (listed_iff _ _).2 ⟨rfl, .seriousBreach, h⟩⟩

@[legal_model] def direct : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := testing.reading.source.atPosition 38 "2"
       "对于吸毒成瘾严重，通过社区戒毒难以戒除毒瘾的人员，公安机关可以直接作出强制隔离戒毒的决定。"
     methods := [.literal]
     conclusion := "严重成瘾且社区戒毒难以奏效时公安机关可以直接决定，无须另有第一款事由。"
     scopeNote := "限已认定成瘾人员，只查直接决定事由，尚须核对第三十九条。"
     externalFacts := ["成瘾程度严重、通过社区戒毒难以戒除毒瘾。"] },
   fun severe difficult => severe.and difficult⟩

theorem direct_without_list (s d : FactStatus) :
    listed.expected .established (fun _ => .negated) = .negated ∧
    (direct.expected s d = .established ↔ s = .established ∧ d = .established) :=
  ⟨rfl, FactStatus.and_eq_established_iff _ _⟩

/-! ## 第39条。以正在审查强制隔离戒毒的同一人为对象。 -/

@[legal_model] structure Protection where
  /-- 本人为怀孕妇女。 -/
  pregnant : FactStatus
  /-- 本人为正在哺乳自己婴儿的妇女。多名时取其中最小者核龄。 -/
  nursingOwn : FactStatus
  /-- 上述孩子已满的日历月数，未核为 none。 -/
  childMonths : Option Nat
  /-- 本人已满周岁，未核为 none。 -/
  years : Option Nat

/-- 年龄的技术比较，缺少数值不推定已满。 -/
@[legal_auxiliary "比较外部已核定的非负整数和传入上界，传播缺值"]
def below (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (decide (n < limit))

/-- 分别返回必须不适用的条件和可以不适用的年龄条件，允许二者同时成立。 -/
@[legal_model] def protection : LegalModel (Protection → FactStatus × FactStatus) :=
  ⟨{ source := testing.reading.source.atPosition 39 "1"
       "怀孕或者正在哺乳自己不满一周岁婴儿的妇女吸毒成瘾的，不适用强制隔离戒毒。不满十六周岁的未成年人吸毒成瘾的，可以不适用强制隔离戒毒。"
     methods := [.literal]
     conclusion := "怀孕独立成立。哺乳须同时是自己的孩子且未满一周岁。本人不满十六周岁只产生裁量依据。"
     scopeNote := "此处只计算保护条件，成瘾与裁量行使另核。"
     assumptions := ["不满排除本数，一周岁以满十二个日历月为界。"]
     externalFacts := ["怀孕、正在哺乳自己的孩子、该孩子月龄和本人周岁。"] },
   fun p => (p.pregnant.or (p.nursingOwn.and (below 12 p.childMonths)), below 16 p.years)⟩

/-- 已进入强制隔离戒毒审查时，第39条是否要求转入社区戒毒。
waive 仅表示在年龄条件成立时是否选择不适用，不表示一般批准。 -/
@[legal_model] def redirect : LegalModel (FactStatus → Protection → FactStatus → FactStatus) :=
  ⟨{ source := testing.reading.source.atPosition 39 "2"
       "对依照前款规定不适用强制隔离戒毒的吸毒成瘾人员，依照本法规定进行社区戒毒"
     methods := [.literal, .systematic]
     conclusion := "法定不适用，或符合年龄条件并选择不适用，均转社区戒毒。裁量不能推翻法定不适用。"
     scopeNote := "成瘾未确认或主体不符时不作判断。否定仅指未触发本款转介，不等于应予隔离。"
     supporting := [⟨protection.reading.source, .relatedProvision, "前款两种不适用效果。"⟩]
     externalFacts := ["吸毒成瘾认定和年龄裁量的行使情况。"] },
   fun addicted p waive =>
     if addicted = .established then
       let (mandatory, minor) := protection.expected p
       mandatory.or (minor.and waive)
     else .undetermined⟩

theorem outside_scope (a w : FactStatus) (p : Protection) (h : a ≠ .established) :
    redirect.expected a p w = .undetermined := by simp [redirect, h]

/-- 即便四项中有一项成立，怀孕仍排除强制隔离，且不受年龄裁量影响。 -/
theorem pregnancy_overrides (e : Ground → FactStatus) (g : Ground) (h : e g = .established)
    (p : Protection) (w : FactStatus) :
    listed.expected .established e = .established ∧
    redirect.expected .established { p with pregnant := .established } w = .established :=
  ⟨(listed_iff _ _).2 ⟨rfl, g, h⟩, rfl⟩

theorem nursing_limit (m : Nat) (age : Option Nat) :
    (protection.expected ⟨.negated, .established, some m, age⟩).1 =
      (if m ≤ 11 then .established else .negated) := by
  by_cases h : m < 12
  · rw [ite_eq_left (by omega)]
    simp [protection, below, h, FactStatus.ofBool, FactStatus.or, FactStatus.and]
  · rw [ite_eq_right (by omega)]
    simp [protection, below, h, FactStatus.ofBool, FactStatus.or, FactStatus.and]

theorem discretion_limit (y : Nat) (w : FactStatus) :
    redirect.expected .established ⟨.negated, .negated, none, some y⟩ w =
      (if y ≤ 15 then w else .negated) := by
  by_cases h : y < 16
  · rw [ite_eq_left (by omega)]
    cases w <;> simp [redirect, protection, below, h, FactStatus.ofBool, FactStatus.or, FactStatus.and]
  · rw [ite_eq_right (by omega)]
    cases w <;> simp [redirect, protection, below, h, FactStatus.ofBool, FactStatus.or, FactStatus.and]

theorem unknown_ages (age : Option Nat) (m : Option Nat) :
    redirect.expected .established ⟨.negated, .established, none, age⟩ .negated = .undetermined ∧
    redirect.expected .established ⟨.negated, .negated, m, none⟩ .established = .undetermined := by
  change FactStatus.undetermined.or ((below 16 age).and .negated) = .undetermined ∧ _
  cases below 16 age <;> exact ⟨rfl, rfl⟩

example :
    let p : Protection := ⟨.negated, .established, some 12, some 15⟩
    redirect.expected .established p .undetermined = .undetermined ∧
    redirect.expected .established p .negated = .negated ∧
    redirect.expected .established p .established = .established ∧
    redirect.expected .established { p with childMonths := some 11 } .negated = .established ∧
    redirect.expected .established { p with years := some 16 } .established = .negated := by decide

/-! ## 第40条第1款。仅核文书制作与向本人送达的先后要求。 -/

/-- 输入决定书制作事实和从向本人送达至执行的有符号时间差，正值表示先送达。
未核定先后或记录冲突时不传时间差。 -/
@[legal_model] def service : LegalModel (FactStatus → Option Int → FactStatus) :=
  ⟨{ source := testing.reading.source.atPosition 40 "1"
       "公安机关对吸毒成瘾人员决定予以强制隔离戒毒的，应当制作强制隔离戒毒决定书，在执行强制隔离戒毒前送达被决定人"
     methods := [.literal]
     conclusion := "须制作决定书并在执行之前送达本人，同时送达不满足先后要求。"
     scopeNote := "限已作出强制隔离戒毒决定的公安机关。未制作却有送达记录时两者冲突。另行通知不在此判断内。"
     assumptions := ["以同一精度的时间单位比较，零表示确证同时，精度不足记为未知。"]
     externalFacts := ["制作事实、执行时点减本人受送达时点。"] },
   fun made delta => match made, delta with
    | .established, some d => .ofBool (decide (0 < d))
    | .negated, none => .negated
    | _, _ => .undetermined⟩

theorem before_execution (a : FactStatus) (d : Int) :
    service.expected a (some d) = .established ↔ a = .established ∧ 1 ≤ d := by
  cases a <;> by_cases h : 0 < d <;> simp [service, h, FactStatus.ofBool] <;> omega

theorem service_evidence (a : FactStatus) (d : Int) :
    (service.expected a none = .undetermined ↔ a ≠ .negated) ∧
    service.expected .negated (some d) = .undetermined := by
  cases a <;> exact ⟨by decide, rfl⟩

-- 防止相同版别内错引相邻条款，特别是将四项事由误挂到其他条款。
example :
    ([testing.provision, communityTerm.provision, venue.provision, report.provision,
      grounds.provision, direct.provision, protection.provision, redirect.provision,
      service.provision, histories.provision] ++ grounds.supporting.map (·.provision)).map
        (fun p => (p.article, p.paragraph)) =
      [(32, "1"), (33, "1"), (33, "2"), (35, "2"), (38, "1"), (38, "2"),
       (39, "1"), (39, "2"), (40, "1"), (38, "1.4"), (38, "1.1"), (38, "1.2"), (38, "1.3"), (38, "1.4")] := by
  decide

end CnLaw.Semantics.DrugControl.Treatment
