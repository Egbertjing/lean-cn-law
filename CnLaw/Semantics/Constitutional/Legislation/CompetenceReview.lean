import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitutional.Legislation.Conflict
import CnLaw.Semantics.Constitutional.Legislation.LocalLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国立法法》立法权限与适用审查
2023 年第二次修正，2023-03-15 施行。依次核对第11、12条的事项限制，
第13条的公历界限，第81、82条的市级先行立法及第104、105条的适用问题。
每次只查同一具体事项。未核定事实保留第三值，各项条件不代替最终效力判断。
https://hubca.miit.gov.cn/zwgk/zcwj/flfg/art/2023/art_617433c825534c34a1104d67a6254ba2.html
-/
namespace CnLaw.Semantics.Legislation.CompetenceReview
open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Constitutional.Legislation.Editions CnLaw.Semantics.OrganizationAuthority

/-- 第五项把剥夺政治权利与限制人身自由的两类手段分开。 -/
@[legal_model] def libertyReservation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 11 "1.5"
       "（五）对公民政治权利的剥夺、限制人身自由的强制措施和处罚；"
     methods := [.literal]
     supporting := [⟨legislationFamily.source .amended2023 11 "1" "下列事项只能制定法律：",
       .relatedProvision, "第五项属于只能制定法律的事项。"⟩]
     conclusion := "限制人身自由同时修饰强制措施和处罚，政治权利剥夺独立成立。"
     scopeNote := "只核第五项，未命中仍可能属于其他保留事项。"
     externalFacts := ["剥夺公民政治权利、限制人身自由、强制措施、处罚的属性。"] },
   fun political liberty compulsory penalty =>
     political.or (liberty.and (compulsory.or penalty))⟩

theorem liberty_iff (p l c s : FactStatus) :
    libertyReservation.expected p l c s = .established ↔
      p = .established ∨ l = .established ∧ (c = .established ∨ s = .established) := by
  cases p <;> cases l <;> cases c <;> cases s <;> decide

/-- 按同一事项汇集保留与排除证据。司法制度可能与其他分类重合。 -/
@[legal_model] structure Subject where
  political : FactStatus
  liberty : FactStatus
  compulsory : FactStatus
  penalty : FactStatus
  crimeOrPunishment : FactStatus
  otherReserved : FactStatus
  judicial : FactStatus
  furtherExcluded : FactStatus

/-- 两项输出分别为命中排除条款、符合第十二条的事项及尚未立法条件。 -/
@[legal_model] def delegation : LegalModel (Subject → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 12 "1"
       "本法第十一条规定的事项尚未制定法律的，全国人民代表大会及其常务委员会有权作出决定，授权国务院可以根据实际需要，对其中的部分事项先制定行政法规，但是有关犯罪和刑罚、对公民政治权利的剥夺和限制人身自由的强制措施和处罚、司法制度等事项除外。"
     methods := [.literal, .systematic]
     supporting := [⟨libertyReservation.reading.source, .relatedProvision, "复用第五项的复合条件。"⟩,
       ⟨legislationFamily.source .amended2023 11 "1.4" "（四）犯罪和刑罚；",
         .relatedProvision, "第四项既保留又排除。"⟩]
     conclusion := "第四、五项既属保留又被排除。其余保留事项须另排除司法制度及等字覆盖事项。"
     scopeNote := "只查全国人大或其常委会授权国务院先制定行政法规的事项门槛，不推定已有决定或实际需要。"
     externalFacts := ["第四、五项以外的保留资格，司法制度及其他排除依据，是否已制定法律。"] },
   fun s enacted =>
     let barred := s.crimeOrPunishment.or
       (libertyReservation.expected s.political s.liberty s.compulsory s.penalty)
     let excluded := barred.or (s.judicial.or s.furtherExcluded)
     (excluded, ((barred.or s.otherReserved).and enacted.not).and excluded.not)⟩

theorem liberty_blocks_delegation (s : Subject) (law : FactStatus)
    (h : s.liberty = .established) (k : s.compulsory = .established ∨ s.penalty = .established) :
    delegation.expected s law = (.established, .negated) := by
  have hit := (liberty_iff s.political s.liberty s.compulsory s.penalty).2 (.inr ⟨h,k⟩)
  simp only [delegation, hit]
  cases s.crimeOrPunishment <;> cases law <;> rfl

theorem remaining_subject (j further law : FactStatus) :
    (delegation.expected ⟨.negated, .negated, .negated, .negated, .negated,
      .established, j, further⟩ law).2 = .established ↔
    j = .negated ∧ further = .negated ∧ law = .negated := by
  cases j <;> cases further <;> cases law <;> decide

/-! ## 两个期限共用同一公历轴。比较日与界日相减，负数表示在界日之前。 -/

@[legal_auxiliary "核验日期并计算有符号日差，保留历法运算失败"]
def distance (event : Ymd) (limit : Option Ymd) : Option Int :=
  if event.valid then limit.map (fun d => (event.toOrdinal : Int) - d.toOrdinal) else none

/-- 起算基准日由决定核定，以五周年对应日作比较。另有规定只解除本上限。 -/
@[legal_model] def termTest : LegalModel (Option Int → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 13 "2"
       "授权的期限不得超过五年，但是授权决定另有规定的除外。"
     methods := [.literal]
     conclusion := "超过才触及上限，恰满五年不超限；超期时须查授权决定。"
     scopeNote := "返回是否通过默认上限或适用例外，不审查替代期限本身。"
     externalFacts := ["届满日相对五年界日的日差，是否确有另行规定。"] },
   fun delta exception => match delta with
     | none => .undetermined
     | some n => if n ≤ 0 then .established else exception⟩

@[legal_model] def termDates : LegalModel (Ymd → Ymd → FactStatus → FactStatus) :=
  ⟨{ source := termTest.reading.source
     methods := [.literal]
     conclusion := "按公历加五年，目标月无对应日取月末。"
     assumptions := ["输入为不计入期间的起算基准日和届满日。"]
     scopeNote := "无效日期和倒序日期未决，同日仅检验上限，不据此认定期限有效。" },
   fun base expiry exception =>
     termTest.expected (if expiry.lt base then none else distance expiry (base.addYearsClamped? 5)) exception⟩

theorem five_year_edges (e : FactStatus) (n : Int) :
    termTest.expected (some n) e = (if n > 0 then e else .established) ∧
    termTest.expected (some (-1)) e = .established ∧
    termTest.expected (some 0) e = .established ∧ termTest.expected (some 1) e = e ∧
    termTest.expected none e = .undetermined := by
  simp only [termTest, gt_iff_lt, ← Int.not_le, ite_not]
  exact ⟨trivial,rfl,rfl,rfl,trivial⟩

theorem invalid_term (a b : Ymd) (e : FactStatus)
    (h : a.valid = false ∨ b.valid = false ∨ b.lt a = true) :
    termDates.expected a b e = .undetermined := by
  rcases h with h|h|h <;> simp [termDates, distance, Ymd.addYearsClamped?, h, termTest]

example : termDates.expected ⟨2024,2,29⟩ ⟨2029,2,28⟩ .negated = .established ∧
    termDates.expected ⟨2024,2,29⟩ ⟨2029,3,1⟩ .negated = .negated := by decide

/-- 同一报告，分别按含界日和严格早于界日计算，不替审查者选择读法。 -/
@[legal_model] def reportTest : LegalModel (Option Int → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 13 "3"
       "被授权机关应当在授权期限届满的六个月以前，向授权机关报告授权决定实施的情况，并提出是否需要制定有关法律的意见；"
     methods := [.literal]
     conclusion := "前项沿用既有含界日口径，后项检验严格在界日前的读法。"
     scopeNote := "只比较时间，不认定报告内容充分或继续授权。"
     externalFacts := ["被授权机关向授权机关报告之日相对倒推六个月界日的日差。"] },
   fun delta => match delta with
     | none => (.undetermined, .undetermined)
     | some n => (.ofBool (decide (n ≤ 0)), .ofBool (decide (n < 0)))⟩

@[legal_model] def reportDates : LegalModel (Ymd → Ymd → FactStatus × FactStatus) :=
  ⟨{ source := reportTest.reading.source
     methods := [.literal]
     conclusion := "从届满日倒推六个公历月，无对应日取月末，不足以倒推则未决。"
     scopeNote := "允许代入授权开始日检验报告窗口，不预设授权至少六个月。"
     assumptions := ["不作休假日调整。"] },
   fun expiry report => reportTest.expected (distance report (expiry.subMonthsClamped? 6))⟩

theorem report_difference (n : Int) :
    ((reportTest.expected (some n)).1 ≠ (reportTest.expected (some n)).2 ↔ n = 0) ∧
    (reportTest.expected (some n) = (.established, .established) ↔ n < 0) ∧
    (reportTest.expected (some n) = (.negated, .negated) ↔ 0 < n) := by
  by_cases hn : n < 0
  · simp [reportTest, hn, show n ≤ 0 by omega, show n ≠ 0 by omega,
      show ¬ 0 < n by omega, FactStatus.ofBool]
  · by_cases hz : n = 0
    · subst n; decide
    · simp [reportTest, hn, hz, show ¬ n ≤ 0 by omega, show 0 < n by omega, FactStatus.ofBool]

theorem missing_report_date (e r : Ymd)
    (h : r.valid = false ∨ e.subMonthsClamped? 6 = none) :
    reportDates.expected e r = (.undetermined, .undetermined) := by
  rcases h with h|h <;> simp [reportDates, distance, h, reportTest]

/-- 若开始日已越过界日，任何不早于开始日的报告均不能满足两种读法。 -/
theorem no_window (e r start limit : Ymd) (he : e.subMonthsClamped? 6 = some limit)
    (hr : r.valid = true) (late : limit.toOrdinal < start.toOrdinal)
    (afterStart : start.toOrdinal ≤ r.toOrdinal) :
    reportDates.expected e r = (.negated, .negated) := by
  have pos : 0 < (r.toOrdinal : Int) - limit.toOrdinal := by omega
  simp [reportDates, distance, he, hr, reportTest, Int.not_le.mpr pos,
    Int.not_lt.mpr (Int.le_of_lt pos), FactStatus.ofBool]

-- 界日前后各一天、闰日及短期决定的回归。
example : reportDates.expected ⟨2024,8,31⟩ ⟨2024,2,28⟩ = (.established, .established) ∧
    reportDates.expected ⟨2024,8,31⟩ ⟨2024,3,1⟩ = (.negated, .negated) ∧
    reportDates.expected ⟨2024,8,31⟩ ⟨2024,2,29⟩ = (.established, .negated) ∧
    reportDates.expected ⟨2024,8,31⟩ ⟨2024,4,30⟩ = (.negated, .negated) := by decide

/-! ## 设区的市先行立法。事项范围与立法、批准程序分别核查。 -/

@[legal_model, legal_non_action] inductive CityTopic where
  | urbanRural | ecology | heritage | grassroots
  deriving DecidableEq, Repr

@[legal_model] def listedTopics : LegalModel (List CityTopic) :=
  ⟨{ source := legislationFamily.source .amended2023 81 "1"
       "城乡建设与管理、生态文明建设、历史文化保护、基层治理"
     methods := [.literal]
     conclusion := "四类明列事项可以直接核对，等字所及另审。"
     scopeNote := "只列设区的市制定地方性法规的通常事项。" },
   [.urbanRural, .ecology, .heritage, .grassroots]⟩

@[legal_model] def topicTerms : LegalModel.EnumerationMapping listedTopics :=
  { entries := [("城乡建设与管理", [.urbanRural]), ("生态文明建设", [.ecology]),
                ("历史文化保护", [.heritage]), ("基层治理", [.grassroots])] }

/-- special 为外部核定的另法检索结果。外层缺失表示未查明，内层缺失表示查明没有另规。 -/
@[legal_model] def cityScope :
    LegalModel (List CityTopic → FactStatus → Option (Option Bool) → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 81 "1"
       "可以对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规，法律对设区的市制定地方性法规的事项另有规定的，从其规定。"
     methods := [.literal]
     conclusion := "另法优先；查明无另规时，明列命中或另经核定属于等方面才满足事项范围。"
     scopeNote := "只审设区的市人大及其常委会的事项，不代替不抵触审查和批准。"
     externalFacts := ["确认命中的类目，未列明或尚未分类部分能否纳入，另法检索及其结论。"] },
   fun hits residual special => match special with
     | none => .undetermined
     | some (some result) => .ofBool (LocalLegislation.cityMatterAllowed false (some result))
     | some none => if hits.any (listedTopics.expected.contains ·) then .established else residual⟩

theorem listed_and_override (t : CityTopic) (r : FactStatus) (b : Bool) :
    cityScope.expected [t] r (some none) = .established ∧
    cityScope.expected [t] r (some (some b)) = .ofBool b := by
  cases t <;> exact ⟨rfl,rfl⟩

theorem scope_evidence (xs : List CityTopic) (r : FactStatus) :
    cityScope.expected xs r none = .undetermined ∧
    cityScope.expected [] r (some none) = r ∧
    cityScope.expected [] r (some (some true)) = .established := by exact ⟨rfl,rfl,rfl⟩

/-- 仅问第82条第二款先行路径的事项与需要条件。 -/
@[legal_model] def firstMove :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 82 "2"
       "除本法第十一条规定的事项外，其他事项国家尚未制定法律或者行政法规的，省、自治区、直辖市和设区的市、自治州根据本地方的具体情况和实际需要，可以先制定地方性法规。"
     methods := [.systematic]
     supporting := [⟨legislationFamily.source .amended2023 82 "3"
         "设区的市、自治州根据本条第一款、第二款制定地方性法规，限于本法第八十一条第一款规定的事项。",
         .relatedProvision, "设区的市还受第八十一条事项范围限制。"⟩,
       ⟨cityScope.reading.source, .relatedProvision, "含法律另有规定分支。"⟩]
     conclusion := "已制定法律或行政法规即关闭先行路径，不等到生效；法律保留独立阻断。"
     scopeNote := "设区的市。未判断第一款实施性或地方性事务路径、启动时间和施行。"
     externalFacts := ["第81条事项结论、第11条保留、国家已制定法律、已制定行政法规、本地具体情况及实际需要。"] },
   fun scope reserved law regulation need =>
     (scope.and need).and (reserved.not.and (law.or regulation).not)⟩

theorem city_first_iff (s r l a n : FactStatus) :
    firstMove.expected s r l a n = .established ↔
    (s = .established ∧ n = .established) ∧ r = .negated ∧ l = .negated ∧ a = .negated := by
  simp only [firstMove, FactStatus.and_eq_established_iff]
  cases r <;> cases l <;> cases a <;> simp [FactStatus.not, FactStatus.or]

theorem no_city_shortcut (hits : List CityTopic) (r l a n : FactStatus)
    (special : Option (Option Bool)) :
    firstMove.expected (cityScope.expected hits r special) .established l a n = .negated := by
  simp only [firstMove]
  cases (cityScope.expected hits r special).and n <;> rfl

/-! ## 对既往事实的例外与新旧规则裁决 -/

/-- 先审例外，再判断既往事实是否仍受不溯及原则约束。 -/
@[legal_model] def pastBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 104 "1"
       "法律、行政法规、地方性法规、自治条例和单行条例、规章不溯及既往，但为了更好地保护公民、法人和其他组织的权利和利益而作的特别规定除外。"
     methods := [.literal]
     conclusion := "仅对既往事实检查障碍。保护目的与特别规定缺一不能排除原则。"
     scopeNote := "限本条所列规范。障碍不成立不等于当然溯及。"
     externalFacts := ["是否既往事实、是否特别规定、是否为更好保护所列主体权益而作。"] },
   fun past special protective =>
     let exception := match special, protective with
       | .undetermined, p | p, .undetermined => FactStatus.undetermined.and p
       | s, p => FactStatus.ofBool (art104PastFacts (s == FactStatus.established) (p == FactStatus.established))
     past.and exception.not⟩

theorem past_bar_iff (f s p : FactStatus) :
    pastBar.expected f s p = .established ↔
    f = .established ∧ (s = .negated ∨ p = .negated) := by
  cases f <;> cases s <;> cases p <;> decide

theorem incomplete_exception (f : FactStatus) :
    pastBar.expected f .established .undetermined = f.and .undetermined ∧
    pastBar.expected f .undetermined .established = f.and .undetermined := by
  cases f <;> decide

/-- 外层未知与已查明无优先关系分开；无法确定适用本身是待举证的法定要件。 -/
@[legal_model] structure Dispute where
  priorities : Option Preference
  sameMatter : FactStatus
  inconsistent : FactStatus
  cannotDetermine : FactStatus

@[legal_model] def trigger (d : Dispute) : FactStatus :=
  let opposed := match d.priorities with
    | none => FactStatus.undetermined
    | some ⟨some s, some n⟩ => FactStatus.ofBool (s != n)
    | some _ => FactStatus.negated
  ((opposed.and d.sameMatter).and d.inconsistent).and d.cannotDetermine

@[legal_model] def lawDecider : LegalModel (List OrgId) :=
  ⟨{ source := legislationFamily.source .amended2023 105 "1" "全国人民代表大会常务委员会"
     methods := [.literal]
     conclusion := "本款的裁决机关为全国人民代表大会常务委员会。"
     scopeNote := "只标识机关，是否达到裁决条件另核。" },
   [npcscOrgId]⟩

@[legal_model] def lawTerms : LegalModel.EnumerationMapping lawDecider :=
  { entries := [("全国人民代表大会常务委员会", [npcscOrgId])] }

@[legal_model, legal_organization_use] def lawRefs : OrganizationReferences lawTerms :=
  ⟨fun id => some (.organization id)⟩

@[legal_model] def regulationDecider : LegalModel (List OrgId) :=
  ⟨{ source := legislationFamily.source .amended2023 105 "2" "国务院"
     methods := [.literal]
     conclusion := "本款的裁决机关为国务院。"
     scopeNote := "只标识机关，是否达到裁决条件另核。" },
   [stateCouncilOrgId]⟩

@[legal_model] def regulationTerms : LegalModel.EnumerationMapping regulationDecider :=
  { entries := [("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def regulationRefs : OrganizationReferences regulationTerms :=
  ⟨fun id => some (.organization id)⟩

/-- 第一分量为裁决条件，第二分量列出该路径的法定机关，仅在条件成立时转送。 -/
@[legal_model] def lawRoute : LegalModel (Dispute → FactStatus × List OrgId) :=
  ⟨{ source := legislationFamily.source .amended2023 105 "1"
       "法律之间对同一事项的新的一般规定与旧的特别规定不一致，不能确定如何适用时，由全国人民代表大会常务委员会裁决。"
     methods := [.literal]
     conclusion := "新旧与特别一般方向相反，且同一事项、不一致、无法确定适用均成立，才转全国人大常委会。"
     scopeNote := "限两部法律，不额外要求同一机关制定。"
     externalFacts := ["新旧与特别一般的方向、同一事项、不一致、无法确定适用。"] },
   fun d => (trigger d, lawDecider.expected)⟩

@[legal_model] def regulationRoute : LegalModel (Dispute → FactStatus × List OrgId) :=
  ⟨{ source := legislationFamily.source .amended2023 105 "2"
       "行政法规之间对同一事项的新的一般规定与旧的特别规定不一致，不能确定如何适用时，由国务院裁决。"
     methods := [.literal]
     conclusion := "相同冲突要件在行政法规之间指向国务院。"
     scopeNote := "只审两部行政法规，不裁判哪条应适用。"
     externalFacts := ["新旧与特别一般的方向、同一事项、不一致、无法确定适用。"] },
   fun d => (trigger d, regulationDecider.expected)⟩

theorem referral_iff (d : Dispute) :
    (lawRoute.expected d = (.established, [npcscOrgId]) ∧
     regulationRoute.expected d = (.established, [stateCouncilOrgId])) ↔
    (d.priorities = some ⟨some .left, some .right⟩ ∨
     d.priorities = some ⟨some .right, some .left⟩) ∧
    d.sameMatter = .established ∧ d.inconsistent = .established ∧ d.cannotDetermine = .established := by
  rcases d with ⟨_|⟨_|s, _|n⟩,m,i,u⟩ <;>
    simp [lawRoute, regulationRoute, trigger, FactStatus.and_eq_established_iff,
      lawDecider, regulationDecider, and_assoc]
  cases s <;> cases n <;> simp [FactStatus.ofBool] <;> intros <;> rfl

theorem missing_priority (m i u : FactStatus) :
    (lawRoute.expected ⟨none,m,i,u⟩).1 ≠ .established ∧
    (regulationRoute.expected ⟨none,m,i,u⟩).1 ≠ .established := by
  cases m <;> cases i <;> cases u <;> decide

example : regulationRoute.expected ⟨some ⟨some .right, some .left⟩,
    .established, .established, .undetermined⟩ = (.undetermined, [stateCouncilOrgId]) := by decide

-- 原文来自不同款项，即使计算结果相同也不得交换法源。
example :
    [libertyReservation.provision, delegation.provision, termDates.provision, reportDates.provision,
     listedTopics.provision, cityScope.provision, firstMove.provision, pastBar.provision,
     lawDecider.provision, regulationDecider.provision, lawRoute.provision, regulationRoute.provision].map
       (fun p => (p.article, p.paragraph)) =
    [(11,"1.5"), (12,"1"), (13,"2"), (13,"3"), (81,"1"), (81,"1"), (82,"2"), (104,"1"),
     (105,"1"), (105,"2"), (105,"1"), (105,"2")] := by decide

example :
    (libertyReservation.supporting ++ delegation.supporting ++ firstMove.supporting).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(11,"1"), (11,"1.5"), (11,"1.4"), (82,"3"), (81,"1")] := by decide

example : lawRefs.referent npcscOrgId = some (.organization npcscOrgId) ∧
    regulationRefs.referent stateCouncilOrgId = some (.organization stateCouncilOrgId) :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.Legislation.CompetenceReview
