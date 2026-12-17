import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国民办教育促进法》正式设立、决策和资产使用
2018-12-29 修正文本第17至19、21、22、36至38条节选。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620261.html
校长聘解另据实施条例第26条第2款（2021-09-01 起）。
https://app.www.gov.cn/govdata/gov/202105/14/471349/article.html

按同一申请、名册、议案或资产分别核查。事实冲突按待核输入。
以下各项只核指定要件，不作整体批准、决议效力或处罚判断。
-/

namespace CnLaw.Semantics.PrivateEducation.Operation
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold

@[legal_auxiliary "三值判断的适用域守卫，仅肯定的适用事实允许输出个案结论"]
private def scopedResult (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 已受理的正式申请。分别输出书面决定是否在可用期限内、是否已送达申请人。 -/
@[legal_model] def formalDecision :
    LegalModel (Ymd → Ymd → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 17, "1"⟩,
       "申请正式设立民办学校的，审批机关应当自受理之日起三个月内以书面形式作出是否批准的决定，并送达申请人；其中申请正式设立民办高等学校的，审批机关也可以自受理之日起六个月内以书面形式作出是否批准的决定，并送达申请人。"⟩
     methods := [.literal]
     conclusion := "三个月内各类均可，高校另可在六个月内作决定。送达独立核实。"
     scopeNote := "仅核审批机关作决定的原始月限与书面形式，另查送达事实，不推算送达期限。"
     assumptions := ["按受理日加日历月，无对应日取月末，含届满日。未调整顺延或不计入期间。"]
     externalFacts := ["受理日、决定日、是否民办高校、书面形式及送达事实。"] },
   fun start decision higher written served =>
     let timing := match start.addMonthsClamped? 3, start.addMonthsClamped? 6 with
       | some d₃, some d₆ =>
         if !decision.valid || decision.toOrdinal < start.toOrdinal then .undetermined
         else if decision.toOrdinal ≤ d₃.toOrdinal then written
         else if decision.toOrdinal ≤ d₆.toOrdinal then higher.and written
         else .negated
       | _, _ => FactStatus.undetermined
     (timing, served)⟩

/-- 全部有效日期按相对日序分段，涵盖两个届满日及其前后一天。 -/
theorem decision_windows (a b x y : Ymd) (h w s : FactStatus)
    (hx : a.addMonthsClamped? 3 = some x) (hy : a.addMonthsClamped? 6 = some y)
    (v : b.valid) (ord : a.toOrdinal ≤ b.toOrdinal) :
    formalDecision.expected a b h w s =
      (if b.toOrdinal < x.toOrdinal + 1 then w
       else if b.toOrdinal < y.toOrdinal + 1 then h.and w else .negated, s) := by
  simp [formalDecision, hx, hy, v, Nat.not_lt.mpr ord, Nat.lt_succ_iff]

theorem bad_dates (a b : Ymd) (h w s : FactStatus)
    (bad : a.valid = false ∨ b.valid = false ∨ b.toOrdinal < a.toOrdinal) :
    (formalDecision.expected a b h w s).1 = .undetermined := by
  rcases bad with ha | hb | ho
  · simp [formalDecision, Ymd.addMonthsClamped?, ha]
  · simp [formalDecision, Ymd.addMonthsClamped?, hb]; split <;> rfl
  · simp [formalDecision, Ymd.addMonthsClamped?, ho]; split <;> rfl

example : formalDecision.expected ⟨2024,8,31⟩ ⟨2025,2,28⟩ .established .established .negated =
    (.established, .negated) := by decide

/-- 已作正式设立决定。第一项按决定内容核履行，第二项在发证记录冲突时暂停结论。 -/
@[legal_model] def followUp :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 18, "1"⟩,
       "审批机关对批准正式设立的民办学校发给办学许可证。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 18, "2"⟩,
       "审批机关对不批准正式设立的，应当说明理由。"⟩, .relatedProvision, "拒绝时的义务。"⟩]
     methods := [.literal]
     conclusion := "决定内容选择后续义务，拒绝却发证的记录须核实。"
     scopeNote := "仅查审批机关在本次决定后的履行。"
     externalFacts := ["是否批准、是否发证、是否说明理由。"] },
   fun approved issued reasons => match approved with
     | .established => (issued, issued)
     | .negated => (reasons, if issued = .established then .undetermined else reasons)
     | .undetermined => (.undetermined, .undetermined)⟩

theorem follow_up_iff (a i r : FactStatus) :
    (followUp.expected a i r).1 = .established ↔
      (a = .established ∧ i = .established) ∨
      (a = .negated ∧ r = .established) := by
  cases a <;> cases i <;> cases r <;> decide

theorem inconsistent_refusal (r : FactStatus) :
    followUp.expected .negated .established r = (r, .undetermined) := by rfl

/-- 输出第19条但书的禁止是否命中。 -/
@[legal_model] def barred : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 19, "1"⟩,
       "但是，不得设立实施义务教育的营利性民办学校。"⟩
     methods := [.literal]
     conclusion := "营利性与实施义务教育须同时成立。"
     scopeNote := "仅核举办者设立方案的这项禁止，未命中不代表准予设立。"
     externalFacts := ["是否为举办者、是否营利、是否实施义务教育。"] },
   fun sponsor profit compulsory => scopedResult sponsor (profit.and compulsory)⟩

theorem prohibition_iff (s p c : FactStatus) :
    barred.expected s p c = .established ↔
      s = .established ∧ p = .established ∧ c = .established := by
  cases s <;> cases p <;> cases c <;> decide

theorem compulsory_pending (s : FactStatus) :
    barred.expected s .established .undetermined = .undetermined := by cases s <;> rfl

/-- 全体理事或董事逐人的已核教育教学年数。缺名册或年资未核时传 none。 -/
@[legal_model] def experience : LegalModel (Option (List Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 21, "1"⟩,
       "其中三分之一以上的理事或者董事应当具有五年以上教育教学经验。"⟩
     methods := [.literal]
     conclusion := "逐人满五年才计入，以全体人数为分母，等于三分之一即达标。"
     scopeNote := "限学校理事会或董事会，空表无法计算比例。"
     externalFacts := ["同一时点完整、去重名册及逐人年资。"] },
   fun roster => match roster with
     | none | some [] => .undetermined
     | some (y :: ys) => .ofBool (atLeastThird.meets
         ((y :: ys).countP fun n => decide (5 ≤ n)) (ys.length + 1))⟩

@[legal_model] def composition : LegalModel (Option (List Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 21, "2"⟩,
       "学校理事会或者董事会由五人以上组成"⟩
     supporting := [⟨experience.reading.source, .relatedProvision, "同一名册核经验比例。"⟩]
     methods := [.literal, .systematic]
     conclusion := "人数至少五人，且符合经验比例。"
     scopeNote := "只核两项数值要求，不核成员身份、负责人和备案。"
     externalFacts := ["完整名册及年资。"] },
   fun roster => match roster with
     | none => .undetermined
     | some ys => if ys.length < 5 then .negated else experience.expected roster⟩

theorem composition_iff (ys : List Nat) :
    composition.expected (some ys) = .established ↔
      5 ≤ ys.length ∧ ys.length ≤ 3 * (ys.filter fun n => decide (5 ≤ n)).length := by
  cases ys with
  | nil => decide
  | cons y ys =>
    simp only [composition, experience, List.length_cons, atLeastThird, RatioThreshold.meets,
      Nat.one_mul, List.countP_eq_length_filter]
    split
    · simp; omega
    · simp [FactStatus.ofBool]; split <;> simp_all <;> omega

theorem fifth_year (y : Nat) :
    composition.expected (some [5, y, 4, 0, 0]) = .established ↔ 5 ≤ y := by
  rw [composition_iff]
  by_cases h : 5 ≤ y <;> simp [h]

theorem missing_roster (r : Option (List Nat)) :
    composition.expected r = .undetermined ↔ r = none := by
  cases r with
  | none => decide
  | some ys =>
    cases ys with
    | nil => decide
    | cons y ys =>
      simp only [composition, experience]
      split <;> simp [FactStatus.ofBool] <;> split <;> decide

example : composition.expected (some [5,5,5,5]) = .negated := by decide
example : composition.expected (some [5,5,0,0,0,0]) = .established := by decide

/-- 校长聘任或解聘议案。按全体组成人员计票，不扣除缺席者。 -/
@[legal_model] def principalVote :
    LegalModel (FactStatus → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 22, "1.1"⟩,
       "（一）聘任和解聘校长；"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_04_040", "2018-12-29", 22, "1"⟩,
         "学校理事会或者董事会行使下列职权"⟩, .relatedProvision, "本项职权的主体。"⟩,
       ⟨⟨⟨.pending "moj-61" "中华人民共和国民办教育促进法实施条例", "2021-09-01", 26, "2"⟩,
         "讨论下列重大事项，应当经2/3以上组成人员同意方可通过："⟩, .companionNorm, "表决分母与比例。"⟩,
       ⟨⟨⟨.pending "moj-61" "中华人民共和国民办教育促进法实施条例", "2021-09-01", 26, "2.2"⟩,
         "（二）聘任、解聘校长；"⟩, .companionNorm, "校长聘解属明列重大事项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "学校理事会或董事会行使校长聘解权，至少全体三分之二同意才达到票数要求。"
     scopeNote := "自条例该版本施行起，仅核这两类机构的聘解表决。其他形式决策机构另查。"
     assumptions := ["同意者均计入参会人数，每人一票。"]
     externalFacts := ["是否学校理事会或董事会、全体人数、参会人数、同意人数。"] },
   fun board total present yes =>
     if total = 0 ∨ total < present ∨ present < yes then .undetermined
     else scopedResult board (.ofBool (atLeastTwoThirds.meets yes total))⟩

theorem vote_iff (b : FactStatus) (n p y : Nat) :
    principalVote.expected b n p y = .established ↔
      b = .established ∧ 0 < n ∧ y ≤ p ∧ p ≤ n ∧ (2 * n + 2) / 3 ≤ y := by
  by_cases hy : 2*n ≤ 3*y <;> cases b <;> simp [principalVote, scopedResult, FactStatus.ofBool, atLeastTwoThirds,
    RatioThreshold.meets, hy] <;> (try split) <;> (try simp_all) <;> omega

theorem vote_pending (b : FactStatus) (n p y : Nat) :
    principalVote.expected b n p y = .undetermined ↔
      b ≠ .established ∨ n = 0 ∨ p > n ∨ y > p := by
  cases b <;> simp [principalVote, scopedResult, FactStatus.ofBool] <;>
    repeat' split <;> simp_all <;> omega

/-- 六人及以上的三倍数名册，超过出席者三分之二仍可能差一票。 -/
theorem attendance_trap (k : Nat) (hk : 2 ≤ k) :
    2 * (3*k-2) < 3 * (2*k-1) ∧
    principalVote.expected .established (3*k) (3*k-2) (2*k-1) = .negated ∧
    principalVote.expected .established (3*k) (3*k) (2*k) = .established ∧
    principalVote.expected .established (3*k) (3*k) (2*k+1) = .established := by
  simp [principalVote, scopedResult, FactStatus.ofBool, atLeastTwoThirds, RatioThreshold.meets]
  refine ⟨by omega, ?_⟩
  simp [show 3*k ≠ 0 by omega,
    show ¬ 3*k < 3*k-2 by omega, show ¬ 3*k-2 < 2*k-1 by omega,
    show ¬ 3*k < 2*k by omega, show ¬ 3*k < 2*k+1 by omega,
    show ¬ 2*(3*k) ≤ 3*(2*k-1) by omega, show 2*(3*k) ≤ 3*(2*k) by omega,
    show 2*(3*k) ≤ 3*(2*k+1) by omega]

@[legal_model, legal_non_action] inductive Asset where
  | contribution | state | gift | accumulation
  deriving DecidableEq, Repr

@[legal_model] def assets : LegalModel (List Asset) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 36, "1"⟩,
       "举办者投入民办学校的资产、国有资产、受赠的财产以及办学积累"⟩
     methods := [.literal]
     conclusion := "四类均列入学校法人财产权范围，同一财产可能具多重属性。"
     scopeNote := "仅列本条明示资产类别。" },
   [.contribution, .state, .gift, .accumulation]⟩

@[legal_model] def assetTerms : LegalModel.EnumerationMapping assets :=
  { entries := [("举办者投入民办学校的资产", [.contribution]), ("国有资产", [.state]),
      ("受赠的财产", [.gift]), ("办学积累", [.accumulation])] }

/-- 对每一类分别核实归类事实。否定仅指四类均未命中。 -/
@[legal_model] def property : LegalModel (FactStatus → (Asset → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 36, "1"⟩,
       "民办学校对举办者投入民办学校的资产、国有资产、受赠的财产以及办学积累，享有法人财产权。"⟩
     methods := [.literal]
     conclusion := "任一明列类别成立即有本条法人财产权依据。"
     scopeNote := "不判断所有权转移或具体处分权限。"
     externalFacts := ["是否民办学校、同一资产分别是否属于四类。"] },
   fun school facts => scopedResult school ((assets.expected.map facts).foldr FactStatus.or .negated)⟩

theorem property_iff (s : FactStatus) (f : Asset → FactStatus) :
    property.expected s f = .established ↔
      s = .established ∧ ∃ a, f a = .established := by
  have hor (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  cases s <;> simp [property, scopedResult, assets, hor]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨.contribution, h⟩
    · exact ⟨.state, h⟩
    · exact ⟨.gift, h⟩
    · exact ⟨.accumulation, h⟩
  · rintro ⟨a,h⟩
    cases a <;> simp [h]

/-- 第37条独立核查所有学校资产，不能用第36条分类不明排除保护。 -/
@[legal_model] def management : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 37, "1"⟩,
       "民办学校存续期间，所有资产由民办学校依法管理和使用，任何组织和个人不得侵占。"⟩
     methods := [.literal]
     conclusion := "存续中属于该校的资产由学校依法管理使用，受侵占禁止保护。"
     scopeNote := "只核本款适用条件，不认定侵占或终止后的财产归属。"
     externalFacts := ["是否民办学校、是否存续、是否该校资产。"] },
   fun school active own => scopedResult school (active.and own)⟩

theorem all_assets (s a o : FactStatus) :
    management.expected s a o = .established ↔
      s = .established ∧ a = .established ∧ o = .established := by
  cases s <;> cases a <;> cases o <;> decide

example : property.expected .established (fun _ => .undetermined) = .undetermined ∧
    management.expected .established .established .established = .established := by decide

@[legal_model, legal_non_action] inductive Factor where
  | cost | demand
  deriving DecidableEq, Repr

@[legal_model] def factors : LegalModel (List Factor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 38, "1"⟩,
       "办学成本、市场需求"⟩
     methods := [.literal]
     conclusion := "提取等字前明示的两项，其他因素不在本表中。"
     scopeNote := "对收费项目和标准的共同考量，不封闭因素范围。" },
   [.cost, .demand]⟩

@[legal_model] def factorTerms : LegalModel.EnumerationMapping factors :=
  { entries := [("办学成本", [.cost]), ("市场需求", [.demand])] }

/-- 分别输出营利性学校的标准自主决定依据和第1款所核共同要求的履行情况。 -/
@[legal_model] def fees :
    LegalModel (FactStatus → FactStatus → (Factor → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_040", "2018-12-29", 38, "1"⟩,
       "民办学校收取费用的项目和标准根据办学成本、市场需求等因素确定，向社会公示，并接受有关主管部门的监督。"⟩
     supporting := [⟨⟨⟨.registered "cn_04_040", "2018-12-29", 38, "2"⟩,
       "营利性民办学校的收费标准，实行市场调节，由学校自主决定。"⟩,
       .relatedProvision, "仅营利性学校收费标准的自主决定依据。"⟩]
     methods := [.literal, .systematic]
     conclusion := "市场调节下自主定标准仍须遵守第一款。项目和标准均应公示。"
     scopeNote := "仅核明示因素与公示、接受监督，不穷尽其他因素或地方收费规则。"
     externalFacts := ["是否民办学校、是否营利、是否考虑成本及需求、项目和标准是否均公示、是否接受监督。"] },
   fun school profit considered published supervised =>
     (scopedResult school profit, scopedResult school
       (((FactStatus.all (factors.expected.map considered)).and published).and supervised))⟩

theorem fee_duties (s p : FactStatus) (f : Factor → FactStatus) (u v : FactStatus) :
    (fees.expected s p f u v).2 = .established ↔
      s = .established ∧ f .cost = .established ∧ f .demand = .established ∧
      u = .established ∧ v = .established := by
  cases s <;> simp [fees, factors, FactStatus.all, scopedResult, FactStatus.and_eq_established_iff, and_assoc]

theorem discretion_without_publication (f : Factor → FactStatus) (v : FactStatus) :
    fees.expected .established .established f .negated v = (.established, .negated) := by
  simp [fees, factors, scopedResult, FactStatus.all]
  cases f .cost <;> cases f .demand <;> cases v <;> rfl

/-- 核对各主引及配套依据的条款位置，防止条号错移而计算照常通过。 -/
example :
    ([formalDecision.reading.source, followUp.reading.source, barred.reading.source,
      experience.reading.source, composition.reading.source, principalVote.reading.source,
      assets.reading.source, property.reading.source, management.reading.source,
      factors.reading.source, fees.reading.source] ++
      (followUp.reading.supporting ++ principalVote.reading.supporting ++
       fees.reading.supporting).map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(17,"1"), (18,"1"), (19,"1"), (21,"1"), (21,"2"), (22,"1.1"),
     (36,"1"), (36,"1"), (37,"1"), (38,"1"), (38,"1"), (18,"2"), (22,"1"),
     (26,"2"), (26,"2.2"), (38,"2")] := by decide

end CnLaw.Semantics.PrivateEducation.Operation
