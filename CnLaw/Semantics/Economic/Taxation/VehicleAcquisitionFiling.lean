import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 车辆购置税的摩托车排量门槛、一次征收与申报登记
《中华人民共和国车辆购置税法》2018-12-29 通过，2019-07-01 施行。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193038/content.html
-/

namespace CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling
open CnLaw CnLaw.Organization

/-- 排量以毫升的正分数表示，缺证或分数不合法均留待核实。 -/
@[legal_model] def motorcycle :
    LegalModel (FactStatus → FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 1, "1"⟩,
       "在中华人民共和国境内购置汽车、有轨电车、汽车挂车、排气量超过一百五十毫升的摩托车（以下统称应税车辆）的单位和个人，为车辆购置税的纳税人，应当依照本法规定缴纳车辆购置税。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_054", "2019-07-01", 2, "1"⟩,
       "本法所称购置，是指以购买、进口、自产、受赠、获奖或者其他方式取得并自用应税车辆的行为。"⟩, .relatedProvision, "购置须取得并自用。"⟩]
     conclusion := "境内取得并自用的摩托车，仅排气量严格超过一百五十毫升才进入第一条。"
     scopeNote := "限确认为摩托车的车辆。身份口径，另查已征与减免。"
     externalFacts := ["单位或个人是否在境内取得、是否自用、凭证所载排量的精确正分数。"] },
   fun acquired personalUse amount =>
     let exceeds : FactStatus := match amount with
       | none => .undetermined
       | some (n, d) =>
         if n = 0 ∨ d = 0 then .undetermined
         else if 150 * d < n then .established else .negated
     acquired.and (personalUse.and exceeds)⟩

theorem motorcycle_iff (a u : FactStatus) (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    motorcycle.expected a u (some (n, d)) = .established ↔
      a = .established ∧ u = .established ∧ 150 * d < n := by
  simp only [motorcycle, FactStatus.and_eq_established_iff]
  simp [Nat.ne_of_gt hn, Nat.ne_of_gt hd]
  <;> split <;> simp_all

theorem threshold_excluded (d : Nat) (hd : 0 < d) :
    motorcycle.expected .established .established (some (150 * d, d)) = .negated := by
  have hn : 150 * d ≠ 0 := by omega
  simp [motorcycle, hn, Nat.ne_of_gt hd, FactStatus.established_and]

theorem fractional_excess :
    motorcycle.expected .established .established (some (1501, 10)) = .established ∧
    motorcycle.expected .established .negated (some (1501, 10)) = .negated := by
  decide

theorem invalid_scale (n : Nat) :
    motorcycle.expected .established .established (some (n, 0)) = .undetermined := by
  simp [motorcycle, FactStatus.established_and]

@[legal_model] def repeatBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 3, "1"⟩,
       "车辆购置税实行一次性征收。购置已征车辆购置税的车辆，不再征收车辆购置税。"⟩
     methods := [.literal]
     conclusion := "本次购置的同一车辆已有征税事实的，不再征收。"
     scopeNote := "仅判断重复征收禁令。既往免税不能证明已征，减免条件消失另核。"
     externalFacts := ["本次购置事实和同一车辆此前已征车辆购置税的记录。"] },
   fun acquired taxed => acquired.and taxed⟩

theorem bar_iff (a t : FactStatus) :
    repeatBar.expected a t = .established ↔ a = .established ∧ t = .established := by
  exact FactStatus.and_eq_established_iff a t

theorem history_unverified :
    repeatBar.expected .established .undetermined = .undetermined ∧
    repeatBar.expected .established .negated = .negated := by
  exact ⟨rfl, rfl⟩

/-- 对一个候选主管税务机关核实地点。两个地点可能重合。 -/
@[legal_model] def filingOffice : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 11, "1"⟩,
       "纳税人购置应税车辆，应当向车辆登记地的主管税务机关申报缴纳车辆购置税；购置不需要办理车辆登记的应税车辆的，应当向纳税人所在地的主管税务机关申报缴纳车辆购置税。"⟩
     methods := [.literal]
     conclusion := "需登记的看车辆登记地，无须登记的看纳税人所在地。"
     scopeNote := "限应申报缴纳的购置。登记要求待核时，仅两项匹配结论一致才可确定地点判断。"
     externalFacts := ["依法是否需登记、候选机关是否分别为车辆登记地和纳税人所在地的主管税务机关。"] },
   fun required registration residence => match required with
     | .established => registration
     | .negated => residence
     | .undetermined => if registration = residence then registration else .undetermined⟩

theorem office_iff (r v p : FactStatus) :
    filingOffice.expected r v p = .established ↔
      (r = .established ∧ v = .established) ∨
      (r = .negated ∧ p = .established) ∨
      (v = .established ∧ p = .established) := by
  cases r <;> cases v <;> cases p <;> decide

theorem residence_only :
    filingOffice.expected .established .negated .established = .negated ∧
    filingOffice.expected .negated .negated .established = .established ∧
    filingOffice.expected .undetermined .negated .established = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_source] def timingSource : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_054", "2019-07-01", 12, "1"⟩,
    "车辆购置税的纳税义务发生时间为纳税人购置应税车辆的当日。纳税人应当自纳税义务发生之日起六十日内申报缴纳车辆购置税。"⟩

/-- 输入为自购置当日起经核定已经过的期间日数，同日为零。 -/
@[legal_model] def withinPeriod : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := timingSource
     methods := [.literal]
     conclusion := "购置当日发生纳税义务，申报与缴纳各自核对六十日界线。"
     scopeNote := "普通期间内已发生的行为，起算和日数由外部核定。另有顺延、延期的个案另核。"
     externalFacts := ["购置当日与每次履行经核定的经过日数，资料不足用 none。"] },
   fun days => match days with
     | none => .undetermined
     | some d => if d ≤ 60 then .established else .negated⟩

@[legal_model] def timely : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := timingSource
     methods := [.literal]
     conclusion := "申报和缴纳均在法定期间内才满足本条两项时间要求。"
     scopeNote := "仅核普通期限，不判断登记时序。"
     externalFacts := ["申报和缴纳各自的期间日数。"] },
   fun declared paid => (withinPeriod.expected declared).and (withinPeriod.expected paid)⟩

theorem ordinary_deadline (d p : Nat) :
    timely.expected (some d) (some p) = .established ↔ d ≤ 60 ∧ p ≤ 60 := by
  simp only [timely, FactStatus.and_eq_established_iff, withinPeriod]
  split <;> split <;> simp_all

theorem last_day_and_next :
    timely.expected (some 60) (some 60) = .established ∧
    timely.expected (some 60) (some 61) = .negated ∧
    timely.expected (some 61) (some 60) = .negated := by
  decide

theorem missing_evidence :
    timely.expected (some 60) none = .undetermined ∧
    timely.expected none (some 61) = .negated := by
  decide

@[legal_model] def registrationOrder : LegalModel (Option Ordering → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 13, "1"⟩,
       "纳税人应当在向公安机关交通管理部门办理车辆注册登记前，缴纳车辆购置税。"⟩
     methods := [.literal]
     conclusion := "办理注册登记前须完成缴税，同一时刻不满足在先要求。"
     scopeNote := "限须缴税且办理注册登记的场景。仅知同日不能确定先后。"
     externalFacts := ["缴税相对于办理注册登记的实际顺序，证据精度不足用 none。"] },
   fun order => match order with
     | some .lt => .established
     | some .eq | some .gt => .negated
     | none => .undetermined⟩

theorem before_registration_iff (o : Option Ordering) :
    registrationOrder.expected o = .established ↔ o = some .lt := by
  cases o with
  | none => decide
  | some k => cases k <;> decide

theorem same_day_unresolved :
    registrationOrder.expected none = .undetermined ∧
    registrationOrder.expected (some .eq) = .negated := by
  exact ⟨rfl, rfl⟩

theorem deadlines_independent :
    (timely.expected (some 20) (some 30) = .established ∧
      registrationOrder.expected (some .gt) = .negated) ∧
    (timely.expected (some 20) (some 61) = .negated ∧
      registrationOrder.expected (some .lt) = .established) := by
  decide

end CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling
