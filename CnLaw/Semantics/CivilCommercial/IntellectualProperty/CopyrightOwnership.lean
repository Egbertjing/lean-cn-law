import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.EmploymentWork

/-!
# 《中华人民共和国著作权法》作品归属与使用条件
2020年修正，2021-06-01施行。第18至20、24、42、46条选段。
https://wb.flk.npc.gov.cn/flfg/PDF/3d00c03d87cf4863878081a3e1b54638.pdf

先核一般职务作品的许可期限、委托归属和原件展览，再分别核合理使用与付酬许可。
每次只核同一作品的一次行为。事实相互矛盾时应将相应事实标为未定。
-/

namespace CnLaw.Semantics.CopyrightOwnership
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 一般职务作品的作者许可第三人。交付日与许可日均为公历日期。
末日时钟为自零时起算的（许可分钟，截止分钟）。 -/
@[legal_model] def licenceWindow (delivery event : Ymd) (calendar : DaySchedule)
    (clock : Option (Nat × Nat)) : TimeOutcome DeadlineStatus :=
  (computePeriodEnd delivery (.years 2) .excludeStartDay .rolloverToNextWorkday calendar).bind
    fun last => checkDeadline delivery last event clock

@[legal_model] def windowRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_004", "2021-06-01", 18, "1"⟩,
        "作品完成两年内，未经单位同意，作者不得许可第三人以与单位使用的相同方式使用该作品。"⟩
    supporting := [
      ⟨⟨⟨.pending "copyright-implementation" "中华人民共和国著作权法实施条例",
          "2013-03-01", 12, "2"⟩, "作品完成两年的期限，自作者向单位交付作品之日起计算。"⟩,
        .companionNorm, "以交付日定位起算事件。"⟩,
      ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 201, "1"⟩,
        "按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。"⟩,
        .relatedProvision, "起算日不计入年数。"⟩,
      ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 202, "1"⟩,
        "按照年、月计算期间的，到期月的对应日为期间的最后一日；没有对应日的，月末日为期间的最后一日。"⟩,
        .relatedProvision, "闰日无对应日时取月末。"⟩,
      ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 203, "1"⟩,
        "期间的最后一日是法定休假日的，以法定休假日结束的次日为期间的最后一日。"⟩,
        .relatedProvision, "末日按法定休假表顺延。"⟩,
      ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 203, "2"⟩,
        "期间的最后一日的截止时间为二十四时；有业务时间的，停止业务活动的时间为截止时间。"⟩,
        .relatedProvision, "截止分钟计入期间。"⟩]
    methods := [.literal, .systematic]
    conclusion := "从交付计算两个公历年，比较许可时点与调整后的末日。"
    scopeNote := "只计算同方式许可限制期间，不给优先使用权另设届满日。"
    assumptions := ["适用民事期间通则。交付当日仅核交付后行为，交付前的情形待核。"]
    externalFacts := ["交付与许可日期、法定休假表、末日时刻。"] }
  licenceWindow

/-- 沿用既有归属判定。只对已确认为普通职务作品的作者判断本句禁止是否触发。 -/
@[legal_model] def sameModeBar : LegalModel
    (Option EmploymentWork.Work → TimeOutcome DeadlineStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 18, "1"⟩,
        "自然人为完成法人或者非法人组织工作任务所创作的作品是职务作品，除本条第二款的规定以外，著作权由作者享有，但法人或者非法人组织有权在其业务范围内优先使用。作品完成两年内，未经单位同意，作者不得许可第三人以与单位使用的相同方式使用该作品。"⟩
     methods := [.literal]
     conclusion := "普通职务作品在期内同方式许可且未经同意才触发本句禁止。"
     scopeNote := "其余主体、特殊职务作品和日期错误均不据此判定可否许可。"
     externalFacts := ["职务作品事实未查清时输入 none、期间结果、是否同方式、单位是否同意。"] },
   fun w period same consent =>
     if w.map EmploymentWork.rights = some .authorWithUnitPriority then
       match period with
       | .determined .timely => same.and consent.not
       | .determined .expired => .negated
       | .unknown _ => .undetermined
     else .undetermined⟩

theorem unknown_work (p : TimeOutcome DeadlineStatus) (s c : FactStatus) :
    sameModeBar.expected none p s c = .undetermined := by rfl

theorem ordinary_bar (w : EmploymentWork.Work) (p : TimeOutcome DeadlineStatus)
    (s c : FactStatus) :
    sameModeBar.expected (some w) p s c = .established ↔
      EmploymentWork.rights w = .authorWithUnitPriority ∧ p = .determined .timely ∧
      s = .established ∧ c = .negated := by
  by_cases h : EmploymentWork.rights w = .authorWithUnitPriority
  · cases p with
    | unknown => simp [sameModeBar, h]
    | determined d => cases d <;> cases s <;> cases c <;> simp [sameModeBar, h] <;> decide
  · simp [sameModeBar, h]

/-- 一般期间的对应日为工作日时无需顺延。 -/
theorem anniversary (d e last : Ymd) (cal : DaySchedule) (clock : Option (Nat × Nat))
    (hd : d.valid = true) (ha : d.addYearsClamped? 2 = some last)
    (hw : cal last = .workday) :
    licenceWindow d e cal clock = checkDeadline d last e clock := by
  have hv := (addYearsClamped?_valid ha).2
  simp [licenceWindow, computePeriodEnd, computeRawPeriodEnd, hd, ha,
    adjustForHoliday_workday_unchanged hv hw, TimeOutcome.bind]

theorem closing_minute (d l : Ymd) (cal : DaySchedule)
    (h : computePeriodEnd d (.years 2) .excludeStartDay .rolloverToNextWorkday cal =
      .determined l) (hd : d.valid = true) (hl : l.valid = true) (ho : l.lt d = false)
    (n : Nat) (bound : n + 2 ≤ 1440) :
    licenceWindow d l cal (some (n, n+1)) = .determined .timely ∧
    licenceWindow d l cal (some (n+1, n+1)) = .determined .timely ∧
    licenceWindow d l cal (some (n+2, n+1)) = .determined .expired ∧
    licenceWindow d l cal none = .unknown .missingLastDayClock := by
  have h0 : n ≤ 1440 := by omega
  have h1 : n+1 ≤ 1440 := by omega
  have hll : l.lt l = false := by simp [Ymd.lt]
  simp [licenceWindow, h, TimeOutcome.bind, checkDeadline, hd, hl, ho, hll, h0, h1, bound]

example : licenceWindow ⟨2024,2,29⟩ ⟨2026,2,28⟩ (fun _ => .workday) (some (1440,1440)) =
    .determined .timely := by decide
example : licenceWindow ⟨2024,2,29⟩ ⟨2026,2,29⟩ (fun _ => .workday) none =
    .unknown .invalidDate := by decide

theorem invalid_delivery (d e : Ymd) (cal : DaySchedule) (clock : Option (Nat × Nat))
    (hd : d.valid = false) :
    licenceWindow d e cal clock = .unknown .invalidDate := by
  simp [licenceWindow, computePeriodEnd, computeRawPeriodEnd, hd, TimeOutcome.bind]

/-- 按一项权利核验。主体编号可指共同权利人。明确约定但尚未查明受益人时仍待核。 -/
@[legal_model] def commission :
    LegalModel (FactStatus → Nat → FactStatus → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 19, "1"⟩,
        "受委托创作的作品，著作权的归属由委托人和受托人通过合同约定。合同未作明确约定或者没有订立合同的，著作权属于受托人。"⟩
     methods := [.literal]
     conclusion := "无合同或已认定归属不明时归受托人。尚未查清合同内容不能推定归属不明。"
     scopeNote := "仅判受委托创作时的初始归属。未确认受委托或约定事实矛盾时不作推断。"
     externalFacts := ["委托创作关系、受托人、明确归属条款是否存在、据此查明的权利人。"] },
   fun commissioned contractor clear holder =>
     if commissioned = .established then
       match clear, holder with
       | .negated, none => some contractor
       | .established, h => h
       | _, _ => none
     else none⟩

theorem commission_owner (q : FactStatus) (a : Nat) (c : FactStatus) (h : Option Nat) (x : Nat) :
    commission.expected q a c h = some x ↔ q = .established ∧
      ((c = .negated ∧ h = none ∧ a = x) ∨ (c = .established ∧ h = some x)) := by
  cases q <;> cases c <;> cases h <;> simp [commission]

theorem commission_pending (q : FactStatus) (a : Nat) (c : FactStatus) (h : Option Nat) :
    commission.expected q a c h = none ↔ q ≠ .established ∨ c = .undetermined ∨
      (c = .negated ∧ h ≠ none) ∨ (c = .established ∧ h = none) := by
  cases q <;> cases c <;> cases h <;> simp [commission]

/-- 第20条两款均限于这两类原件的展览。 -/
@[legal_model, legal_non_action] inductive OriginalKind where
  | fineArt
  | photograph
  deriving DecidableEq, Repr

@[legal_model] def displayKinds : LegalModel (List OriginalKind) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 20, "1"⟩,
        "美术、摄影作品"⟩
     methods := [.literal]
     conclusion := "原件展览权的特别归属限于美术、摄影作品。"
     scopeNote := "不扩及其他作品类别或复制件。" },
   [.fineArt, .photograph]⟩

@[legal_model] def displayMapping : LegalModel.EnumerationMapping displayKinds :=
  { entries := [("美术", [.fineArt]), ("摄影作品", [.photograph])] }

@[legal_model] def publicationKinds : LegalModel (List OriginalKind) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 20, "2"⟩,
        "美术、摄影作品"⟩
     methods := [.literal]
     conclusion := "发表权例外限于美术、摄影作品。"
     scopeNote := "不扩及其他作品类别或复制件。" },
   [.fineArt, .photograph]⟩

@[legal_model] def publicationMapping : LegalModel.EnumerationMapping publicationKinds :=
  { entries := [("美术", [.fineArt]), ("摄影作品", [.photograph])] }

/-- 核对已知作品是否属于任一明列类别，未定不作否定。 -/
@[legal_model] def matchesKind (kinds : List OriginalKind) (isKind : OriginalKind → FactStatus) :=
  kinds.foldr (fun k acc => (isKind k).or acc) FactStatus.negated

/-- 已核实原件所有权转移且无另行处分。返回其他著作权的原归属及原件展览权的特别归属。
第二项未定时不以原件所有权推定展览权。 -/
@[legal_model] def afterTransfer : LegalModel
    ((OriginalKind → FactStatus) → Option Nat → Nat → Option Nat × Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 20, "1"⟩,
        "作品原件所有权的转移，不改变作品著作权的归属，但美术、摄影作品原件的展览权由原件所有人享有。"⟩
     methods := [.literal]
     conclusion := "原件转移不使其他著作权随之移转。两类原件的展览权归原件所有人。"
     scopeNote := "第二项只报告本款特别归属，不判断其他作品是否存在展览权。"
     externalFacts := ["作品类别、原权利人、取得原件所有权的主体。"] },
   fun kinds prior buyer =>
     (prior, if matchesKind displayKinds.expected kinds = .established then some buyer else none)⟩

@[legal_model] def publicationDefence : LegalModel
    ((OriginalKind → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 20, "2"⟩,
        "作者将未发表的美术、摄影作品的原件所有权转让给他人，受让人展览该原件不构成对作者发表权的侵犯。"⟩
     methods := [.literal]
     conclusion := "作者转让时尚未发表，受让人展览该原件，方核本款对发表权的特别保护。"
     scopeNote := "条件不齐不反推侵权。"
     externalFacts := ["作品类别、作者向他人转让原件所有权、转让时未发表、受让人展览该原件。"] },
   fun kinds byAuthor unpublished exhibits =>
     if exhibits = .established then
       (matchesKind publicationKinds.expected kinds).and (byAuthor.and unpublished)
     else .undetermined⟩

theorem transferred_commission (k : OriginalKind → FactStatus) (a buyer : Nat)
    (h : k .fineArt = .established ∨ k .photograph = .established) :
    afterTransfer.expected k (commission.expected .established a .negated none) buyer =
      (some a, some buyer) := by
  have hk : matchesKind displayKinds.expected k = .established := by
    change (k .fineArt).or ((k .photograph).or .negated) = _
    cases ha : k .fineArt <;> cases hp : k .photograph <;> simp_all
    all_goals decide
  simp [afterTransfer, commission, hk]

theorem display_only (k : OriginalKind → FactStatus) (a : Option Nat) (b : Nat)
    (h : k .fineArt ≠ .established ∧ k .photograph ≠ .established) :
    afterTransfer.expected k a b = (a, none) := by
  have hk : matchesKind displayKinds.expected k ≠ .established := by
    change (k .fineArt).or ((k .photograph).or .negated) ≠ _
    cases ha : k .fineArt <;> cases hp : k .photograph <;> simp_all
    all_goals decide
  simp [afterTransfer, hk]

theorem exhibition_iff (k : OriginalKind → FactStatus) (a u e : FactStatus) :
    publicationDefence.expected k a u e = .established ↔
      e = .established ∧ (k .fineArt = .established ∨ k .photograph = .established) ∧
      a = .established ∧ u = .established := by
  have hk : matchesKind publicationKinds.expected k = .established ↔
      k .fineArt = .established ∨ k .photograph = .established := by
    change (k .fineArt).or ((k .photograph).or .negated) = _ ↔ _
    cases k .fineArt <;> cases k .photograph <;> decide
  cases e <;> simp [publicationDefence, FactStatus.and_eq_established_iff, hk]

/-- 第24条第1款共同要求。核对同时免许可、免付酬并符合本款限制的完整路径。
指明义务按本款原文检查，另有例外时另核。 -/
@[legal_model] def compliantUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 24, "1"⟩,
        "在下列情况下使用作品，可以不经著作权人许可，不向其支付报酬，但应当指明作者姓名或者名称、作品名称，并且不得影响该作品的正常使用，也不得不合理地损害著作权人的合法权益："⟩
     methods := [.literal]
     conclusion := "命中具体情形仍须核对作者和作品标示、正常使用以及合法权益两项限制。"
     scopeNote := "只判断本款条件是否齐备，不以欠缺某项直接推定侵权。"
     externalFacts := ["具体情形、作者姓名或名称和作品名称已指明、未影响正常使用、未不合理损害合法权益。"] },
   fun route credit title normal interests => FactStatus.all [route, credit, title, normal, interests]⟩

@[legal_model] def performance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 24, "1.9"⟩,
        "（九）免费表演已经发表的作品，该表演未向公众收取费用，也未向表演者支付报酬，且不以营利为目的；"⟩
     methods := [.literal]
     conclusion := "免费表演还须核对是否付给表演者报酬以及营利目的。"
     scopeNote := "限实际表演行为，仅检查第九项。"
     externalFacts := ["作品已发表、未向公众收费、未付表演者报酬、无营利目的。"] },
   fun published free unpaid nonprofit => FactStatus.all [published, free, unpaid, nonprofit]⟩

@[legal_model] def accessible :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 24, "1.12"⟩,
        "（十二）以阅读障碍者能够感知的无障碍方式向其提供已经发表的作品；"⟩
     methods := [.literal]
     conclusion := "须向阅读障碍者提供其能够感知的无障碍形式，且作品已发表。"
     scopeNote := "只核本项，不推定符合其他提供程序。"
     externalFacts := ["已发表、向阅读障碍者提供、提供方式对其可感知且无障碍。"] },
   fun published audience format => FactStatus.all [published, audience, format]⟩

theorem performance_iff (p f u n a t r i : FactStatus) :
    compliantUse.expected (performance.expected p f u n) a t r i = .established ↔
      p = .established ∧ f = .established ∧ u = .established ∧ n = .established ∧
      a = .established ∧ t = .established ∧ r = .established ∧ i = .established := by
  simp [compliantUse, performance, FactStatus.all_eq_established_iff, and_assoc]

theorem accessible_iff (p b m a t r i : FactStatus) :
    compliantUse.expected (accessible.expected p b m) a t r i = .established ↔
      p = .established ∧ b = .established ∧ m = .established ∧
      a = .established ∧ t = .established ∧ r = .established ∧ i = .established := by
  simp [compliantUse, accessible, FactStatus.all_eq_established_iff, and_assoc]

theorem independent_limits (route a t : FactStatus) :
    compliantUse.expected route a t .negated .established = .negated ∧
    compliantUse.expected route a t .established .negated = .negated := by
  cases route <;> cases a <;> cases t <;> decide

example : compliantUse.expected (performance.expected .established .established .negated .established)
    .established .established .established .established = .negated := by decide

/-- 录音制作者以他人音乐作品制作录音制品。分别核对按规定付酬即可免许可的路径、
声明禁止使用的路径。前者的成立不表示已经付款。 -/
@[legal_model] def recording :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 42, "2"⟩,
        "录音制作者使用他人已经合法录制为录音制品的音乐作品制作录音制品，可以不经著作权人许可，但应当按照规定支付报酬；著作权人声明不许使用的不得使用。"⟩
     methods := [.literal]
     conclusion := "已有合法录音且无禁用声明才可援引付酬免许可。声明禁止时不得援引此路径使用。"
     scopeNote := "只核第二款。第二项否定仅表示本款禁止路径未触发，不判断其他许可依据。"
     externalFacts := ["录音制作者以他人音乐作品制作录音制品、他人已合法录为录音制品、权利人声明不许使用。"] },
   fun covered prior objection =>
     if covered = .established then (prior.and objection.not, prior.and objection)
     else (.undetermined, .undetermined)⟩

theorem recording_routes (q p o : FactStatus) :
    ((recording.expected q p o).1 = .established ↔
      q = .established ∧ p = .established ∧ o = .negated) ∧
    ((recording.expected q p o).2 = .established ↔
      q = .established ∧ p = .established ∧ o = .established) := by
  cases q <;> cases p <;> cases o <;> decide

/-- 第46条两款分别核对许可与付酬义务。只输出本条自身的要求。 -/
@[legal_model] def broadcast : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_004", "2021-06-01", 46, "2"⟩,
        "广播电台、电视台播放他人已发表的作品，可以不经著作权人许可，但应当按照规定支付报酬。"⟩
     supporting := [⟨⟨⟨.registered "cn_03_004", "2021-06-01", 46, "1"⟩,
        "广播电台、电视台播放他人未发表的作品，应当取得著作权人许可，并支付报酬。"⟩, .relatedProvision, "未发表时须获许可且付酬。"⟩]
     methods := [.literal, .systematic]
     conclusion := "发表改变许可要求。两款均须付酬，已发表时按规定付酬。"
     scopeNote := "限广播电台、电视台播放他人作品。其他权利客体或另有例外时另核。"
     externalFacts := ["是否属于广播电台或电视台播放他人作品、作品是否已发表。"] },
   fun covered published =>
     if covered = .established then (published.not, .established)
     else (.undetermined, .undetermined)⟩

theorem broadcast_fee (q p : FactStatus) :
    ((broadcast.expected q p).2 = .established ↔ q = .established) ∧
    ((broadcast.expected q p).1 = .established ↔ q = .established ∧ p = .negated) ∧
    ((broadcast.expected q p).1 = .negated ↔ q = .established ∧ p = .established) := by
  cases q <;> cases p <;> decide

theorem unresolved_use (q p : FactStatus) (h : q ≠ .established) :
    broadcast.expected q p = (.undetermined, .undetermined) ∧
    recording.expected q p .negated = (.undetermined, .undetermined) ∧
    recording.expected .established .established .undetermined = (.undetermined, .undetermined) ∧
    broadcast.expected .established .undetermined = (.undetermined, .established) := by
  cases q <;> simp_all [broadcast, recording] <;> decide

-- 条号或款项错移不改变计算值，另核对登记位置。
example :
    windowRule.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 18, "1"⟩ ∧
    sameModeBar.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 18, "1"⟩ ∧
    commission.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 19, "1"⟩ := by decide

example :
    displayKinds.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 20, "1"⟩ ∧
    publicationKinds.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 20, "2"⟩ ∧
    afterTransfer.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 20, "1"⟩ ∧
    publicationDefence.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 20, "2"⟩ := by decide

example :
    compliantUse.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 24, "1"⟩ ∧
    performance.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 24, "1.9"⟩ ∧
    accessible.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 24, "1.12"⟩ := by decide

example :
    recording.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 42, "2"⟩ ∧
    broadcast.reading.source.provision =
      ⟨.registered "cn_03_004", "2021-06-01", 46, "2"⟩ := by decide

end CnLaw.Semantics.CopyrightOwnership
