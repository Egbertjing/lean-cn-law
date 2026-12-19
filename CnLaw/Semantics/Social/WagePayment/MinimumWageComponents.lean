import CnLaw.Kernel.LegalModel.Attributes

/-!
《最低工资规定》（劳动保障部令第21号，2004-01-20 公布，2004-03-01 施行）
https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211230630480094696.pdf

一次核对一个完整月或一个小时。第二条主体、期间、就业形式、地区档次、
混合期间折算、地方增补口径及支付凭证对应关系由外部核实。所有金额单位为分。
-/

namespace CnLaw.Semantics.MinimumWageComponents

open CnLaw CnLaw.Interpretation

/-- 同一核对期间的整体认定。合同劳动限依法约定且在法定或约定时间内；
假期限依法享受的国家规定假期，社会活动限法定工作时间内依法参加。
三者均否时才询问未提供正常劳动的原因。 -/
@[legal_model] structure Service where
  contractualWork : Bool
  statutoryLeave : Bool
  lawfulSocialActivity : Bool
  personalCause : Option Bool

/-- 第一项为正常劳动，第二项为第十二条第三款排除。未查明不能推定本人原因。 -/
@[legal_model] def applicability : Option Service → Option Bool × Option Bool
  | none => (none, none)
  | some s =>
    if s.contractualWork || s.statutoryLeave || s.lawfulSocialActivity then
      (some true, some false)
    else (some false, s.personalCause)

/-- 同一支付项目可同时命中多种剔除依据。 -/
@[legal_model] structure Exclusions where
  overtime : Bool
  specialConditions : Bool
  statutoryBenefits : Bool

/-- 编号指同一人同一期同一笔不可再分的项目，不以名称或金额作键。
拆分混合项目、统一跨凭证编号后再输入。 -/
@[legal_model] structure Entry where
  key : Nat
  fen : Nat
  classification : Option Exclusions

@[legal_model] def excluded (e : Entry) : Option Bool := do
  let c ← e.classification
  return c.overtime || c.specialConditions || c.statutoryBenefits

/-- 同号须同额、同计入结果。不同剔除理由相容，冲突或分类缺失待核。
递归核对尾表，每个编号只在最后一次出现时累加。 -/
@[legal_model] def subtotal : List Entry → Option Nat
  | [] => some 0
  | e :: es => do
    let omitItem ← excluded e
    let total ← subtotal es
    match es.find? (fun p => p.key == e.key) with
    | none => return if omitItem then total else e.fen + total
    | some p =>
      if p.fen = e.fen ∧ excluded p = some omitItem then some total else none

/-- 分别填报应付与实付清单。缺表与确认无项目分开。 -/
@[legal_model] structure Statement where
  monthly : Bool
  entries : Option (List Entry)

/-- 当地同一适用期的月、小时标准独立核定。 -/
@[legal_model] structure Rates where
  monthly : Option Nat
  hourly : Option Nat

@[legal_model] def floorFen (fullTime : Option Bool) (rates : Rates) : Option Nat := do
  let monthly ← fullTime
  let m ← if monthly then rates.monthly else rates.hourly
  if m = 0 then none else some m

/-- 返回距标准尚差的分数，零表示达到或超过。 -/
@[legal_model] def gap (fullTime : Option Bool) (rates : Rates) (s : Statement) : Option Nat := do
  let m ← floorFen fullTime rates
  if fullTime ≠ some s.monthly then none else
    let es ← s.entries
    let w ← subtotal es
    return m - w

/-- 三项均否表示普通计时。其他形式是否属第二款的“等”由外部核实。 -/
@[legal_model] structure PayForm where
  piecework : Bool
  commission : Bool
  otherQuotaForm : Bool
  scientificReasonableQuota : Option Bool

/-- 仅对第二款适用的形式报告定额是否科学合理。 -/
@[legal_model] def quotaBasis (p : PayForm) : Option Bool :=
  if p.piecework || p.commission || p.otherQuotaForm then p.scientificReasonableQuota
  else none

/-- 第一款核对应付。第二款另核实付，沿用第一款剔除口径。
未证成科学合理定额不输出第二款差额，也不解除第一款保障。 -/
@[legal_model] def review (work : Option Service) (fullTime : Option Bool) (rates : Rates)
    (form : Option PayForm) (due paid : Statement) : Option Nat × Option Nat :=
  if (applicability work).1 = some true then
    (gap fullTime rates due,
      if form.bind quotaBasis = some true then gap fullTime rates paid else none)
  else (none, none)

@[legal_model] def serviceRule : LegalModel (Option Service → Option Bool × Option Bool) :=
  ⟨{ source := ⟨⟨.pending "molss_minimum_wage_21" "最低工资规定", "2004-01-20", .ordinary 3, "2"⟩,
       "本规定所称正常劳动，是指劳动者按依法签订的劳动合同约定，在法定工作时间或劳动合同约定的工作时间内从事的劳动。劳动者依法享受带薪年休假、探亲假、婚丧假、生育（产）假、节育手术假等国家规定的假期间，以及法定工作时间内依法参加社会活动期间，视为提供了正常劳动。"⟩
     methods := [.literal]
     conclusion := "依法休假和参加法定范围内的社会活动视为正常劳动。仅本人原因触发第三款。"
     scopeNote := "非本人原因未提供正常劳动时另查适用规则。"
     supporting := [⟨⟨⟨.pending "molss_minimum_wage_21" "最低工资规定", "2004-01-20", .ordinary 12, "3"⟩,
       "劳动者由于本人原因造成在法定工作时间内或依法签订的劳动合同约定的工作时间内未提供正常劳动的，不适用于本条规定。"⟩, .relatedProvision, "本人原因的例外"⟩]
     externalFacts := ["劳动合同、工时、假期资格、活动及未劳动原因"] },
   applicability⟩

@[legal_model] def rateRule : LegalModel (Option Bool → Rates → Option Nat) :=
  ⟨{ source := ⟨⟨.pending "molss_minimum_wage_21" "最低工资规定", "2004-01-20", .ordinary 5, "1"⟩,
       "最低工资标准一般采取月最低工资标准和小时最低工资标准的形式。月最低工资标准适用于全日制就业劳动者，小时最低工资标准适用于非全日制就业劳动者。"⟩
     methods := [.literal]
     conclusion := "全日制取月标准，非全日制取小时标准。"
     scopeNote := "不跨单位换算，零标准作为资料异常。"
     externalFacts := ["用工形式和当地适用标准"] },
   floorFen⟩

@[legal_model] def componentRule : LegalModel (Option Bool → Rates → Statement → Option Nat) :=
  ⟨{ source := ⟨⟨.pending "molss_minimum_wage_21" "最低工资规定", "2004-01-20", .ordinary 12, "1"⟩,
       "在劳动者提供正常劳动的情况下，用人单位应支付给劳动者的工资在剔除下列各项以后，不得低于当地最低工资标准："⟩
     methods := [.literal]
     conclusion := "同一支付项目仅计一次，命中任一剔除项即不计入。"
     scopeNote := "用于已确认正常劳动的同一期间，不计算代扣或赔偿。"
     supporting := [
       ⟨⟨⟨.pending "molss_minimum_wage_21" "最低工资规定", "2004-01-20", .ordinary 12, "1.1"⟩,
       "（一）延长工作时间工资；"⟩, .relatedProvision, "加班工资"⟩,
       ⟨⟨⟨.pending "molss_minimum_wage_21" "最低工资规定", "2004-01-20", .ordinary 12, "1.2"⟩,
       "（二）中班、夜班、高温、低温、井下、有毒有害等特殊工作环境、条件下的津贴；"⟩, .relatedProvision, "特殊环境或条件津贴"⟩,
       ⟨⟨⟨.pending "molss_minimum_wage_21" "最低工资规定", "2004-01-20", .ordinary 12, "1.3"⟩,
       "（三）法律、法规和国家规定的劳动者福利待遇等。"⟩, .relatedProvision, "法定福利待遇等"⟩,
       ⟨rateRule.reading.source, .relatedProvision, "匹配单位"⟩]
     externalFacts := ["完整清单、同一性及项目归类"] },
   gap⟩

@[legal_model] def paymentRule : LegalModel (Option Service → Option Bool → Rates →
    Option PayForm → Statement → Statement → Option Nat × Option Nat) :=
  ⟨{ source := ⟨⟨.pending "molss_minimum_wage_21" "最低工资规定", "2004-01-20", .ordinary 12, "2"⟩,
       "实行计件工资或提成工资等工资形式的用人单位，在科学合理的劳动定额基础上，其支付劳动者的工资不得低于相应的最低工资标准。"⟩
     methods := [.literal]
     conclusion := "计件、提成等按科学合理定额另核实付，第一款应付核对独立保留。"
     scopeNote := "仅核对正常劳动情形，定额不明或不合理另核。"
     assumptions := ["同期间实付项目沿用第一款剔除口径。"]
     supporting := [⟨componentRule.reading.source, .relatedProvision, "应付工资口径"⟩,
       ⟨serviceRule.reading.source, .relatedProvision, "正常劳动"⟩]
     externalFacts := ["计酬形式、定额合理性、实际支付与归属期"] },
   review⟩

theorem deemed_normal (s : Service)
    (h : s.statutoryLeave ∨ s.lawfulSocialActivity) :
    applicability (some s) = (some true, some false) := by
  rcases h with h | h <;> simp [applicability, h]

theorem exception_iff (s : Option Service) :
    (applicability s).2 = some true ↔ s = some ⟨false, false, false, some true⟩ := by
  cases s with
  | none => simp [applicability]
  | some s =>
    obtain ⟨a,b,c,d⟩ := s
    cases a <;> cases b <;> cases c <;> simp [applicability]

theorem no_service (cause : Option Bool) :
    applicability (some ⟨false, false, false, cause⟩) = (some false, cause) := by
  rfl

theorem any_exclusion (k w : Nat) (c : Exclusions)
    (h : c.overtime ∨ c.specialConditions ∨ c.statutoryBenefits) :
    excluded ⟨k, w, some c⟩ = some true := by
  rcases h with h | h | h <;> simp [excluded, h]

variable (e : Entry) (es : List Entry)

theorem subtotal_pending_iff :
    subtotal (e :: es) = none ↔ excluded e = none ∨ subtotal es = none ∨
      ∃ p, es.find? (fun p => p.key == e.key) = some p ∧
        (p.fen ≠ e.fen ∨ excluded p ≠ excluded e) := by
  cases hx : excluded e <;> cases ht : subtotal es <;>
    cases hf : es.find? (fun p => p.key == e.key) <;>
    simp [subtotal, hx, ht, hf] <;> grind

/-- 只要清单能给出结果，同一编号的任意两行就必定金额相同、计入结果相同。 -/
theorem consistent_key (total : Nat) (ok : subtotal es = some total)
    (mem : e ∈ es) :
    ∃ p, es.find? (fun p => p.key == e.key) = some p ∧
      p.fen = e.fen ∧ excluded p = excluded e ∧ excluded e ≠ none := by
  induction es generalizing total with
  | nil => simp at mem
  | cons a xs ih =>
    have good : subtotal (a :: xs) ≠ none := by simp [ok]
    simp only [ne_eq, subtotal_pending_iff, not_or, not_exists, not_and, Decidable.not_not] at good
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp, rfl, rfl, good.1⟩
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp good.2.1
    obtain ⟨p,hp,hf,hc,he⟩ := ih n hn mem
    by_cases h : a.key = e.key
    · have hp' : xs.find? (fun p => p.key == a.key) = some p := by rw [h]; exact hp
      obtain ⟨f,c⟩ := good.2.2 p hp'
      exact ⟨a, by simp [h], f.symm.trans hf, c.symm.trans hc, he⟩
    · exact ⟨p, by simp [h, hp], hf, hc, he⟩

theorem duplicate_ignored (mem : e ∈ es) : subtotal (e :: es) = subtotal es := by
  cases ht : subtotal es with
  | none => exact (subtotal_pending_iff e es).mpr (.inr (.inl ht))
  | some n =>
    obtain ⟨p,hp,hf,hc,he⟩ := consistent_key e es n ht mem
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp he
    simp [subtotal, hx, ht, hp, hf, hc]

theorem excluded_preserves (hx : excluded e = some true)
    (fresh : ∀ p ∈ es, p.key ≠ e.key) : subtotal (e :: es) = subtotal es := by
  have hf : es.find? (fun p => p.key == e.key) = none := by
    simpa using fresh
  cases ht : subtotal es <;> simp [subtotal, hx, ht, hf]

variable (ft : Option Bool) (r : Rates) (s : Statement)

theorem floor_pending_iff :
    floorFen ft r = none ↔ ft = none ∨
      (ft = some true ∧ (r.monthly = none ∨ r.monthly = some 0)) ∨
      (ft = some false ∧ (r.hourly = none ∨ r.hourly = some 0)) := by
  obtain ⟨m,h⟩ := r
  cases ft with
  | none => simp [floorFen]
  | some b => cases b <;> cases m <;> cases h <;> simp [floorFen]

theorem gap_pending_iff :
    gap ft r s = none ↔ floorFen ft r = none ∨ ft ≠ some s.monthly ∨
      s.entries.bind subtotal = none := by
  obtain ⟨u,l⟩ := s
  cases hm : floorFen ft r <;> cases l with
  | none => simp [gap, hm]
  | some xs => cases hw : subtotal xs <;> simp [gap, hm, hw] <;> grind

theorem gap_exact (m w : Nat) (hm : floorFen (some s.monthly) r = some m)
    (hw : s.entries.bind subtotal = some w) :
    gap (some s.monthly) r s = some (m - w) := by
  obtain ⟨u,l⟩ := s
  cases l <;> simp at hw
  simp_all [gap]

theorem meets_iff (m w : Nat) (hm : floorFen (some s.monthly) r = some m)
    (hw : s.entries.bind subtotal = some w) :
    gap (some s.monthly) r s = some 0 ↔ m ≤ w := by
  rw [gap_exact r s m w hm hw, Option.some.injEq]
  omega

theorem one_fen_short (w : Nat) (hm : floorFen (some s.monthly) r = some (w + 1))
    (hw : s.entries.bind subtotal = some w) :
    gap (some s.monthly) r s = some 1 := by
  rw [gap_exact r s _ w hm hw]
  simp

theorem excluded_cannot_fill (hx : excluded e = some true)
    (fresh : ∀ p ∈ es, p.key ≠ e.key) (u : Bool) :
    gap ft r ⟨u, some (e :: es)⟩ = gap ft r ⟨u, some es⟩ := by
  simp [gap, excluded_preserves e es hx fresh]

variable (work : Option Service) (form : Option PayForm) (paid : Statement)

theorem no_comparison (h : (applicability work).1 ≠ some true) :
    review work ft r form s paid = (none, none) := by simp [review, h]

theorem due_independent (h : (applicability work).1 = some true) :
    (review work ft r form s paid).1 = gap ft r s := by simp [review, h]

theorem paid_pending_iff :
    (review work ft r form s paid).2 = none ↔
      (applicability work).1 ≠ some true ∨ form.bind quotaBasis ≠ some true ∨
      gap ft r paid = none := by
  unfold review
  split <;> simp_all <;> grind

theorem quota_comparison (p : PayForm) (h : (applicability work).1 = some true)
    (kind : p.piecework ∨ p.commission ∨ p.otherQuotaForm)
    (quota : p.scientificReasonableQuota = some true) :
    review work ft r (some p) s paid = (gap ft r s, gap ft r paid) := by
  rcases kind with k | k | k <;> simp [review, h, quotaBasis, k, quota]

theorem conflicting_rows_pending (p : Entry) (he : e ∈ es) (hp : p ∈ es)
    (key : e.key = p.key) (conflict : e.fen ≠ p.fen ∨ excluded e ≠ excluded p) :
    subtotal es = none := by
  cases ht : subtotal es with
  | none => rfl
  | some n =>
    obtain ⟨a,ha,fa,ca,_⟩ := consistent_key e es n ht he
    obtain ⟨b,hb,fb,cb,_⟩ := consistent_key p es n ht hp
    rw [key, hb] at ha
    cases Option.some.inj ha
    exact False.elim (conflict.elim (fun h => h (fa.symm.trans fb)) (fun h => h (ca.symm.trans cb)))

theorem boundary (u : Bool) (m : Nat) (hm : floorFen (some u) r = some m) :
    ∀ w ∈ [m, m + 1],
      gap (some u) r ⟨u, some [⟨1, w, some ⟨false, false, false⟩⟩]⟩ = some 0 := by
  intro w hw
  apply (meets_iff r ⟨u, some [⟨1, w, some ⟨false, false, false⟩⟩]⟩ m w hm rfl).mpr
  simp at hw
  omega

theorem empty_statement (u : Bool) (m : Nat) (hm : floorFen (some u) r = some m) :
    gap (some u) r ⟨u, some []⟩ = some m := by
  simpa using gap_exact r ⟨u, some []⟩ m 0 hm rfl

/-! 合成回归。标准仅用于检验一分边界。 -/

example :
    let wage : Entry := ⟨1, 199999, some ⟨false, false, false⟩⟩
    let extra : Entry := ⟨2, 1, some ⟨true, false, false⟩⟩
    let night : Entry := ⟨3, 5000, some ⟨false, true, false⟩⟩
    let benefit : Entry := ⟨3, 5000, some ⟨false, false, true⟩⟩
    review (some ⟨false, true, false, none⟩) (some true) ⟨some 200000, none⟩
      (some ⟨false, false, false, none⟩) ⟨true, some [night, wage, extra, benefit, wage]⟩
      ⟨true, none⟩ = (some 1, none) := by decide

example :
    let base : Entry := ⟨1, 1000, some ⟨false, false, false⟩⟩
    let second : Entry := { base with key := 2 }
    let due : Statement := ⟨false, some [base, second]⟩
    let paid : Statement := ⟨false, some [base, { second with fen := 999 }]⟩
    let check := review (some ⟨true, false, false, none⟩) (some false) ⟨none, some 2000⟩
    check (some ⟨true, false, false, some true⟩) due paid = (some 0, some 1) ∧
    check (some ⟨false, true, false, none⟩) due paid = (some 0, none) ∧
    check (some ⟨false, true, false, some false⟩) due paid = (some 0, none) ∧
    check (some ⟨false, true, false, some true⟩) { due with monthly := true } paid =
      (none, some 1) := by decide

example :
    let a : Entry := ⟨1, 100, some ⟨false, false, false⟩⟩
    let b : Entry := { a with key := 2 }
    subtotal [a, b, { a with fen := 101 }] = none ∧
    subtotal [a, b, { a with classification := some ⟨true, true, false⟩ }] = none ∧
    subtotal [{ a with fen := 0 },
      ⟨1, 0, some ⟨false, true, false⟩⟩] = none ∧
    subtotal [{ a with classification := none }] = none ∧
    applicability none = (none, none) ∧
    applicability (some ⟨false, false, false, some false⟩) = (some false, some false) := by
  decide

theorem selected_rate (u : Bool) (m : Nat) (pos : 0 < m)
    (selected : (if u then r.monthly else r.hourly) = some m) :
    rateRule.expected (some u) r = some m := by
  change floorFen (some u) r = _
  cases u <;> simp_all [floorFen, Nat.ne_of_gt pos]

theorem monthly_exact (m : Nat) (other : Option Nat) (pos : 0 < m) :
    rateRule.expected (some true) ⟨some m, other⟩ = some m :=
  selected_rate _ true m pos rfl

theorem hourly_exact (m : Nat) (other : Option Nat) (pos : 0 < m) :
    rateRule.expected (some false) ⟨other, some m⟩ = some m :=
  selected_rate _ false m pos rfl

theorem selected_payment (u : Bool) (m : Nat) (pos : 0 < m)
    (selected : (if u then r.monthly else r.hourly) = some m)
    (normal : (applicability work).1 = some true) :
    paymentRule.expected work (some u) r form s paid =
      (if u = s.monthly then (s.entries.bind subtotal).map (m - ·) else none,
       if form.bind quotaBasis = some true ∧ u = paid.monthly
       then (paid.entries.bind subtotal).map (m - ·) else none) := by
  have hm : floorFen (some u) r = some m := selected_rate r u m pos selected
  have exact_gap (v : Statement) : gap (some u) r v =
      if u = v.monthly then (v.entries.bind subtotal).map (m - ·) else none := by
    obtain ⟨b, es⟩ := v
    cases es with
    | none => simp [gap, hm]
    | some es => cases h : subtotal es <;> by_cases hu : u = b <;> simp [gap, hm, h, hu] <;> simp_all
  by_cases hg : form.bind quotaBasis = some true <;>
    simp [paymentRule, review, normal, exact_gap, hg]

example :
    let compute := paymentRule.expected (some ⟨true, false, false, none⟩)
    let rates : Rates := ⟨some 200000, some 2000⟩
    let pay : Option PayForm := some ⟨true, false, false, some true⟩
    let month : Statement := ⟨true, some [⟨1, 199999, some ⟨false, false, false⟩⟩]⟩
    let hour : Statement := ⟨false, some [⟨1, 1999, some ⟨false, false, false⟩⟩]⟩
    compute (some true) rates pay month month = (some 1, some 1) ∧
    compute (some false) rates pay hour hour = (some 1, some 1) ∧
    compute (some false) rates pay month hour = (none, some 1) := by decide

end CnLaw.Semantics.MinimumWageComponents
