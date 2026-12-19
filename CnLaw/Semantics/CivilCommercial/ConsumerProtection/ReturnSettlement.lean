import CnLaw.Semantics.CivilCommercial.ConsumerProtection.ImplementationObligations

/-!
# 退货时一次退清与累计退足

《中华人民共和国消费者权益保护法实施条例》第18条第2款，国务院令第778号，
2024年3月15日公布，2024年7月1日起施行。
https://www.mee.gov.cn/zcwj/gwywj/202403/t20240320_1068830.shtml

对同一退货义务，按实际履行顺序列出截至核对时已确认的各次退款（分）。
一次履行涉及多个支付渠道时，先由外部核实哪些入账属于同一次履行。
零元记录没有转移款项。空表表示确认尚无退款，缺表表示记录不全。
-/

namespace CnLaw.Semantics.CivilCommercial.ConsumerProtection.ReturnSettlement
open CnLaw CnLaw.Organization ImplementationObligations

@[legal_auxiliary "从依次列出的金额中读取首个正数，没有正数时返回零"]
def firstPositive : List Nat → Nat
  | [] => 0
  | 0 :: rest => firstPositive rest
  | (n + 1) :: _ => n + 1

@[legal_auxiliary "非负数列的首个正数不超过总和"]
theorem first_le_sum (xs : List Nat) : firstPositive xs ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons n xs ih =>
    cases n with
    | zero => simpa [firstPositive] using ih
    | succ n => simp [firstPositive]

/-- 输出退货义务依据的核对结果，另在适用且证据齐备时给出（首次缺口，累计缺口）。 -/
@[legal_model] def returnSettlement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Option Nat → Option Nat → Option (List Nat) → FactStatus × Option (Nat × Nat)) :=
  ⟨{ source := .inEdition ⟨"consumer_protection_impl", "2024-03-15"⟩ (ArticleId.ordinary 18) "2"
        "经营者依照国家有关规定或者与消费者约定履行退货义务的，应当按照发票等购货凭证或者服务单据上显示的价格一次性退清相关款项。经营者能够证明消费者实际支付的价格与发票等购货凭证或者服务单据上显示的价格不一致的，按照消费者实际支付的价格退清相关款项。"
     methods := [.literal]
     conclusion := "经营者依国家有关规定或约定履行退货义务时，分别核算首次和累计退款距应退价款的缺口。"
     scopeNote := "只计算不足部分，超额时缺口为零。未判断逾期、超付处理、退货权成立或预付款解约。"
     assumptions := ["第二句改变计价依据，沿用第一句的一次性要求。一次履行按外部归并后的记录核对。"]
     externalFacts := ["经营者身份、依国家有关规定或与消费者约定履行退货义务的事实、经营者证明差价的状态、凭证价、实付价和按次退款记录（分）。"] },
   fun operator statutory agreed proven invoice actual payments =>
     let applies := operator.and (statutory.or agreed)
     let due := if proven = .negated then invoice else refundPrice.expected proven invoice actual
     (applies, match applies, due, payments with
       | .established, some price, some xs =>
         some (price - firstPositive xs, price - xs.sum)
       | _, _, _ => none)⟩

theorem applies_iff (o s a p : FactStatus) (i x : Option Nat) (r : Option (List Nat)) :
    (returnSettlement.expected o s a p i x r).1 = .established ↔
      o = .established ∧ (s = .established ∨ a = .established) := by
  simp [returnSettlement, FactStatus.and_eq_established_iff, or_eq_established_iff]

theorem no_basis_no_amount (o s a p : FactStatus) (i x : Option Nat) (r : Option (List Nat))
    (h : o.and (s.or a) ≠ .established) :
    (returnSettlement.expected o s a p i x r).2 = none := by
  cases he : o.and (s.or a) <;> simp_all [returnSettlement]

theorem missing_records (o s a p : FactStatus) (i x : Option Nat) :
    (returnSettlement.expected o s a p i x none).2 = none := by
  simp [returnSettlement]

theorem missing_invoice (p : FactStatus) (x : Option Nat) (r : Option (List Nat)) :
    (returnSettlement.expected .established .established .negated p none x r).2 = none := by
  cases p <;> rfl

theorem uncertain_difference (i x : Nat) (h : i ≠ x) (xs : List Nat) :
    (returnSettlement.expected .established .established .negated .undetermined
      (some i) (some x) (some xs)).2 = none := by
  simp [returnSettlement, FactStatus.and, FactStatus.or, refund_price_unknown_different i x h.symm]

theorem invoice_basis (i : Nat) (x : Option Nat) (xs : List Nat) (s : FactStatus) :
    (returnSettlement.expected .established s .established .negated
      (some i) x (some xs)).2 = some (i - firstPositive xs, i - xs.sum) := by
  cases s <;> rfl

theorem proven_difference (i x : Nat) (h : x ≠ i) (xs : List Nat) (a : FactStatus) :
    (returnSettlement.expected .established .established a .established
      (some i) (some x) (some xs)).2 = some (x - firstPositive xs, x - xs.sum) := by
  simp [returnSettlement, FactStatus.and, FactStatus.or, refund_price_proved_different i x h]

/-- 后续补足不会消除首次少退的事实。 -/
theorem split_refund (i n : Nat) (rest : List Nat) (h : n + 1 < i)
    (paid : i ≤ n + 1 + rest.sum) :
    (returnSettlement.expected .established .negated .established .negated
      (some i) none (some ((n + 1) :: rest))).2 = some (i - (n + 1), 0) ∧
      0 < i - (n + 1) := by
  rw [invoice_basis]
  simp [firstPositive, Nat.sub_eq_zero_of_le paid, Nat.sub_pos_of_lt h]

/-- 任意可计算的结果中，累计缺口都不会超过首次缺口。 -/
theorem balance_le_initial (o s a p : FactStatus) (i x : Option Nat)
    (r : Option (List Nat)) (initial balance : Nat)
    (h : (returnSettlement.expected o s a p i x r).2 = some (initial, balance)) :
    balance ≤ initial := by
  simp only [returnSettlement] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact Nat.sub_le_sub_left (first_le_sum _) _
  · contradiction

theorem missing_actual (i : Nat) (p : FactStatus) (h : p ≠ .negated) (xs : List Nat) :
    (returnSettlement.expected .established .established .negated p
      (some i) none (some xs)).2 = none := by
  cases p <;> first | rfl | contradiction

theorem equal_prices (i : Nat) (p : FactStatus) (xs : List Nat) :
    (returnSettlement.expected .established .established .negated p
      (some i) (some i) (some xs)).2 = some (i - firstPositive xs, i - xs.sum) := by
  cases p <;> simp [returnSettlement, FactStatus.and, FactStatus.or, refundPrice]

theorem single_payment_iff (i n : Nat) (x : Option Nat) :
    (returnSettlement.expected .established .negated .established .negated
      (some i) x (some [n])).2 = some (0, 0) ↔ i ≤ n := by
  rw [invoice_basis]
  cases n <;> simp [firstPositive, Nat.sub_eq_zero_iff_le]

-- 结算与计价必须指向同一版本、条款和原文。
example : returnSettlement.reading.source = refundPrice.reading.source := by rfl

-- 同一笔价款，分别改变证据、退款次数和适用依据。金额均为分。
example : returnSettlement.expected .established .established .negated .negated
    (some 100) (some 80) (some [0, 80, 20]) = (.established, some (20, 0)) := by rfl

example : returnSettlement.expected .established .negated .established .established
    (some 100) (some 80) (some [80]) = (.established, some (0, 0)) := by rfl

example : returnSettlement.expected .established .established .negated .established
    (some 80) (some 100) (some [99]) = (.established, some (1, 1)) := by rfl

example : returnSettlement.expected .established .negated .negated .negated
    (some 100) (some 80) (some []) = (.negated, none) := by rfl

example : returnSettlement.expected .established .negated .undetermined .negated
    (some 100) (some 80) (some []) = (.undetermined, none) := by rfl

example : returnSettlement.expected .established .established .undetermined .negated
    (some 1) none (some []) = (.established, some (1, 1)) := by rfl

example : returnSettlement.expected .established .established .negated .undetermined
    (some 0) (some 0) (some []) = (.established, some (0, 0)) := by rfl

/-- 对所有退货依据逐项核算。凭证价缺失时，无法核对已证价差。 -/
theorem settlement_exact (o s a p : FactStatus) (i x : Option Nat)
    (r : Option (List Nat)) :
    let price := match i, p, x with
      | none, _, _ => none
      | some v, .negated, _ => some v
      | some _, .established, some paid => some paid
      | some v, .undetermined, some paid => if paid = v then some v else none
      | _, _, _ => none
    (returnSettlement.expected o s a p i x r).2 =
      if o = .established ∧ (s = .established ∨ a = .established) then
        match price, r with
        | some v, some xs => some (v - firstPositive xs, v - xs.sum)
        | _, _ => none
      else none := by
  intro price
  have hp : (if p = .negated then i else refundPrice.expected p i x) = price := by
    unfold price
    cases i <;> cases p <;> cases x <;> simp [refundPrice] <;>
      exact fun h => h.symm
  have app := applies_iff o s a p i x r
  change o.and (s.or a) = .established ↔ _ at app
  by_cases h : o.and (s.or a) = .established
  · rw [ite_eq_left (app.mp h)]
    simp only [returnSettlement, h, hp]
    cases price <;> cases r <;> rfl
  · rw [ite_eq_right (mt app.mpr h)]
    exact no_basis_no_amount o s a p i x r h

example : (returnSettlement.expected .established .negated .established .established
    (some 120) (some 90) (some [40, 50])).2 = some (50, 0) ∧
    (returnSettlement.expected .established .negated .established .established
    (some 90) (some 120) (some [40, 50])).2 = some (80, 30) := by decide

/-- 第一项如实保留证据的三种状态，金额材料不改变退货依据。 -/
theorem basis_exact (o s a p : FactStatus) (i x : Option Nat) (r : Option (List Nat)) :
    (returnSettlement.expected o s a p i x r).1 = o.and (s.or a) := rfl

theorem basis_negated_iff (o s a p : FactStatus) (i x : Option Nat) (r : Option (List Nat)) :
    (returnSettlement.expected o s a p i x r).1 = .negated ↔
      o = .negated ∨ (s = .negated ∧ a = .negated) := by
  rw [basis_exact]
  cases o <;> cases s <;> cases a <;> decide

example : returnSettlement.expected .undetermined .negated .established .negated
    (some 100) none (some []) = (.undetermined, none) ∧
    returnSettlement.expected .negated .negated .established .negated
    (some 100) none (some []) = (.negated, none) := by decide

end CnLaw.Semantics.CivilCommercial.ConsumerProtection.ReturnSettlement
