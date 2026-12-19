import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Procedural.CivilProcedure.CourtFees

/-!
普通民事财产案件的上诉预交清单与受理费减半核算，分别对应两个观察时点。
国务院令第481号（2007-04-01施行）https://www.court.gov.cn/jianshe/xiangqing/5092.html
民诉法解释（2022年修正）https://ipc.court.gov.cn/zh-cn/news/view-6228.html
-/
namespace CnLaw.Semantics.CourtFees.PropertyFeeReview

open CnLaw

@[legal_source] def disputedPart : LawSource.SourceText where
  provision := ⟨.registered "1555", "2007-04-01", 17, "1"⟩
  quotation := "对财产案件提起上诉的，按照不服一审判决部分的上诉请求数额交纳案件受理费。"

@[legal_source] def advance : LawSource.SourceText where
  provision := ⟨.registered "1555", "2007-04-01", 22, "2"⟩
  quotation := "上诉案件的案件受理费由上诉人向人民法院提交上诉状时预交。双方当事人都提起上诉的，分别预交。上诉人在上诉期内未预交诉讼费用的，人民法院应当通知其在7日内预交。"

@[legal_source] def parties : LawSource.SourceText where
  provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
    "2022-04-10", 202, "1"⟩
  quotation := "原告、被告、第三人分别上诉的，按照上诉请求分别预交二审案件受理费。"

/-- 同一方的一组上诉人。共同请求额须独立核定，避免把重合的请求相加。
    各人一项，金额缺失仍保留位置。 -/
@[legal_model] structure Appeals where
  joint : Bool
  jointFen : Option Nat
  individualFen : List (Option Nat)

@[legal_model] def deposits : LegalModel (List Appeals → List (Option Rat)) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
       "2022-04-10", 202, "2"⟩,
       "同一方多人共同上诉的，只预交一份二审案件受理费；分别上诉的，按照上诉请求分别预交二审案件受理费。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨parties, .relatedProvision, "不同主体分别上诉各自预交。"⟩,
       ⟨disputedPart, .relatedProvision, "每份只看不服部分。"⟩,
       ⟨advance, .relatedProvision, "双方均上诉时保留各方的预交项。"⟩]
     conclusion := "共同上诉按共同请求计一份，分别上诉逐份计价，金额缺失保留待核项。"
     scopeNote := "仅核算应预交的普通财产案件，预交义务另核，包括追索劳动报酬可不预交等例外。"
     externalFacts := ["同一方共同或分别上诉的分组及对应不服部分金额（分）。"] },
   fun groups => groups.flatMap fun g =>
     (if g.joint then [g.jointFen] else g.individualFen).map
       (fun x => acceptance none (.appeal x))⟩

theorem separate_parties (xs ys : List Appeals) :
    deposits.expected (xs ++ ys) = deposits.expected xs ++ deposits.expected ys := by
  simp [deposits]

theorem joint_one (x : Option Nat) (xs : List (Option Nat)) :
    deposits.expected [⟨true, x, xs⟩] = [x.map (yuan ∘ property)] := rfl

theorem individual_count (x : Option Nat) (xs : List (Option Nat)) :
    (deposits.expected [⟨false, x, xs⟩]).length = xs.length ∧
    (none ∈ deposits.expected [⟨false, x, xs⟩] ↔ none ∈ xs) := by
  simp [deposits, acceptance]

@[legal_source] def settlement : LawSource.SourceText where
  provision := ⟨.registered "1555", "2007-04-01", 15, "1"⟩
  quotation := "以调解方式结案或者当事人申请撤诉的，减半交纳案件受理费。"

@[legal_source] def simplified : LawSource.SourceText where
  provision := ⟨.registered "1555", "2007-04-01", 16, "1"⟩
  quotation := "适用简易程序审理的案件减半交纳案件受理费。"

@[legal_model] structure Grounds where
  mediationClosed : Bool
  withdrawalApplied : Bool
  summaryProcedure : Bool

/-- 以每份未减的全额为输入。上诉时可直接使用预交清单中对应的一项。 -/
@[legal_model] def charge : LegalModel (Grounds → Option Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
       "2022-04-10", 206, "1"⟩, "人民法院决定减半收取案件受理费的，只能减半一次。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨settlement, .relatedProvision, "调解结案或申请撤诉。"⟩,
       ⟨simplified, .relatedProvision, "简易程序审理。"⟩]
     conclusion := "所列事由至少一项成立时从全额减半一次，均不成立时保持全额。"
     scopeNote := "核对法定计费结果，不推定法院已作决定，不含其他减免、退补或费用负担。"
     externalFacts := ["同一笔全额及各事由适用事实已核定，申请撤诉不含按撤诉处理。"] },
   fun g full => if g.mediationClosed || g.withdrawalApplied || g.summaryProcedure
     then full.map (· / 2) else full⟩

theorem missing_iff (g : Grounds) (fee : Option Rat) :
    charge.expected g fee = none ↔ fee = none := by
  simp only [charge]
  split <;> simp

theorem once (g : Grounds) (fee : Option Rat) :
    charge.expected g fee =
      if g.mediationClosed = true ∨ g.withdrawalApplied = true ∨ g.summaryProcedure = true
      then fee.map (· / 2) else fee := by
  simp [charge, or_assoc]

theorem summary_withdrawal (m : Bool) (x : Nat) :
    charge.expected ⟨m, true, true⟩ (acceptance (some x) .first) =
      some (yuan (property x) / 2) := by simp [charge, acceptance]

theorem appeal_withdrawal (x : Option Nat) (xs : List (Option Nat)) :
    (deposits.expected [⟨true, x, xs⟩]).map (charge.expected ⟨false, true, false⟩) =
      [x.map fun n => yuan (property n) / 2] := by
  cases x <;> rfl

/-- 全额以十万分之一元表示。折半后每整分对应原始单位 2000 个。 -/
@[legal_auxiliary "将十万分之一元折半后换算成整分的整除条件，用于第二档费用证明。"]
theorem whole_fen_iff (units : Nat) :
    (∃ n : Nat, yuan units / 2 = (n : Rat) / 100) ↔ 2000 ∣ units := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, Rat.natCast_inj.mp ?_⟩
    calc
      (units : Rat) = yuan units / 2 * 2 * 100000 := by
        rw [Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)]
        exact (Rat.div_mul_cancel (by decide)).symm
      _ = (n : Rat) / 100 * (100 * 2000) := by
        rw [h, Rat.mul_assoc, show (2 : Rat) * 100000 = 100 * 2000 by decide +kernel]
      _ = ((2000 * n : Nat) : Rat) := by
        rw [← Rat.mul_assoc, Rat.div_mul_cancel (by decide : (100 : Rat) ≠ 0),
          Nat.mul_comm, Rat.natCast_mul]
        rfl
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have h : ((2000 * n : Nat) : Rat) = (n : Rat) / 100 * 2 * 100000 := by
      rw [Rat.mul_assoc, show (2 : Rat) * 100000 = 100 * 2000 by decide +kernel,
        ← Rat.mul_assoc, Rat.div_mul_cancel (by decide : (100 : Rat) ≠ 0),
        Nat.mul_comm, Rat.natCast_mul]
      rfl
    rw [yuan, h, Rat.mul_div_cancel (by decide : (100000 : Rat) ≠ 0),
      Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)]

/-- 第二档内超出一万元的部分每满 80 分，减半后的费用恰增一分。 -/
theorem second_band_fen (x : Nat) (lo : 1_000_000 < x) (hi : x ≤ 10_000_000) :
    (∃ n : Nat, charge.expected ⟨false, true, true⟩ (acceptance (some x) .first) =
      some ((n : Rat) / 100)) ↔ 80 ∣ x - 1_000_000 := by
  simp only [summary_withdrawal, Option.some.injEq, whole_fen_iff,
    property_tiers, ite_eq_right (Nat.not_le.mpr lo), ite_eq_left hi]
  omega

example :
    (¬ ∃ n : Nat, yuan (property 1000001) / 2 = (n : Rat) / 100) ∧
    yuan (property 1000080) / 2 = 2501 / 100 := by
  rw [whole_fen_iff]
  decide +kernel

example :
    deposits.expected [⟨true, some 1000000, [some 500000, some 500000]⟩] = [some 50] ∧
    deposits.expected [⟨false, some 1000000, [some 500000, some 500000]⟩] =
      [some 50, some 50] ∧
    deposits.expected [⟨true, none, [some 500000, some 500000]⟩, ⟨false, none, [none, some 0]⟩] =
      [none, none, some 50] := by decide +kernel

example :
    charge.expected ⟨false, false, false⟩ (some 50) = some 50 ∧
    charge.expected ⟨true, false, false⟩ (some 50) = some 25 ∧
    charge.expected ⟨false, true, true⟩ (acceptance (some 1000001) .first) =
      some (200001 / 8000) ∧
    charge.expected ⟨false, true, false⟩ (acceptance (some 50000000) (.appeal (some 10000000))) =
      some 1150 := by decide +kernel

theorem individual_exact (x : Option Nat) (xs : List (Option Nat)) :
    deposits.expected [⟨false, x, xs⟩] = xs.map (Option.map (yuan ∘ property)) := by
  simp [deposits, acceptance, Function.comp_def]

theorem groups_exact (gs : List Appeals) :
    deposits.expected gs = gs.flatMap (fun g =>
      (if g.joint then [g.jointFen] else g.individualFen).map
        (Option.map (yuan ∘ property))) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [show g :: gs = [g] ++ gs from rfl, separate_parties, ih]
    rcases g with ⟨j, x, xs⟩
    cases j
    · simp [individual_exact]
    · simp [joint_one]

example : deposits.expected [⟨false, none, [some 1000000, none, some 2000000]⟩] =
    [some 50, none, some 300] := by decide +kernel

end CnLaw.Semantics.CourtFees.PropertyFeeReview
