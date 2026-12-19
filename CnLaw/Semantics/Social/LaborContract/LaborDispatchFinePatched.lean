import CnLaw.Semantics.Social.LaborContract.LaborDispatchFine
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 第 92 条第 1 款罚款断崖的修法补丁模型

《劳动合同法》2012 年修正本（修正决定 2013-07-01 施行）第 92 条第 1 款：
未经许可擅自经营劳务派遣业务的，「没收违法所得，并处违法所得一倍以上五倍以下的罚款；
没有违法所得的，可以处五万元以下的罚款」。
原模型 `LaborDispatchFine.ceiling_lower_iff` 已证：违法所得 `g ∈ (0, 100 万分)`
（即 `(0 元, 1 万元)`）全区间内，倍比档罚款上限 `5·g` 严格低于无违法所得档的 5 万元上限——
违法所得 1 分时罚款上限仅 5 分，由 0 变为 1 分即发生上限断崖。

本模块按同一罚则结构在现行金融法中的成熟立法例（《商业银行法》第 73 条第 2 款、
《银行业监督管理法》第 44、45 条、《保险法》第 158–160 条、第 173 条第 2 款、
《证券投资基金法》第 119 条等的「不足 X 万元」桥接结构）建模候选修法补丁（反事实对照）：

「违反本法规定，未经许可，擅自经营劳务派遣业务的，由劳动行政部门责令停止违法行为，
没收违法所得，违法所得一万元以上的，并处违法所得一倍以上五倍以下的罚款；
没有违法所得或者违法所得不足一万元的，可以处五万元以下的罚款。」

补丁只把「违法所得不足一万元」并入定额档条件，其余原文不动：
- 没收违法所得：对任何违法所得（含不足一万元）一律保留，由没收守恒定理全称证成；
- 定额档的「可以处」性质承袭原条文无违法所得档；小额违法所得由强制倍比档转入
  可以处定额档属桥接结构的固有后果，是否接受留待立法者与法学复核；
- 阈值取 1 万元＝5 万元上限 ÷ 5 倍，恰好使两档在临界点衔接。

金额单位一律为分。
-/

namespace CnLaw.Semantics.LaborDispatchFinePatched

open CnLaw CnLaw.LawSource
open CnLaw.Semantics.LaborDispatchFine

/-- 现行法第 92 条第 1 款原文（2012 年修正，修正决定 2013-07-01 施行）。 -/
@[legal_source] def art92p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_018", "2012-12-28", 92, "1"⟩
  quotation := "违反本法规定，未经许可，擅自经营劳务派遣业务的，由劳动行政部门责令停止违法行为，没收违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得的，可以处五万元以下的罚款。"

/-- 补丁临界点：违法所得不足 1 万元（100 万分）适用定额档；达到 1 万元起适用倍比档。 -/
@[legal_auxiliary "补丁阈值常量（1 万元 = 5 万元上限 ÷ 5 倍），系算术参数"]
def patchedThresholdFen : Nat := 1_000_000

/-- 补丁后的罚则表（反事实结构）：
`noGainDiscretionary` 无违法所得（可以处 5 万元以下，无没收）；
`smallGainDiscretionary` 小额违法所得（可以处 5 万元以下 + 没收）；
`proportional` 倍比档（并处 g 至 5g + 没收）。
三个构造器均携带金额参数，属罚则数据结构而非条文枚举词项。 -/
@[legal_model, legal_non_action] inductive PatchedTerms where
  | noGainDiscretionary (capFen : Nat)
  | smallGainDiscretionary (capFen : Nat) (confiscationFen : Nat)
  | proportional (minFen : Nat) (maxFen : Nat) (confiscationFen : Nat)
  deriving DecidableEq, Repr

attribute [legal_auxiliary "罚则数据结构的档位构造器，金额为参数，非条文枚举词项"] PatchedTerms.noGainDiscretionary
attribute [legal_auxiliary "罚则数据结构的档位构造器，金额为参数，非条文枚举词项"] PatchedTerms.smallGainDiscretionary
attribute [legal_auxiliary "罚则数据结构的档位构造器，金额为参数，非条文枚举词项"] PatchedTerms.proportional

namespace PatchedTerms

/-- 罚款上限。 -/
@[legal_auxiliary "罚则结构的罚款上限投影"]
def ceiling : PatchedTerms → Nat
  | .noGainDiscretionary cap => cap
  | .smallGainDiscretionary cap _ => cap
  | .proportional _ upper _ => upper

/-- 没收额；无违法所得档为 0。 -/
@[legal_auxiliary "罚则结构的没收额投影"]
def confiscation : PatchedTerms → Nat
  | .noGainDiscretionary _ => 0
  | .smallGainDiscretionary _ c => c
  | .proportional _ _ c => c

/-- 强制最低罚款额；两个裁量档（可以处）为 0。 -/
@[legal_auxiliary "罚则结构的强制最低额投影；裁量档为 0"]
def minimum : PatchedTerms → Nat
  | .noGainDiscretionary _ => 0
  | .smallGainDiscretionary _ _ => 0
  | .proportional lower _ _ => lower

end PatchedTerms

/-- 候选修法补丁的罚则函数（反事实结构，非现行法）。
没收违法所得一律保留；小额违法所得转入可以处定额档。 -/
@[legal_model] def schedulePatched : LegalModel (Nat → PatchedTerms) :=
  ⟨{ source := art92p1
     methods := [.literal]
     conclusion := "候选修法补丁（反事实）：违法所得不足一万元的并入定额档，其余沿用倍比档；没收违法所得一律保留。"
     scopeNote := "仅作修法建议的算术对照，非现行法；是否采纳与立法定性留待法学复核。"
     externalFacts := ["违法所得已依法核定。"] },
   fun gainFen =>
     if gainFen = 0 then .noGainDiscretionary 5_000_000
     else if gainFen < patchedThresholdFen then .smallGainDiscretionary 5_000_000 gainFen
     else .proportional gainFen (5 * gainFen) gainFen⟩

/-- 原模型 `LaborDispatchFine.Terms` 的没收额投影，仅用于对照。 -/
@[legal_auxiliary "原模型 Terms 的没收字段提取，仅用于对照"]
def originalConfiscation : Terms → Nat
  | .discretionary _ => 0
  | .fineAndConfiscation _ _ c => c

/-- 没收守恒：补丁对任何正违法所得一律没收其全额，与原条文及现行金融法立法例一致。 -/
theorem patched_confiscation_preserved (g : Nat) (h : 0 < g) :
    (schedulePatched.expected g).confiscation = g := by
  unfold schedulePatched PatchedTerms.confiscation
  by_cases hz : g = 0
  · subst g
    simp at h
  · by_cases hl : g < patchedThresholdFen
    · simp [hz, hl]
    · simp [hz, hl]

/-- 没收构造不变：补丁与原条文对同一正违法所得的没收额相同。 -/
theorem patched_confiscation_matches_original (g : Nat) (h : 0 < g) :
    (schedulePatched.expected g).confiscation = originalConfiscation (schedule g) := by
  rw [patched_confiscation_preserved g h]
  unfold schedule originalConfiscation
  have hz : g ≠ 0 := Nat.ne_of_gt h
  simp [hz]

/-- 全称下限保持：补丁后任意违法所得的罚款上限都不低于无违法所得档的 5 万元上限。 -/
theorem patched_ceiling_floor (g : Nat) :
    5_000_000 ≤ (schedulePatched.expected g).ceiling := by
  unfold schedulePatched PatchedTerms.ceiling
  by_cases hz : g = 0
  · simp [hz]
  · by_cases hl : g < patchedThresholdFen
    · simp [hz, hl]
    · simp [hz, hl]
      unfold patchedThresholdFen at *
      omega

/-- 断崖消除：补丁后不存在任何违法所得使罚款上限低于无违法所得（`g = 0`）时的上限。 -/
theorem patched_eliminates_cliff (g : Nat) :
    ¬ (schedulePatched.expected g).ceiling < (schedulePatched.expected 0).ceiling := by
  have h0 : (schedulePatched.expected 0).ceiling = 5_000_000 := by
    unfold schedulePatched PatchedTerms.ceiling
    simp
  rw [h0]
  exact Nat.not_lt_of_ge (patched_ceiling_floor g)

/-- 原条文倒挂区间在补丁下全部恢复至 5 万元上限：原模型证得
`(schedule g).ceiling < (schedule 0).ceiling ↔ 0 < g ∧ g < 100 万`，
补丁恰在该区间把上限恢复为 5 万元。 -/
theorem patched_restores_inverted_interval (g : Nat)
    (hInv : (schedule g).ceiling < (schedule 0).ceiling) :
    (schedulePatched.expected g).ceiling = 5_000_000 := by
  have hg : 0 < g ∧ g < 1_000_000 := (ceiling_lower_iff g).mp hInv
  unfold schedulePatched PatchedTerms.ceiling
  have hz : g ≠ 0 := Nat.ne_of_gt hg.1
  have hl : g < patchedThresholdFen := by
    unfold patchedThresholdFen
    exact hg.2
  simp [hz, hl]

/-- 补丁后罚款上限对违法所得单调不减：违法所得越高，罚款上限不降低。 -/
theorem patched_ceiling_monotone {g₁ g₂ : Nat} (h : g₁ ≤ g₂) :
    (schedulePatched.expected g₁).ceiling ≤ (schedulePatched.expected g₂).ceiling := by
  unfold schedulePatched PatchedTerms.ceiling
  by_cases hz₁ : g₁ = 0 <;> by_cases hz₂ : g₂ = 0
  · simp [hz₁, hz₂]
  · subst g₁
    by_cases h2 : g₂ < patchedThresholdFen
    · simp [hz₂, h2]
    · simp [hz₂, h2]
      unfold patchedThresholdFen at *
      omega
  · subst g₂
    omega
  · by_cases h1 : g₁ < patchedThresholdFen <;> by_cases h2 : g₂ < patchedThresholdFen
    · simp [hz₁, hz₂, h1, h2]
    · simp [hz₁, hz₂, h1, h2]
      unfold patchedThresholdFen at *
      omega
    · unfold patchedThresholdFen at *
      omega
    · simp [hz₁, hz₂, h1, h2]
      omega

/-- 临界衔接（全称）：不超过阈值的一切违法所得，罚款上限恒为 5 万元，
即定额档与倍比档在临界点无缝相接。 -/
theorem patched_ceiling_flat_through_threshold (g : Nat) (h : g ≤ patchedThresholdFen) :
    (schedulePatched.expected g).ceiling = 5_000_000 := by
  unfold schedulePatched PatchedTerms.ceiling
  by_cases hz : g = 0
  · simp [hz]
  · by_cases hl : g < patchedThresholdFen
    · simp [hz, hl]
    · simp [hz, hl]
      unfold patchedThresholdFen at *
      omega

/-- 补丁与原条文罚款上限的差集边界：仅在 `(0, 100 万分)` 上不同，其余一致。 -/
theorem patched_ceiling_differs_iff (g : Nat) :
    (schedulePatched.expected g).ceiling ≠ (schedule g).ceiling ↔
      0 < g ∧ g < patchedThresholdFen := by
  unfold schedulePatched PatchedTerms.ceiling
  by_cases hz : g = 0
  · subst g
    unfold schedule Terms.ceiling
    simp [patchedThresholdFen]
  by_cases hl : g < patchedThresholdFen
  · constructor
    · intro _
      exact ⟨Nat.pos_of_ne_zero hz, hl⟩
    · intro _
      unfold schedule Terms.ceiling
      simp [hz, hl]
      unfold patchedThresholdFen at *
      omega
  · constructor
    · intro hneq
      have heq : (schedulePatched.expected g).ceiling = (schedule g).ceiling := by
        unfold schedulePatched schedule PatchedTerms.ceiling Terms.ceiling
        simp [hz, hl]
      exact False.elim (hneq heq)
    · intro hgt
      exact False.elim (hl hgt.2)

/-- 阈值及以上：完整构造恒为倍比档 `proportional g (5·g) g`——
强制并处最低 g、上限 5g、没收 g。该定理在陈述层面把「阈值 `<` 误写为 `≤`」的
变异拒之门外：错版在 g = 阈值处给出 `smallGainDiscretionary`，与本定理相悖。 -/
theorem patched_proportional_construct (g : Nat) (h : patchedThresholdFen ≤ g) :
    schedulePatched.expected g = .proportional g (5 * g) g := by
  unfold schedulePatched
  have hz : g ≠ 0 := by unfold patchedThresholdFen at h; omega
  have hl : ¬ g < patchedThresholdFen := Nat.not_lt_of_ge h
  simp [hz, hl]

/-- 阈值及以上：强制最低罚款额恰为违法所得 g（倍比档并处下限），不为 0。 -/
theorem patched_minimum_above_threshold (g : Nat) (h : patchedThresholdFen ≤ g) :
    (schedulePatched.expected g).minimum = g := by
  rw [patched_proportional_construct g h]
  simp [PatchedTerms.minimum]

/-- 正小额违法所得：完整构造为裁量档 `smallGainDiscretionary 5_000_000 g`——
可零罚（可以处）、上限 5 万元、没收 g。 -/
theorem patched_small_gain_construct (g : Nat) (h : 0 < g ∧ g < patchedThresholdFen) :
    schedulePatched.expected g = .smallGainDiscretionary 5_000_000 g := by
  unfold schedulePatched
  have hz : g ≠ 0 := Nat.ne_of_gt h.1
  simp [hz, h.2]

/-- 正小额违法所得：裁量档可零罚，强制最低额为 0。 -/
theorem patched_minimum_small_gain (g : Nat) (h : 0 < g ∧ g < patchedThresholdFen) :
    (schedulePatched.expected g).minimum = 0 := by
  rw [patched_small_gain_construct g h]
  simp [PatchedTerms.minimum]

/-- 对照算例（具体输入）：违法所得 1 分时，原条文罚款上限 5 分，补丁后上限恢复为
5 万元且没收 1 分；恰不足 1 万元与恰为 1 万元时上限同为 5 万元且没收全额；
2 万元时补丁与原条文同为倍比档（上限 10 万元）。 -/
theorem patched_acceptance :
    (schedule 1).ceiling = 5 ∧
    (schedulePatched.expected 1).ceiling = 5_000_000 ∧
    (schedulePatched.expected 1).confiscation = 1 ∧
    (schedulePatched.expected (patchedThresholdFen - 1)).ceiling = 5_000_000 ∧
    (schedulePatched.expected (patchedThresholdFen - 1)).confiscation = patchedThresholdFen - 1 ∧
    (schedulePatched.expected patchedThresholdFen).ceiling = 5_000_000 ∧
    (schedulePatched.expected patchedThresholdFen).confiscation = patchedThresholdFen ∧
    (schedulePatched.expected (2 * patchedThresholdFen)).ceiling = 10_000_000 := by
  constructor
  · unfold schedule Terms.ceiling
    decide
  constructor
  · unfold schedulePatched PatchedTerms.ceiling
    have h1 : 1 < patchedThresholdFen := by unfold patchedThresholdFen; omega
    have hz : 1 ≠ 0 := by omega
    simp [hz, h1]
  constructor
  · unfold schedulePatched PatchedTerms.confiscation
    have h1 : 1 < patchedThresholdFen := by unfold patchedThresholdFen; omega
    have hz : 1 ≠ 0 := by omega
    simp [hz, h1]
  constructor
  · unfold schedulePatched PatchedTerms.ceiling
    have h1 : patchedThresholdFen - 1 < patchedThresholdFen := by
      unfold patchedThresholdFen
      omega
    have hz : patchedThresholdFen - 1 ≠ 0 := by unfold patchedThresholdFen; omega
    simp [hz, h1]
  constructor
  · unfold schedulePatched PatchedTerms.confiscation
    have h1 : patchedThresholdFen - 1 < patchedThresholdFen := by
      unfold patchedThresholdFen
      omega
    have hz : patchedThresholdFen - 1 ≠ 0 := by unfold patchedThresholdFen; omega
    simp [hz, h1]
  constructor
  · unfold schedulePatched PatchedTerms.ceiling
    have hz : patchedThresholdFen ≠ 0 := by unfold patchedThresholdFen; omega
    have h2 : ¬ patchedThresholdFen < patchedThresholdFen := Nat.lt_irrefl _
    simp [hz, h2]
    unfold patchedThresholdFen
    omega
  constructor
  · unfold schedulePatched PatchedTerms.confiscation
    have hz : patchedThresholdFen ≠ 0 := by unfold patchedThresholdFen; omega
    have h2 : ¬ patchedThresholdFen < patchedThresholdFen := Nat.lt_irrefl _
    simp [hz, h2]
  · unfold schedulePatched PatchedTerms.ceiling
    have hz : 2 * patchedThresholdFen ≠ 0 := by unfold patchedThresholdFen; omega
    have h3 : ¬ 2 * patchedThresholdFen < patchedThresholdFen := by unfold patchedThresholdFen; omega
    simp [hz, h3]
    unfold patchedThresholdFen
    omega

end CnLaw.Semantics.LaborDispatchFinePatched
