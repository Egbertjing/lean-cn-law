import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Criminal.Sentencing.FixedTermCombination

/-! Art. 69 for several offences adjudicated before sentence is pronounced.
Input components are individual sentences already pronounced, in full months.
Principal and additional sentences have separate execution rules. -/
namespace CnLaw.Semantics.CriminalPenaltyCombination
open CriminalLaw

open CnLaw

/- 刑法修正案（十二）后文本，2024-03-01 施行。原文见 corpus/criminal_law_general.md。 -/

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", 38, "1"⟩
  quotation := "管制的期限，为三个月以上二年以下。"

@[legal_source] def art42 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", 42, "1"⟩
  quotation := "拘役的期限，为一个月以上六个月以下。"

@[legal_source] def art45 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", 45, "1"⟩
  quotation := "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。"

@[legal_source] def art69p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", 69, "1"⟩
  quotation := "判决宣告以前一人犯数罪的，除判处死刑和无期徒刑的以外，应当在总和刑期以下、数刑中最高刑期以上，酌情决定执行的刑期，但是管制最高不能超过三年，拘役最高不能超过一年，有期徒刑总和刑期不满三十五年的，最高不能超过二十年，总和刑期在三十五年以上的，最高不能超过二十五年。"

@[legal_source] def art69p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", 69, "2"⟩
  quotation := "数罪中有判处有期徒刑和拘役的，执行有期徒刑。数罪中有判处有期徒刑和管制，或者拘役和管制的，有期徒刑、拘役执行完毕后，管制仍须执行。"

@[legal_source] def art69p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", 69, "3"⟩
  quotation := "数罪中有判处附加刑的，附加刑仍须执行，其中附加刑种类相同的，合并执行，种类不同的，分别执行。"

@[legal_source] def art99 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", 99, "1"⟩
  quotation := "本法所称以上、以下、以内，包括本数。"


@[legal_auxiliary "第69条死刑执行方式的两种形态标记，不表示具体案件是否判处死刑"]
inductive CapitalMode where | immediate | suspended deriving DecidableEq, Repr
@[legal_auxiliary "主刑种类的纯数据结构，不含具体罪名或刑期事实"]
inductive Principal where
  | fixed (months : Nat) | detention (months : Nat) | control (months : Nat)
  | life | death (mode : CapitalMode)
  deriving DecidableEq, Repr

@[legal_auxiliary "附加刑种类的纯数据结构，不表示具体附加刑是否判处"]
inductive AdditionalKind where | fine | rightsDeprivation | confiscation | deportation
  deriving DecidableEq, Repr

/-- The concrete order (e.g. which right/property and amount) remains linked
to its judicial source. Deportation here is an ancillary order under Art. 35. -/
@[legal_auxiliary "附加刑记录的字段容器，具体标的与数额由调用方核实"]
structure Additional where
  kind : AdditionalKind
  orderId : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "数罪并罚输入的刑期记录容器，不含罪名事实"]
structure CountSentence where
  principal : Option Principal
  additional : List Additional
  deriving Repr

@[legal_model] def validPrincipal : Principal → Bool
  | .fixed n => decide (6 ≤ n ∧ n ≤ 180)
  | .detention n => decide (1 ≤ n ∧ n ≤ 6)
  | .control n => decide (3 ≤ n ∧ n ≤ 24)
  | .life | .death _ => true

@[legal_model] def validPrincipalModel : LegalModel (Principal → Bool) :=
  ⟨{ source := art42
     methods := [.literal, .systematic]
     conclusion := "按整月核对单罪拘役一至六月、普通有期徒刑六至一百八十月、管制三至二十四月。"
     scopeNote := "排除第50条转换与第69条合并后的刑期。死刑与无期仅作输入标记，不审查判处条件。"
     supporting := [⟨art45, .relatedProvision, "普通有期徒刑的范围和例外。"⟩,
       ⟨art38, .relatedProvision, "单罪管制期限。"⟩,
       ⟨art99, .relatedProvision, "上下限包含本数。"⟩] },
   validPrincipal⟩

@[legal_model] def validCount (s : CountSentence) : Bool :=
  match s.principal with | some p => validPrincipal p | none => !s.additional.isEmpty

/-- Optional interval for one kind. A singleton keeps its individual term;
the lower endpoint is the longest individual sentence, the upper is the
lesser of their total and the applicable ceiling. -/
@[legal_auxiliary "按第69条上限对刑期求和并截断的纯区间运算"]
def boundedRange (terms : List Nat) (cap : Nat → Nat) : Option SentenceRange :=
  if terms.isEmpty then none
  else some ⟨terms.foldr Nat.max 0, min terms.sum (cap terms.sum)⟩

@[legal_auxiliary "仅核对列表区间的端点、非空性或给定上限下的计算，不决定刑种适用"]
theorem empty_range_iff (xs : List Nat) (cap : Nat → Nat) :
    boundedRange xs cap = none ↔ xs = [] := by cases xs <;> simp [boundedRange]

@[legal_auxiliary "仅核对列表区间的端点、非空性或给定上限下的计算，不决定刑种适用"]
theorem finite_range_spec {xs : List Nat} {cap : Nat → Nat} {r : SentenceRange}
    (accepted : boundedRange xs cap = some r) (n : Nat) :
    (r.lowerMonths ≤ n ∧ n ≤ r.upperMonths) ↔
    (∀ x ∈ xs, x ≤ n) ∧ n ≤ xs.sum ∧ n ≤ cap xs.sum := by
  unfold boundedRange at accepted
  split at accepted
  · contradiction
  · cases accepted
    simp [longest_le_iff, Nat.le_min]

@[legal_auxiliary "仅核对列表区间的端点、非空性或给定上限下的计算，不决定刑种适用"]
theorem finite_range_nonempty {xs : List Nat} {cap : Nat → Nat} {r : SentenceRange}
    (accepted : boundedRange xs cap = some r) (withinCap : ∀ n ∈ xs, n ≤ cap xs.sum) :
    r.lowerMonths ≤ r.upperMonths := by
  unfold boundedRange at accepted
  split at accepted
  · contradiction
  · cases accepted
    exact Nat.le_min.mpr ⟨longest_le_sum xs, (longest_le_iff xs _).mpr withinCap⟩

@[legal_auxiliary "仅核对列表区间的端点、非空性或给定上限下的计算，不决定刑种适用"]
theorem fixed_range_agrees {xs : List Nat} {r : SentenceRange}
    (h : art69FixedTermRange xs = some r) :
    boundedRange xs art69CapMonths = some r := by
  unfold art69FixedTermRange at h
  split at h
  · rename_i ok
    cases xs with
    | nil => simp at ok
    | cons a rest => simpa [boundedRange] using h
  · contradiction

@[legal_auxiliary "仅核对列表区间的端点、非空性或给定上限下的计算，不决定刑种适用"]
theorem caps_for_detention_control (n m : Nat) :
    (boundedRange [n,m] (fun _ => 12)).map SentenceRange.upperMonths = some (min (n+m) 12) ∧
    (boundedRange [n,m] (fun _ => 36)).map SentenceRange.upperMonths = some (min (n+m) 36) := by
  simp [boundedRange]

@[legal_auxiliary "执行刑期区间结构的纯数据表示，具体刑期由法院酌定"]
inductive Custody where
  | fixed (r : SentenceRange) | detention (r : SentenceRange)
  deriving Repr, DecidableEq

@[legal_auxiliary "主刑执行计划的纯数据表示，不代替法院选点"]
inductive PrincipalPlan where
  /-- Capital sentences absorb lesser principal penalties. Orders retain their
  original capital modes; execution and subsequent conversions are separate. -/
  | capital (orders : List CapitalMode)
  | life
  /-- Where present, control follows completion of the custody component. -/
  | finite (custody : Option Custody) (subsequentControl : Option SentenceRange)
  deriving Repr, DecidableEq

@[legal_model] def principalPlan (ps : List Principal) : PrincipalPlan :=
  let deaths := ps.filterMap fun | .death mode => some mode | _ => none
  if !deaths.isEmpty then .capital deaths
  else if ps.contains .life then .life
  else
    let fixed := ps.filterMap fun | .fixed n => some n | _ => none
    let detention := ps.filterMap fun | .detention n => some n | _ => none
    let control := ps.filterMap fun | .control n => some n | _ => none
    let custody := match boundedRange fixed art69CapMonths with
      | some r => some (.fixed r)
      | none => (boundedRange detention (fun _ => 12)).map Custody.detention
    .finite custody (boundedRange control (fun _ => 36))

@[legal_model] def principalPlanModel : LegalModel (List Principal → PrincipalPlan) :=
  ⟨{ source := art69p2
     methods := [.literal, .systematic]
     conclusion := "有期徒刑与拘役并存时仅执行有期徒刑。管制另算，待有期徒刑或拘役执行完毕后执行。"
     scopeNote := "限宣判前数罪、单罪刑期已核定。死刑和无期分支仅按重刑优先标记退出有限区间计算，该优先顺序是模型假定，不推导实际执行结果。"
     supporting := [⟨art69p1, .relatedProvision, "以最高单刑和总和限定裁量区间，拘役封顶12月、管制36月，有期徒刑总和以420月为界分别封顶240或300月。"⟩,
       ⟨art99, .relatedProvision, "包含区间端点，不选定实际执行月数。"⟩] },
   principalPlan⟩

/-- Art. 69(3) classification step. The group retains all orders of this
kind for combined execution; different categories have separate groups.
Property-enforcement rules are applied to the resulting orders separately. -/
@[legal_model] def additionalGroup (orders : List Additional) (k : AdditionalKind) : List Additional :=
  orders.filter fun a => a.kind == k

@[legal_model] def additionalGroupModel : LegalModel (List Additional → AdditionalKind → List Additional) :=
  ⟨{ source := art69p3
     methods := [.literal, .systematic]
     conclusion := "保留每项附加刑，同种归并、异种分别执行。"
     scopeNote := "仅按种类分组，不计算执行金额或期限。" },
   additionalGroup⟩

@[legal_auxiliary "数罪并罚完整计划的字段容器，不含个案事实"]
structure Plan where
  primary : PrincipalPlan
  additional : List (AdditionalKind × List Additional)
  deriving Repr

/-- Only nonempty categories are emitted. Each order stays in exactly its
own category regardless of the principal plan. -/
@[legal_model] def plan (counts : List CountSentence) : Option Plan :=
  if counts.length < 2 || !(counts.all validCount) then none
  else
    let orders := counts.flatMap CountSentence.additional
    let kinds := [.fine, .rightsDeprivation, .confiscation, .deportation].filter
      (fun k => !(additionalGroup orders k).isEmpty)
    some ⟨principalPlan (counts.filterMap CountSentence.principal),
          kinds.map (fun k => (k, additionalGroup orders k))⟩

@[legal_model] def planModel : LegalModel (List CountSentence → Option Plan) :=
  ⟨{ source := art69p1
     methods := [.literal, .systematic]
     conclusion := "至少两罪且各项输入有效时，分别汇编主刑与附加刑。"
     scopeNote := "空记录或超出模型范围返回 none，不据此判断裁判效力。"
     supporting := [⟨art69p2, .relatedProvision, "主刑吸收和管制后续执行。"⟩,
       ⟨art69p3, .relatedProvision, "附加刑继续执行。"⟩] },
   plan⟩

theorem plan_invalid_iff (counts : List CountSentence) :
    plan counts = none ↔ counts.length < 2 ∨ ∃ c ∈ counts, validCount c = false := by
  unfold plan
  split <;> simp_all

theorem groups_partition (order : Additional) (orders : List Additional) (k : AdditionalKind) :
    order ∈ additionalGroup orders k ↔ order ∈ orders ∧ order.kind = k := by
  simp [additionalGroup]

theorem groups_disjoint (a : Additional) (xs : List Additional) {i j : AdditionalKind}
    (diff : i ≠ j) (h : a ∈ additionalGroup xs i) : a ∉ additionalGroup xs j := by
  intro h₂
  exact diff (((groups_partition a xs i).1 h).2.symm.trans ((groups_partition a xs j).1 h₂).2)

theorem life_absorbs_term (m : Nat) : principalPlan [.detention m,.life] = .life := rfl

theorem capital_absorbs_life (mode : CapitalMode) :
    principalPlan [.life,.death mode] = .capital [mode] := rfl

theorem fixed_absorbs_detention_preserves_control (m n c : Nat) :
    principalPlan [.fixed m,.detention n,.control c] =
      .finite (some (.fixed ⟨m, min m (art69CapMonths m)⟩)) (some ⟨c, min c 36⟩) := by
  simp [principalPlan,boundedRange,List.filterMap, List.foldr]

theorem detention_then_control (c d : Nat) :
    principalPlan [.detention d,.control c] =
      .finite (some (.detention ⟨d,min d 12⟩)) (some ⟨c,min c 36⟩) := by
  simp [principalPlan,boundedRange,List.filterMap,List.foldr]

theorem mixed_example :
    (plan [⟨some (.fixed 12),[⟨.fine,1⟩]⟩, ⟨some (.detention 6),[⟨.fine,2⟩]⟩,
      ⟨some (.control 3),[⟨.rightsDeprivation,3⟩]⟩]).map Plan.primary =
      some (.finite (some (.fixed ⟨12,12⟩)) (some ⟨3,3⟩)) := by decide

/-- With a second detention sentence in its statutory range, changing the
first count from five months' detention to six months' imprisonment changes
the operative principal kind. The maximum number of pronounced custody
months falls exactly when the other detention term exceeds one month. -/
theorem detention_to_imprisonment_month_boundary (m : Nat)
    (positive : 0 < m) (statutory : m ≤ 6) :
    principalPlan [.detention 5, .detention m] =
      .finite (some (.detention ⟨max 5 m, 5 + m⟩)) none ∧
    principalPlan [.fixed 6, .detention m] =
      .finite (some (.fixed ⟨6, 6⟩)) none ∧
    (6 < 5 + m ↔ 1 < m) := by
  have belowCap : 5 + m ≤ 12 := by omega
  refine ⟨?_, ?_, by omega⟩
  · simp [principalPlan, boundedRange, Nat.min_eq_left belowCap]
  · simp [principalPlan, boundedRange, art69CapMonths]

theorem principal_months_six_against_ten :
    principalPlan [.detention 5, .detention 6] =
      .finite (some (.detention ⟨6, 11⟩)) none ∧
    principalPlan [.fixed 6, .detention 6] =
      .finite (some (.fixed ⟨6, 6⟩)) none ∧
    6 ≤ (10 : Nat) ∧ 10 ≤ (11 : Nat) := by decide

/-! ### 第69条第2款：两项等长拘役与一项有期徒刑的月数上限
#448 条目3。仅比较已判主刑的区间上端，不比较刑种轻重或实际服刑时间。
不涉及管制、死刑、无期、折抵或另行计期。 -/

/-- 从有限自由刑计划中取出决定执行刑期的上限（月）。无期徒刑、死刑及
无自由刑计划没有有限月数上限，返回 `none`。 -/
@[legal_auxiliary "从执行计划提取自由刑上限月数的辅助函数，无期与死刑返回 none"]
def custodyUpperMonths : PrincipalPlan → Option Nat
  | .finite (some c) _ => some (match c with
      | .fixed r => r.upperMonths
      | .detention r => r.upperMonths)
  | _ => none

/-- 两条同刑期拘役（每条 `m` 个月，`1 ≤ m ≤ 6`）依第69条前段并罚，
执行上限为 `2 * m` 个月（不超过拘役并罚的十二个月封顶）。 -/
theorem detention_pair_upper (m : Nat) (positive : 0 < m) (statutory : m ≤ 6) :
    custodyUpperMonths (principalPlan [.detention m, .detention m]) = some (2 * m) := by
  have hle : m + m ≤ 12 := by omega
  simp [custodyUpperMonths, principalPlan, boundedRange, hle, Nat.min_eq_left]
  omega

/-- 在上述两条拘役之外再认定一条有期徒刑 `f`（`6 ≤ f ≤ 180`）：
第69条第2款使有期徒刑吸收全部拘役，执行上限只剩下 `f`。 -/
theorem added_fixed_absorbs_pair_detention (m f : Nat)
    (_positive : 0 < m) (_statutory : m ≤ 6) (fmin : 6 ≤ f) (fmax : f ≤ 180) :
    custodyUpperMonths (principalPlan [.fixed f, .detention m, .detention m]) = some f := by
  have hcap : art69CapMonths f = 240 := by
    simp [art69CapMonths]
    omega
  simp [custodyUpperMonths, principalPlan, boundedRange, hcap,
    Nat.min_eq_left (show f ≤ 240 by omega)]

/-- **月数上限下降（#448 条目3）**：当有期徒刑 `f` 短于两条拘役的并罚上限 `2 * m` 时，
增加这一条有期徒刑罪反而使决定执行刑期的上限从 `2 * m` 降为 `f`。
这是吸收规则与拘役并罚上限、有期徒刑下限三档区间交叉的必然结果，
不是法院酌定造成的：法院在各自区间内取点也无法消除上限的反向移动。 -/
theorem art69_absorption_inverts_ceiling (m f : Nat)
    (positive : 0 < m) (statutory : m ≤ 6) (fmin : 6 ≤ f) (fmax : f ≤ 180)
    (inversion : f < 2 * m) :
    custodyUpperMonths (principalPlan [.detention m, .detention m]) = some (2 * m) ∧
    custodyUpperMonths (principalPlan [.fixed f, .detention m, .detention m]) = some f ∧
    f < 2 * m := by
  exact ⟨detention_pair_upper m positive statutory,
    added_fixed_absorbs_pair_detention m f positive statutory fmin fmax, inversion⟩

/-- 扫雷线索的原始算例：两条六个月拘役并罚上限十二个月，另加一条六个月
有期徒刑后上限降为六个月，减少六个月。 -/
theorem art69_absorption_twelve_to_six :
    custodyUpperMonths (principalPlan [.detention 6, .detention 6]) = some 12 ∧
    custodyUpperMonths (principalPlan [.fixed 6, .detention 6, .detention 6]) = some 6 ∧
    (6 : Nat) < 12 := by
  exact ⟨detention_pair_upper 6 (by omega) (by omega),
    added_fixed_absorbs_pair_detention 6 6 (by omega) (by omega) (by omega) (by omega),
    by omega⟩

/-- 固定算例：仅把现行结果与两个上限取最大值的假设算式比较。
该算式不是现行规则，也未证明任何替代制度的一般效果。 -/
theorem art69_absorption_constructive_leave :
    let absorbed := custodyUpperMonths
      (principalPlan [.fixed 6, .detention 6, .detention 6])
    let cumulative := max 6 (2 * 6)
    absorbed = some 6 ∧ cumulative = 12 ∧ 6 < cumulative := by
  exact ⟨added_fixed_absorbs_pair_detention 6 6 (by omega) (by omega) (by omega) (by omega),
    by decide, by decide⟩

end CnLaw.Semantics.CriminalPenaltyCombination
