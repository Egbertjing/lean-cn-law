-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Qualification

/-! 联合体与同一合同项下的参投集合（GPL 24，GPR 18、22）。
关联判断复用 `Route.related`（单位负责人相同或直接控股、管理关系，事实为外部输入），
资质取低复用 `Route.grade`。联合体是"一个供应商"（GPL 24），计数按投标份数（`qualifiedCount`）。 -/
namespace RuleGauge.Party

open RuleGauge.Route (Supplier related grade)

/-- 同一合同（包）项下的一份投标：单独投标或联合体投标。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Bid where
  | single (s : Supplier)
  | team (members : List Supplier)
  deriving Repr

@[legal_model] def Bid.members : Bid → List Supplier
  | .single s => [s]
  | .team ms => ms

@[legal_model] def Bid.ids (b : Bid) : List Nat := b.members.map Supplier.id

/-- GPR 22 第2款：联合体各方不得再单独或另组联合体参加同一合同项下的采购活动；
同一主体也不能两次出现。实现为：全部投标的成员编号互不重复。 -/
@[legal_model] def noDouble (bids : List Bid) : Bool := decide (bids.flatMap Bid.ids).Nodup

theorem member_alone_blocked (ms : List Supplier) (m : Supplier) (h : m ∈ ms) :
    noDouble [.team ms, .single m] = false := by
  simp only [noDouble, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bid.ids,
    Bid.members, decide_eq_false_iff_not, List.nodup_append]
  intro ⟨_, _, d⟩
  exact d m.id (List.mem_map.mpr ⟨m, h, rfl⟩) m.id (by simp) rfl

theorem member_in_two_teams (xs ys : List Supplier) (m : Supplier)
    (hx : m ∈ xs) (hy : m ∈ ys) : noDouble [.team xs, .team ys] = false := by
  simp only [noDouble, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bid.ids,
    Bid.members, decide_eq_false_iff_not, List.nodup_append]
  intro ⟨_, _, d⟩
  exact d m.id (List.mem_map.mpr ⟨m, hx, rfl⟩) m.id (List.mem_map.mpr ⟨m, hy, rfl⟩) rfl

/-- 列表中任意两份不同投标之间是否满足 `p`。 -/
@[legal_model] def anyPair (p : Bid → Bid → Bool) : List Bid → Bool
  | [] => false
  | x :: xs => xs.any (p x) || anyPair p xs

theorem anyPair_mono {p q : Bid → Bid → Bool} (h : ∀ x y, p x y = true → q x y = true) :
    ∀ xs, anyPair p xs = true → anyPair q xs = true
  | [] => by simp [anyPair]
  | x :: xs => by
    simp only [anyPair, Bool.or_eq_true, List.any_eq_true]
    rintro (⟨y, m, hy⟩ | t)
    · exact Or.inl ⟨y, m, h _ _ hy⟩
    · exact Or.inr (anyPair_mono h xs t)

/-- GPR 18 第1款"不同供应商"的投标单位读法：联合体以一个供应商身份参加、没有单一
"单位负责人"，只比较单独投标者之间的关系。 -/
@[legal_model] def unitRelated : Bid → Bid → Bool
  | .single a, .single b => related a b
  | _, _ => false

/-- 成员读法：两份投标的任一成员之间单位负责人相同或有直接控股、管理关系。 -/
@[legal_model] def memberRelated (x y : Bid) : Bool := x.members.any fun a => y.members.any (related a)

theorem unit_within_member (bids : List Bid) (h : anyPair unitRelated bids = true) :
    anyPair memberRelated bids = true :=
  anyPair_mono (fun x y e => by
    cases x <;> cases y <;> simp_all [unitRelated, memberRelated, Bid.members]) bids h

/-- GPR 18 第2款：除单一来源外，为该采购项目提供整体设计、规范编制或项目管理、监理、
检测等服务的供应商不得再参加该项目其他采购活动。射程是"采购项目"（跨包），
第1款是"同一合同项下"；本函数在任一包上都适用。只看服务提供者本人。 -/
@[legal_model] def priorBarred (sole : Bool) (b : Bid) : Bool :=
  !sole && b.members.any (·.projectDesignOrOversight)

/-- 同一合同项下参投集合的独立性闸门（成员读法）：GPR 22 第2款 + GPR 18 两款。 -/
@[legal_model] def contractClear (sole : Bool) (bids : List Bid) : Bool :=
  noDouble bids && !anyPair memberRelated bids && !bids.any (priorBarred sole)

theorem clear_tail (sole : Bool) (b : Bid) (bids : List Bid)
    (h : contractClear sole (b :: bids) = true) : contractClear sole bids = true := by
  simp only [contractClear, noDouble, anyPair, List.flatMap_cons, Bool.and_eq_true,
    decide_eq_true_eq, List.nodup_append, Bool.not_eq_true', Bool.or_eq_false_iff,
    List.any_cons] at h ⊢
  exact ⟨⟨h.1.1.2.1, h.1.2.2⟩, h.2.2⟩

/-- 算例用：一般条件全部具备、无禁入、无处罚记录的供应商。 -/
@[legal_model] def sample (id head : Nat) (controls : List Nat) (design : Bool) : Supplier :=
  ⟨id, head, controls, design, true, true, true, true, true, true, true, true, none, []⟩

/-- 空档一：甲控股丙；甲与乙组成联合体，丙单独投同一合同。投标单位读法查不出，
成员读法查出；GPR 22 第2款（只禁甲本人）也查不出。每个主体单看都合格。 -/
theorem consortium_affiliate_gap :
    let w : List Bid := [.team [sample 1 10 [3] false, sample 2 20 [] false],
      .single (sample 3 30 [] false), .single (sample 4 40 [] false)]
    anyPair unitRelated w = false ∧ anyPair memberRelated w = true ∧ noDouble w = true ∧
      (w.all fun b => b.members.all fun m => qualifiedAt m 20260601 [] == some true) = true := by
  decide

/-- GPR 18 第2款只看提供服务者本人（全称量化）：任何两家供应商，不论有没有控股、管理关系，
没提供过整体设计等服务的一方不被第2款排除，提供过的一方（非单一来源时）被排除。 -/
theorem prior_barred_self_only (d a : Supplier) (hd : d.projectDesignOrOversight = true)
    (ha : a.projectDesignOrOversight = false) (sole : Bool) :
    priorBarred sole (.single d) = !sole ∧ priorBarred sole (.single a) = false := by
  simp [priorBarred, Bid.members, hd, ha]

/-- 空档二的算例（只验证一个具体例子，一般形式见 `prior_barred_self_only`）：设计单位丁控股戊。
丁本人被第2款排除，戊不在第2款射程内；丁不投标时，第1款也无从比较。 -/
theorem designer_affiliate_gap :
    related (sample 5 50 [6] true) (sample 6 60 [] false) = true ∧
      priorBarred false (.single (sample 5 50 [6] true)) = true ∧
      contractClear false [.single (sample 6 60 [] false), .single (sample 7 70 [] false)] = true := by
  decide

/-- 解释点：有控股关系的两家在同一联合体内，字面上不是两个"不同供应商"，
两种读法都不拦。 -/
theorem related_partners_pass :
    related (sample 1 10 [3] false) (sample 3 30 [] false) = true ∧
      contractClear false [.team [sample 1 10 [3] false, sample 3 30 [] false],
        .single (sample 2 20 [] false)] = true := by
  decide

/-- GPL 24"以一个供应商的身份"：合格投标人数按投标份数计，联合体一份只算一家。
`ok` 为逐份投标的资格审查结论（联合体按 `Consortium.formed` 等外部得出）。 -/
@[legal_model] def qualifiedCount (ok : Bid → Bool) (bids : List Bid) : Nat := (bids.filter ok).length

/-- 无论成员多少，一个联合体最多计一家合格投标人。 -/
theorem team_counts_once (ok : Bid → Bool) (ms : List Supplier) :
    qualifiedCount ok [.team ms] ≤ 1 := by
  unfold qualifiedCount
  cases h : ok (.team ms) <;> simp [List.filter, h]

/-- 合格人数不超过投标份数（与成员总数无关）。 -/
theorem count_le_bids (ok : Bid → Bool) (bids : List Bid) :
    qualifiedCount ok bids ≤ bids.length := List.length_filter_le _ _

/-- 衔接 MOF87 44：联合体单独投标时，合格投标人不足3家，不得评标——
无论该联合体有几名成员。 -/
theorem lone_team_cannot_proceed (ok : Bid → Bool) (ms : List Supplier) :
    Tender.qualifyAfterOpening true true (qualifiedCount ok [.team ms]) = false := by
  have := team_counts_once ok ms
  simp [Tender.qualifyAfterOpening]
  omega

/-- 算例：三家组成的联合体单独投标，三家成员都合格，合格投标人仍只计1家。 -/
theorem three_member_team_counts_one :
    qualifiedCount (fun _ => true)
      [Bid.team [sample 1 10 [] false, sample 2 20 [] false, sample 3 30 [] false]] = 1 := by
  decide

/-- GPL 24：联合体。`duties`：成员编号 ↦ 协议载明的承担工作。 -/
@[legal_model] structure Consortium where
  members : List Supplier
  agreement : Bool
  duties : List (Nat × List Nat)
  allSign : Bool
  jointLiability : Bool
  deriving Repr

/-- Kleene 合取：有一项 `some false` 即 `some false`；全部 `some true` 才 `some true`；
否则不定。 -/
@[legal_model] def allOf (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some false) then some false
  else if xs.all (· == some true) then some true else none

theorem allOf_true (xs : List (Option Bool)) :
    allOf xs = some true ↔ ∀ x ∈ xs, x = some true := by
  unfold allOf
  by_cases h : xs.contains (some false) = true
  · have m : some false ∈ xs := by simpa using h
    simp only [h, ite_true]
    constructor
    · intro e; cases e
    · intro all; cases all _ m
  · simp only [h]
    split <;> simp_all

theorem allOf_false (xs : List (Option Bool)) (x : Option Bool) (m : x ∈ xs)
    (h : x = some false) : allOf xs = some false := by
  subst h
  simp [allOf, m]

/-- GPL 24 第1–2句：两个以上主体；提交联合协议并载明每方承担的工作；各方均具备
GPL 22 条件（按 `qualifiedAt`，含按起算日切换的罚款口径，`rs` 给出各成员的处罚记录）。
形式要件不齐即 `some false`；齐备时各成员结论 Kleene 合取，任一成员不定则不定。 -/
@[legal_model] def Consortium.formed (c : Consortium) (anchor : Nat) (rs : Nat → List Record) : Option Bool :=
  if 2 ≤ c.members.length && decide (c.members.map Supplier.id).Nodup && c.agreement &&
      c.members.all (fun m => c.duties.any (fun d => d.1 == m.id && !d.2.isEmpty)) then
    allOf (c.members.map fun m => qualifiedAt m anchor (rs m.id))
  else some false

/-- GPL 24 第3句：各方共同与采购人签订合同，并就合同约定事项承担连带责任。 -/
@[legal_model] def Consortium.contracted (c : Consortium) : Bool := c.allSign && c.jointLiability

theorem contracted_iff (c : Consortium) :
    c.contracted = true ↔ c.allSign = true ∧ c.jointLiability = true := by
  simp [Consortium.contracted]

theorem weak_member_sinks (c : Consortium) (a : Nat) (rs : Nat → List Record)
    (m : Supplier) (hm : m ∈ c.members) (h : qualifiedAt m a (rs m.id) = some false) :
    c.formed a rs = some false := by
  unfold Consortium.formed
  split
  · exact allOf_false _ _ (List.mem_map.mpr ⟨m, hm, rfl⟩) h
  · rfl

/-- 成立须每个成员都已确认合格。 -/
theorem formed_needs_all (c : Consortium) (a : Nat) (rs : Nat → List Record)
    (h : c.formed a rs = some true) : ∀ m ∈ c.members, qualifiedAt m a (rs m.id) = some true := by
  unfold Consortium.formed at h
  split at h
  · intro m hm
    exact (allOf_true _).mp h _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · simp at h

theorem single_not_team (c : Consortium) (a : Nat) (rs : Nat → List Record)
    (h : c.members.length < 2) : c.formed a rs = some false := by
  unfold Consortium.formed
  split
  · rename_i c2
    simp at c2
    omega
  · rfl

/-- 反向检验：施行日前起算，一名成员有达到领域标准（10 万元）的 50 万元经营罚款，
联合体不成立（修复前按 200 万元口径判成立）；领域标准未提供时不定。 -/
theorem formed_pre_opinion :
    let c : Consortium := ⟨[sample 1 10 [] false, sample 2 20 [] false], true,
      [(1, [1]), (2, [2])], true, true⟩
    c.formed 20210601 (fun i => if i = 1 then [⟨20200101, true, .fine 500000 100000⟩] else [])
        = some false ∧
      c.formed 20210601 (fun i => if i = 1 then [⟨20200101, true, .fine 500000 0⟩] else [])
        = none ∧
      c.formed 20210601 (fun _ => []) = some true := by decide

/-- 联合体中某成员在某项工作上的一项资质：`category` 为资质类别，`strength = none`
表示无此类资质；强度越大等级越高（印刷等级须先换算）。 -/
@[legal_model] structure Share where
  member : Nat
  work : Nat
  category : Nat
  strength : Option Nat
  deriving Repr

/-- GPR 22 第1款：有同类资质的成员按分工承担相同工作的，按资质等级较低者确定。
只在分工 `work`、资质类别 `category` 都相同的条目之间取低（`Route.grade` 过滤）。 -/
@[legal_model] def teamGrade (work category : Nat) (xs : List Share) : Option Nat :=
  grade work category (xs.filterMap fun s => s.strength.map fun n => ⟨s.work, s.category, n⟩)

theorem unqualified_invisible (w k m : Nat) (xs : List Share) :
    teamGrade w k (⟨m, w, k, none⟩ :: xs) = teamGrade w k xs := by
  simp [teamGrade]

/-- 不同类别的资质不参与取低（"同类资质"）。修复前类别一律按传入值填，跨类别也会取低。 -/
theorem other_category_invisible (w k k' m n : Nat) (xs : List Share) (h : k' ≠ k) :
    teamGrade w k (⟨m, w, k', some n⟩ :: xs) = teamGrade w k xs := by
  simp [teamGrade, grade, h]

/-- 反向检验：A 类3级与 B 类1级混在同一分工，A 类等级仍是3。 -/
theorem mixed_category_example :
    teamGrade 1 7 [⟨1, 1, 7, some 3⟩, ⟨2, 1, 8, some 1⟩] = some 3 := by decide

theorem weaker_lowers (w k m n g : Nat) (xs : List Share) (h : teamGrade w k xs = some g)
    (le : n ≤ g) : teamGrade w k (⟨m, w, k, some n⟩ :: xs) = some n := by
  simp only [teamGrade] at h
  simp [teamGrade, grade, h, Nat.min_eq_left le]

/-- 空档三：同一分工上，持低等级同类资质的成员把联合体等级拉低，而完全没有该类资质的
成员不影响等级。GPR 22 第1款只规范"有同类资质的"成员，无资质成员承担同一工作是否
允许，须由项目资格要求（每个承担该工作的成员都须持证）另行补上。 -/
theorem weaker_worse_than_none (w k m n g : Nat) (xs : List Share)
    (h : teamGrade w k xs = some g) (lt : n < g) :
    teamGrade w k (⟨m, w, k, some n⟩ :: xs) = some n ∧
      teamGrade w k (⟨m, w, k, none⟩ :: xs) = some g ∧ n < g :=
  ⟨weaker_lowers w k m n g xs h (Nat.le_of_lt lt), by rw [unqualified_invisible, h], lt⟩

end RuleGauge.Party

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Party.Joint

@[legal_model] def ruleGPR018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 18, "条文"⟩,
      "单位负责人为同一人或者存在直接控股、管理关系的不同供应商，不得参加同一合同项下的政府采购活动。除单一来源采购项目外，为采购项目提供整体设计、规范编制或者项目管理、监理、检测等服务的供应商，不得再参加该采购项目的其他采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "同一合同不同供应商关联限制与前期服务者排除"
    scopeNote := "仅剩判断：单位负责人是否同一人、是否有直接控股或管理关系、是否提供过整体设计等前期服务（事实认定）；联合体成员与他人关联采成员读法属解释；设计单位的关联方不在第2款射程" }
  (
    @RuleGauge.Party.Bid.members,
    @RuleGauge.Party.anyPair,
    @RuleGauge.Party.unitRelated,
    @RuleGauge.Party.memberRelated,
    @RuleGauge.Party.priorBarred,
    @RuleGauge.Party.contractClear)

@[legal_model] def ruleGPL024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 24, "条文"⟩,
      "两个以上的自然人、法人或者其他组织可以组成一个联合体，以一个供应商的身份共同参加政府采购。以联合体形式进行政府采购的，参加联合体的供应商均应当具备本法第二十二条规定的条件，并应当向采购人提交联合协议，载明联合体各方承担的工作和义务。联合体各方应当共同与采购人签订采购合同，就采购合同约定的事项对采购人承担连带责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "两方以上、各方具备一般条件、联合协议载明分工、共同签约连带责任、按一个供应商计数"
    scopeNote := "无；成员条件与协议真实性外验，任一成员资格结论不定（如施行日前罚款未给领域标准）时联合体结论不定"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 22, "条文"⟩,
      "联合体中有同类资质的供应商按照联合体分工承担相同工作的，应当按照资质等级较低的供应商确定资质等级。以联合体形式参加政府采购活动的，联合体各方不得再单独参加或者与其他供应商另外组成联合体参加同一合同项下的政府采购活动。"⟩, .companionNorm, "同类资质同一分工取低与成员不得重复参加同一合同"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 18, "条文"⟩,
      "单位负责人为同一人或者存在直接控股、管理关系的不同供应商，不得参加同一合同项下的政府采购活动。除单一来源采购项目外，为采购项目提供整体设计、规范编制或者项目管理、监理、检测等服务的供应商，不得再参加该采购项目的其他采购活动。"⟩, .companionNorm, "同一合同不同供应商关联限制与前期服务者排除"⟩] }
  (
    @RuleGauge.Party.Bid.ids,
    @RuleGauge.Party.noDouble,
    @RuleGauge.Party.sample,
    @RuleGauge.Party.qualifiedCount,
    @RuleGauge.Party.allOf,
    @RuleGauge.Party.Consortium.formed,
    @RuleGauge.Party.Consortium.contracted)

@[legal_model] def ruleGPR022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 22, "条文"⟩,
      "联合体中有同类资质的供应商按照联合体分工承担相同工作的，应当按照资质等级较低的供应商确定资质等级。以联合体形式参加政府采购活动的，联合体各方不得再单独参加或者与其他供应商另外组成联合体参加同一合同项下的政府采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "同类资质同一分工取低与成员不得重复参加同一合同"
    scopeNote := "无同类资质的成员承担相同工作时本款不起作用（空档），须由项目资格要求补足" }
  @RuleGauge.Party.teamGrade

end RuleGauge.Sources.Party.Joint
