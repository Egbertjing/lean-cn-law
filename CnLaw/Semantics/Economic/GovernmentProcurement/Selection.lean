-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Evaluation

/-!
The caller checks the admitted pool once with `check`. A decision is an
externally confirmed selection from each tied goods brand, never a new bid
or an instruction to remove a bid before computing the price benchmark.
-/
namespace RuleGauge

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Selection where
  | pending
  | invalid
  | ranked (recommended : List Bid) (ranks : List Rank) (originalTie adjustedTie : Bool)
  deriving Repr, DecidableEq

@[legal_model] private def hasPeer (goods : Bool) (pool : List Bid) (x : Bid) : Bool :=
  goods && pool.any (fun y => x.brand == y.brand && x.id != y.id)

/-- Every member of a multi-way tie at the top of a goods brand. -/
@[legal_model] def tiedLeaders (c : Config) (xs : List Bid) : List Bid :=
  let pool := leaders c xs
  pool.filter (hasPeer c.goods pool)

/-- Tentative representatives, before checking that the decisions are complete. -/
@[legal_model] def selectedPool (c : Config) (xs : List Bid) (ids : List Nat) : List Bid :=
  let tied := (tiedLeaders c xs).map Bid.id
  (leaders c xs).filter (fun x => decide (x.id ∉ tied ∨ x.id ∈ ids))

/-- Only tied leaders can be named. Require one representative for each
original group, even if the tie is below first place. -/
@[legal_model] def decisionsValid (c : Config) (xs : List Bid) (ids : List Nat) : Bool :=
  let tied := (tiedLeaders c xs).map Bid.id
  let ys := selectedPool c xs ids
  decide ids.Nodup && (ids.all (fun i => decide (i ∈ tied)) &&
    xs.all (fun x => (ys.filter (sameGroup c.goods x)).length == 1))

/-- Keep the original benchmark separate from the candidate list.
The list order is for reporting. The two rank fields determine position. -/
@[legal_model] def rankAt (c : Config) (b : Nat) (ys : List Bid) : List Rank :=
  let rank := fun p x =>
    (ys.filter (fun y => precedes c.w c.discount b p y x)).length + 1
  ys.map fun x => ⟨x.id, rank Bid.price x, rank (adjusted c.discount) x⟩

@[legal_model] def firstPlaceTie (column : Rank → Nat) (rs : List Rank) : Bool :=
  decide (2 ≤ (rs.filter (fun r => column r == 1)).length)

@[legal_model] def selectCandidates (c : Config) (xs : List Bid) (ids : List Nat) : Selection :=
  if ids = [] ∧ tiedLeaders c xs ≠ [] then .pending
  else if decisionsValid c xs ids then
    let ys := selectedPool c xs ids
    let rs := rankAt c (base c.discount xs) ys
    .ranked ys rs (firstPlaceTie Rank.byOriginal rs) (firstPlaceTie Rank.byAdjusted rs)
  else .invalid

theorem tiedLeaders_iff (c : Config) (xs : List Bid) (x : Bid) :
    x ∈ tiedLeaders c xs ↔ x ∈ leaders c xs ∧ c.goods = true ∧
      ∃ y ∈ leaders c xs, x.brand = y.brand ∧ x.id ≠ y.id := by
  simp [tiedLeaders,hasPeer,List.any_eq_true]

theorem selectedPool_iff (c : Config) (xs : List Bid) (ids : List Nat) (x : Bid) :
    x ∈ selectedPool c xs ids ↔ x ∈ xs ∧ qualified c.w c.discount c.goods xs x = true ∧
      (x.id ∉ (tiedLeaders c xs).map Bid.id ∨ x.id ∈ ids) := by
  simp only [selectedPool,leaders,List.mem_filter,decide_eq_true_eq,and_assoc]

theorem decisionsValid_iff (c : Config) (xs : List Bid) (ids : List Nat) :
    decisionsValid c xs ids = true ↔ ids.Nodup ∧
      (∀ i ∈ ids, i ∈ (tiedLeaders c xs).map Bid.id) ∧
      ∀ x ∈ xs, ((selectedPool c xs ids).filter (sameGroup c.goods x)).length = 1 := by
  simp only [decisionsValid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]

/-- A tied group cannot have one representative without an explicit choice. -/
theorem valid_needs_decisions {c : Config} {xs : List Bid} {ids : List Nat}
    (h : decisionsValid c xs ids = true) (ht : tiedLeaders c xs ≠ []) : ids ≠ [] := by
  intro he
  subst ids
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ht
  obtain ⟨leader,goods,_⟩ := (tiedLeaders_iff ..).mp hx
  have mem := (List.mem_filter.mp leader).1
  have one := ((decisionsValid_iff ..).mp h).2.2 x mem
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (by rw [one]; decide)
  obtain ⟨sel,same⟩ := List.mem_filter.mp hy
  obtain ⟨ym,qual,choice⟩ := (selectedPool_iff ..).mp sel
  apply choice.resolve_right (by simp)
  by_cases eq : y.id = x.id
  · exact List.mem_map.mpr ⟨x,hx,eq.symm⟩
  · have brand : x.brand = y.brand := by simpa [sameGroup,goods] using same
    have yl : y ∈ leaders c xs := List.mem_filter.mpr ⟨ym,qual⟩
    have yt := (tiedLeaders_iff c xs y).mpr ⟨yl,goods,x,leader,brand.symm,eq⟩
    exact List.mem_map.mpr ⟨y,yt,rfl⟩

theorem selection_pending_iff (c : Config) (xs : List Bid) (ids : List Nat) :
    selectCandidates c xs ids = .pending ↔ ids = [] ∧ tiedLeaders c xs ≠ [] := by
  unfold selectCandidates
  split
  · simp_all
  · split <;> simp_all

theorem selection_invalid_iff (c : Config) (xs : List Bid) (ids : List Nat) :
    selectCandidates c xs ids = .invalid ↔
      ¬ (ids = [] ∧ tiedLeaders c xs ≠ []) ∧ decisionsValid c xs ids = false := by
  unfold selectCandidates
  split
  · simp_all
  · split <;> simp_all

theorem pending_no_ranking (c : Config) (xs : List Bid) (h : tiedLeaders c xs ≠ [])
    (ys : List Bid) (rs : List Rank) (o a : Bool) :
    selectCandidates c xs [] ≠ .ranked ys rs o a := by
  rw [(selection_pending_iff c xs []).mpr ⟨rfl,h⟩]
  simp

section Ranked
variable {c : Config} {xs ys : List Bid} {ids : List Nat} {rs : List Rank} {o a : Bool}

/-- A completed result uses the full input for prices and only the
representatives for counting predecessors. No post-selection rebasing. -/
theorem ranked_spec (h : selectCandidates c xs ids = .ranked ys rs o a) :
    decisionsValid c xs ids = true ∧ ys = selectedPool c xs ids ∧
    rs = rankAt c (base c.discount xs) ys ∧
    o = firstPlaceTie Rank.byOriginal rs ∧ a = firstPlaceTie Rank.byAdjusted rs := by
  unfold selectCandidates at h
  split at h
  · contradiction
  split at h
  · rename_i hv
    cases h
    exact ⟨hv,rfl,rfl,rfl,rfl⟩
  · contradiction

theorem selection_ranked_iff (c : Config) (xs : List Bid) (ids : List Nat) :
    (∃ ys rs o a, selectCandidates c xs ids = .ranked ys rs o a) ↔
      decisionsValid c xs ids = true := by
  constructor
  · rintro ⟨ys,rs,o,a,h⟩
    exact (ranked_spec h).1
  · intro hv
    have ready : ¬ (ids = [] ∧ tiedLeaders c xs ≠ []) :=
      fun h => valid_needs_decisions hv h.2 h.1
    unfold selectCandidates
    rw [ite_eq_right ready,ite_eq_left hv]
    exact ⟨_,_,_,_,rfl⟩

theorem ranked_member_iff (h : selectCandidates c xs ids = .ranked ys rs o a) (x : Bid) :
    x ∈ ys ↔ x ∈ xs ∧ qualified c.w c.discount c.goods xs x = true ∧
      (x.id ∉ (tiedLeaders c xs).map Bid.id ∨ x.id ∈ ids) := by
  rw [(ranked_spec h).2.1,selectedPool_iff]

/-- Each group in the admitted pool has exactly one representative. -/
theorem ranked_unique (h : selectCandidates c xs ids = .ranked ys rs o a)
    (x : Bid) (hx : x ∈ xs) :
    ∃ y ∈ ys, sameGroup c.goods x y = true ∧
      ∀ z ∈ ys, sameGroup c.goods x z = true → z = y := by
  obtain ⟨hv,rfl,_⟩ := ranked_spec h
  have one := ((decisionsValid_iff ..).mp hv).2.2 x hx
  obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp one
  have mem : y ∈ (selectedPool c xs ids).filter (sameGroup c.goods x) := by
    rw [hy]
    simp
  obtain ⟨inPool,same⟩ := List.mem_filter.mp mem
  refine ⟨y,inPool,same,?_⟩
  intro z hz hg
  have hz' := List.mem_filter.mpr ⟨hz,hg⟩
  rw [hy] at hz'
  exact List.mem_singleton.mp hz'

theorem ranked_honors_decisions (h : selectCandidates c xs ids = .ranked ys rs o a) :
    ids.Nodup ∧ ∀ i ∈ ids, ∃ x ∈ ys, x ∈ tiedLeaders c xs ∧ x.id = i := by
  obtain ⟨hd,allowed,_⟩ := (decisionsValid_iff ..).mp (ranked_spec h).1
  refine ⟨hd,?_⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (allowed i hi)
  have leader := ((tiedLeaders_iff ..).mp hx).1
  obtain ⟨mem,qual⟩ := List.mem_filter.mp leader
  exact ⟨x,(ranked_member_iff h x).mpr ⟨mem,qual,.inr hi⟩,hx,rfl⟩

/-- The original no-decision ranking and the new rank function coincide
whenever the original implementation emitted ranks. -/
theorem rankAt_agrees (h : rankRows c xs = some rs) :
    rankAt c (base c.discount xs) (leaders c xs) = rs := by
  simp only [rankRows] at h
  split at h
  · contradiction
  · exact Option.some.inj h

theorem ranked_without_decisions (h : selectCandidates c xs [] = .ranked ys rs o a)
    {old : List Rank} (hr : rankRows c xs = some old) :
    ys = leaders c xs ∧ rs = old := by
  have noTie : tiedLeaders c xs = [] := by
    by_cases ht : tiedLeaders c xs = []
    · exact ht
    · exact False.elim (pending_no_ranking c xs ht ys rs o a h)
  have full : ys = leaders c xs := by
    rw [(ranked_spec h).2.1]
    simp [selectedPool,noTie]
  exact ⟨full,by rw [(ranked_spec h).2.2.1,full,rankAt_agrees hr]⟩

end Ranked

theorem leaders_perm (c : Config) {xs ys : List Bid} (p : xs.Perm ys) :
    (leaders c xs).Perm (leaders c ys) := by
  unfold leaders
  rw [show qualified c.w c.discount c.goods xs = qualified c.w c.discount c.goods ys from
    funext (fun x => qualification_perm _ _ _ x p)]
  exact p.filter _

theorem tiedLeaders_perm (c : Config) {xs ys : List Bid} (p : xs.Perm ys) :
    (tiedLeaders c xs).Perm (tiedLeaders c ys) := by
  have pp := leaders_perm c p
  have same : hasPeer c.goods (leaders c xs) = hasPeer c.goods (leaders c ys) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [hasPeer,Bool.and_eq_true,List.any_eq_true,pp.mem_iff]
  unfold tiedLeaders
  simp only [same]
  exact pp.filter _

theorem selectedPool_perm (c : Config) {xs ys : List Bid} {ds es : List Nat}
    (p : xs.Perm ys) (q : ds.Perm es) :
    (selectedPool c xs ds).Perm (selectedPool c ys es) := by
  have tp := (tiedLeaders_perm c p).map Bid.id
  simp only [selectedPool,tp.mem_iff,q.mem_iff]
  exact (leaders_perm c p).filter _

theorem decisionsValid_perm (c : Config) {xs ys : List Bid} {ds es : List Nat}
    (p : xs.Perm ys) (q : ds.Perm es) :
    decisionsValid c xs ds = decisionsValid c ys es := by
  have tp := (tiedLeaders_perm c p).map Bid.id
  have sp := selectedPool_perm c p q
  have len := fun x => (sp.filter (sameGroup c.goods x)).length_eq
  apply Bool.eq_iff_iff.mpr
  simp only [decisionsValid_iff,q.nodup_iff,q.mem_iff,tp.mem_iff,p.mem_iff,len]

theorem rankAt_perm (c : Config) (b : Nat) {xs ys : List Bid} (p : xs.Perm ys) :
    (rankAt c b xs).Perm (rankAt c b ys) := by
  have len := fun (price : Bid → Nat) (x : Bid) =>
    (p.filter (fun y => precedes c.w c.discount b price y x)).length_eq
  simp only [rankAt,len]
  exact p.map _

theorem firstPlaceTie_perm (column : Rank → Nat) {rs ss : List Rank} (p : rs.Perm ss) :
    firstPlaceTie column rs = firstPlaceTie column ss := by
  simp only [firstPlaceTie,(p.filter (fun r => column r == 1)).length_eq]

@[legal_model] def Selection.Perm : Selection → Selection → Prop
  | .pending, .pending | .invalid, .invalid => True
  | .ranked xs rs o a, .ranked ys ss u v => xs.Perm ys ∧ rs.Perm ss ∧ o = u ∧ a = v
  | _, _ => False

/-- Reordering either list preserves the state, the representatives,
the complete rows (including both rank fields) and both tie flags. -/
theorem selection_perm (c : Config) {xs ys : List Bid} {ds es : List Nat}
    (p : xs.Perm ys) (q : ds.Perm es) :
    (selectCandidates c xs ds).Perm (selectCandidates c ys es) := by
  have tp := tiedLeaders_perm c p
  have empty : (ds = [] ∧ tiedLeaders c xs ≠ []) ↔
      (es = [] ∧ tiedLeaders c ys ≠ []) := by
    simp only [← List.length_eq_zero_iff,q.length_eq,tp.length_eq,ne_eq]
  have sp := selectedPool_perm c p q
  have rp := rankAt_perm c (base c.discount ys) sp
  unfold selectCandidates
  simp only [empty,decisionsValid_perm c p q,base_perm c.discount p]
  split
  · trivial
  split
  · exact ⟨sp,rp,firstPlaceTie_perm _ rp,firstPlaceTie_perm _ rp⟩
  · trivial

end RuleGauge

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Selection

@[legal_model] def ruleMOF87031 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 31, "条文"⟩,
      "采用最低评标价法的采购项目，提供相同品牌产品的不同投标人参加同一合同项下投标的，以其中通过资格审查、符合性审查且报价最低的参加评标；报价相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个参加评标的投标人，招标文件未规定的采取随机抽取方式确定，其他投标无效。使用综合评分法的采购项目，提供相同品牌产品且通过资格审查、符合性审查的不同投标人参加同一合同项下投标的，按一家投标人计算，评审后得分最高的同品牌投标人获得中标人推荐资格；评审得分相同的，由采购人或者采购人委托评标委员会按照招标文件规定的方式确定一个投标人获得中标人推荐资格，招标文件未规定的采取随机抽取方式确定，其他同品牌投标人不作为中标候选人。非单一产品采购项目，采购人应当根据采购项目技术构成、产品价格比重等合理确定核心产品，并在招标文件中载明。多家投标人提供的核心产品品牌相同的，按前两款规定处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "最低评标价法同品牌取最低价参评；综合评分法同品牌按评审得分选一人获推荐资格，并列待外部决定，未获资格者仍计入基准价"
    scopeNote := "仅剩判断：核心产品是否按技术构成、价格比重\"合理确定\"，品牌是否相同（事实认定）；招标文件规定的确定方式及随机抽取结果外置；按一家投标人计算能否延伸到财库〔2026〕2号低价审查的均值和次低价原文未明，待律师判断"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 57, "条文"⟩,
      "采用综合评分法的，评标结果按评审后得分由高到低顺序排列。得分相同的，按投标报价由低到高顺序排列。得分且投标报价相同的并列。投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为排名第一的中标候选人。"⟩, .relatedProvision, "先比总分、再比报价、都相同则并列；原报价和评审价两列都给出"⟩] }
  (
    @RuleGauge.tiedLeaders,
    @RuleGauge.selectedPool,
    @RuleGauge.decisionsValid,
    @RuleGauge.selectCandidates)

@[legal_model] def ruleMOF87057 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 57, "条文"⟩,
      "采用综合评分法的，评标结果按评审后得分由高到低顺序排列。得分相同的，按投标报价由低到高顺序排列。得分且投标报价相同的并列。投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为排名第一的中标候选人。"⟩
    methods := [.literal, .systematic]
    conclusion := "先比总分、再比报价、都相同则并列；原报价和评审价两列都给出"
    scopeNote := "仅剩判断：无；同分时比原报价还是评审价原文未明，两列并列不择一（条文空档，非判断）；与第31条同品牌得分相同抽签的边界不一致只记录" }
  (
    @RuleGauge.rankAt,
    @RuleGauge.firstPlaceTie,
    @RuleGauge.Selection.Perm)

end RuleGauge.Sources.Selection
