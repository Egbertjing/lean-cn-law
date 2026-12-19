import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.ValidityEvents
import CnLaw.Generated.Economic.BeneficialOwnershipMeasures

/-!
# 《受益所有人信息管理办法》第六条第一款第一项 · 公司股权

中国人民银行、国家市场监督管理总局令〔2024〕第3号，2024-11-01 施行。
https://www.gov.cn/gongbao/2024/issue_11386/202406/content_6955755.html

普通公司，同一时点，直接持股已逐户合并，权益归属经外部核实。
以目标公司为起点，保留每条路径，逐层相乘后按自然人相加。
计算依据见《受益所有人信息备案指南》第二版 3.1 示例4，具体约定见双语映射。
不处理入股时间差、循环持股、代持、收益权、表决权、实际控制或免报。
-/
namespace CnLaw.Semantics.BeneficialOwnership.Equity
open CnLaw

/-- 左侧为已核实的最终自然人，右侧为另一公司。两种编号互不混用。
    比例用精确有理数，1 表示 100%。 -/
@[legal_model] structure Stake where
  owner : Sum Nat Nat
  fraction : Rat

@[legal_model] structure Register where
  company : Nat
  stakes : List Stake

/-- 步骤按目标公司到自然人的方向存放。每步记被投资公司和本层持股比例。 -/
@[legal_model] structure Route where
  steps : List (Nat × Rat)
  person : Nat
  deriving DecidableEq

@[legal_model] structure Report where
  routes : List Route
  people : List (Nat × Rat × Bool)

/-- 完整登记每层合计为一，同一持有人只占一行。分笔持股应先核实并合并。 -/
@[legal_model] def validRow (r : Register) : Bool :=
  decide (r.stakes.map Stake.owner).Nodup &&
    r.stakes.all (fun s => 0 < s.fraction && s.fraction ≤ 1) &&
    r.stakes.foldr (fun s q => s.fraction + q) 0 == 1

@[legal_model] def extend (c : Nat) (w : Rat) (p : Route) : Route :=
  ⟨(c,w) :: p.steps, p.person⟩

/-- 任一分支未能算清，整行停止。共享下游公司的不同分支分别展开。 -/
@[legal_model] def gather (c : Nat) (next : Sum Nat Nat → Option (List Route)) :
    List Stake → Option (List Route)
  | [] => some []
  | e :: es => do
    let left ← next e.owner
    let right ← gather c next es
    return left.map (extend c e.fraction) ++ right

/-- 每经过一家公司消耗一层。公司数提供上限，故可达回路或缺表均不产生部分结果。 -/
@[legal_model] def walk (book : List Register) : Nat → Sum Nat Nat → Option (List Route)
  | _, .inl i => some [⟨[],i⟩]
  | 0, .inr _ => none
  | n+1, .inr c => do
    let r ← book.find? (·.company == c)
    if validRow r then gather c (walk book n) r.stakes else none

@[legal_model] def amount (i : Nat) : List Route → Rat
  | [] => 0
  | p :: ps =>
    (if p.person = i then p.steps.foldr (fun s q => s.2 * q) 1 else 0) + amount i ps

@[legal_model] def resultFor (ps : List Route) (i : Nat) : Nat × Rat × Bool :=
  let q := amount i ps
  (i, q, decide (1/4 ≤ q))

@[legal_model] def persons : List Route → List Nat
  | [] => []
  | p :: ps =>
    let rest := persons ps
    if p.person ∈ rest then rest else p.person :: rest

/-- verified 表示外部已核实适用范围、完整性和权益归属。未核实不下结论。
    公司编号全表唯一，逐行比例与有无回路核至目标公司可达的全部分支。
    报告包括未达标者，布尔值仅指是否符合本项股权门槛。 -/
@[legal_model] def assess (verified : Bool) (book : List Register) (target : Nat) :
    Option Report :=
  if verified && decide (book.map Register.company).Nodup then
    (walk book book.length (.inr target)).map fun ps => ⟨ps, (persons ps).map (resultFor ps)⟩
  else none

@[legal_model] def equityRule : LegalModel (Bool → List Register → Nat → Option Report) :=
  ⟨{ source := LawSource.SourceText.inEdition
       Generated.ValidityEvents.edition_beneficial_ownership_measures_2024_04_29 6 "1.1"
       "（一）通过直接方式或者间接方式最终拥有备案主体25%以上股权、股份或者合伙权益；"
     methods := [.literal]
     conclusion := "对同一自然人的直接和间接最终股权合计适用含本数的25%门槛。"
     scopeNote := "仅普通公司股权。低于门槛不排除其他识别理由，无法核算不推出免报。"
     assumptions := ["参照备案指南第二版示例4，各层按比例相乘，同一人的不同路径相加。"]
     externalFacts := ["适用主体、同一时点完整且无环的持股关系、自然人同一性和最终权益归属。"] },
   assess⟩

/-- 核对绑定对象、版别和项号。正文逐字核对另见映射。 -/
theorem article_six_item_one :
    let a := Generated.BeneficialOwnershipMeasures.sec_6
    equityRule.provision.law = .registered a.lawId ∧
    equityRule.provision.edition = "2024-04-29" ∧
    equityRule.provision.article = a.articleId ∧
    equityRule.provision.paragraph = "1.1" ∧ [1,1] ∈ a.childPaths := by decide +kernel

/-- 直接由源表描述每层可核算的条件，不读取展开算法或报告。 -/
@[legal_auxiliary "逐行校验的数学规格，用以独立检验程序守卫"]
def Balanced (r : Register) : Prop :=
  (r.stakes.map Stake.owner).Nodup ∧
    (∀ e ∈ r.stakes, 0 < e.fraction ∧ e.fraction ≤ 1) ∧
    r.stakes.foldr (fun s q => s.fraction + q) 0 = 1

theorem valid_row_iff (r : Register) : validRow r = true ↔ Balanced r := by
  simp [validRow, Balanced, List.all_eq_true, and_assoc]

/-- 在给定公司层数内，每个分支都须终止于自然人。缺行、坏行或仍在
    公司间循环的分支无法满足此定义。只要求目标可达部分能够完整展开。 -/
@[legal_auxiliary "用登记行的存在性和全称条件描述有限展开，不调用遍历函数"]
def CompleteAt (b : List Register) : Nat → Sum Nat Nat → Prop
  | _, .inl _ => True
  | 0, .inr _ => False
  | n+1, .inr c => ∃ r ∈ b, r.company = c ∧ Balanced r ∧
      ∀ e ∈ r.stakes, CompleteAt b n e.owner

/-- 只按源表定义路径。每接上一层都需要真实存在的登记边。 -/
@[legal_auxiliary "独立描述源表中的有限路径，供检验枚举结果"]
inductive Recorded (b : List Register) : Sum Nat Nat → Route → Prop where
  | person (i : Nat) : Recorded b (.inl i) ⟨[],i⟩
  | edge (r : Register) (hr : r ∈ b) (e : Stake) (he : e ∈ r.stakes)
      (p : Route) (hp : Recorded b e.owner p) :
      Recorded b (.inr r.company) (extend r.company e.fraction p)

/-- 拓扑编号仅用于证明，运行时不需要调用者提供。持股公司排在被投资公司之前。 -/
@[legal_auxiliary "直接在登记表上给出有界拓扑序和各层完整性见证"]
def Ranked (b : List Register) (rank : Nat → Nat) : Prop :=
  (b.map Register.company).Nodup ∧ ∀ r ∈ b,
    Balanced r ∧
    rank r.company < b.length ∧
    ∀ e ∈ r.stakes, ∀ c, e.owner = .inr c →
      ∃ s ∈ b, s.company = c ∧ rank c < rank r.company

private theorem only_row {b : List Register} (nd : (b.map Register.company).Nodup)
    {r s : Register} (hr : r ∈ b) (hs : s ∈ b) (eq : r.company = s.company) : r = s := by
  induction b with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hr with rfl | h₁ <;> rcases List.mem_cons.mp hs with rfl | h₂
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨s,h₂,eq.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨r,h₁,eq⟩))
    · exact ih nd.2 h₁ h₂

private theorem gather_exists (c : Nat) (f : Sum Nat Nat → Option (List Route)) (es : List Stake)
    (each : ∀ e ∈ es, ∃ ps, f e.owner = some ps) : ∃ ps, gather c f es = some ps := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨ps,hp⟩ := each e List.mem_cons_self
    obtain ⟨qs,hq⟩ := ih (fun d hd => each d (List.mem_cons_of_mem e hd))
    exact ⟨ps.map (extend c e.fraction) ++ qs, by simp [gather,hp,hq]⟩

private theorem walk_iff {b : List Register} (nd : (b.map Register.company).Nodup)
    (n : Nat) (x : Sum Nat Nat) :
    (∃ ps, walk b n x = some ps) ↔ CompleteAt b n x := by
  induction n generalizing x with
  | zero => cases x <;> simp [walk, CompleteAt]
  | succ n ih =>
    cases x with
    | inl i => simp [walk,CompleteAt]
    | inr c =>
      rw [walk,CompleteAt]
      constructor
      · rintro ⟨ps,ok⟩
        obtain ⟨r,find,row⟩ := Option.bind_eq_some_iff.mp ok
        split at row
        · rename_i valid
          refine ⟨r,List.mem_of_find?_eq_some find,by simpa using List.find?_some find,
            (valid_row_iff _).mp valid,?_⟩
          suffices all : ∀ es qs, gather c (walk b n) es = some qs →
              ∀ e ∈ es, CompleteAt b n e.owner from all _ _ row
          intro es
          induction es with
          | nil => simp
          | cons e es rest =>
            intro qs h d hd
            rw [gather] at h
            obtain ⟨l,hl,t⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨ys,hy,_⟩ := Option.bind_eq_some_iff.mp t
            rcases List.mem_cons.mp hd with rfl | hd
            · exact (ih _).mp ⟨l,hl⟩
            · exact rest ys hy d hd
        · contradiction
      · rintro ⟨r,hr,rfl,shape,all⟩
        have find : b.find? (·.company == r.company) = some r := by
          cases h : b.find? (·.company == r.company) with
          | none => exact False.elim ((List.find?_eq_none.mp h r hr) (by simp))
          | some s =>
            have eq : s.company = r.company := by simpa using List.find?_some h
            rw [only_row nd (List.mem_of_find?_eq_some h) hr eq]
        have valid := (valid_row_iff r).mpr shape
        simp only [find,bind,Option.bind_some,valid,ite_true]
        exact gather_exists _ _ _ (fun e he => (ih _).mpr (all e he))

/-- 从登记条件完整刻画拒绝分支，未核实和无结果均不能当作未达标。 -/
theorem no_report_iff (v : Bool) (b : List Register) (c : Nat) :
    assess v b c = none ↔
      v = false ∨ ¬(b.map Register.company).Nodup ∨ ¬CompleteAt b b.length (.inr c) := by
  cases v with
  | false => simp [assess]
  | true =>
    by_cases nd : (b.map Register.company).Nodup
    · rw [← walk_iff nd]
      cases h : walk b b.length (.inr c) <;> simp [assess,nd,h]
    · simp [assess,nd]

private theorem complete_of_rank {b : List Register} {rank : Nat → Nat} (ok : Ranked b rank)
    (n : Nat) (r : Register) (hr : r ∈ b) (lt : rank r.company < n) :
    CompleteAt b n (.inr r.company) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    obtain ⟨shape,_,lower⟩ := ok.2 r hr
    rw [CompleteAt]
    refine ⟨r,hr,rfl,shape,?_⟩
    intro e he
    cases h : e.owner with
    | inl i => simp [CompleteAt]
    | inr c =>
      obtain ⟨s,hs,rfl,small⟩ := lower e he c h
      exact ih s hs (by omega)

/-- 有目标行、每行完整且持股次序可作拓扑编号时，核实后必定返回报告。 -/
theorem ranked_success {b : List Register} {rank : Nat → Nat} (ok : Ranked b rank)
    (r : Register) (hr : r ∈ b) : ∃ out, assess true b r.company = some out := by
  have all := complete_of_rank ok b.length r hr (ok.2 r hr).2.1
  obtain ⟨ps,h⟩ := (walk_iff ok.1 _ _).mpr all
  simp [assess,ok.1,h]

private theorem start {b : List Register} {x y : Sum Nat Nat} {p : Route}
    (a : Recorded b x p) (d : Recorded b y p) : x = y := by
  let origin := fun (p : Route) => match p.steps with
    | [] => Sum.inl p.person
    | (c,_) :: _ => Sum.inr c
  have h : origin p = x := by cases a <;> rfl
  have g : origin p = y := by cases d <;> rfl
  exact h.symm.trans g

private theorem extend_inj {c : Nat} {x y : Rat} {p q : Route}
    (e : extend c x p = extend c y q) : p = q := by
  cases p
  cases q
  simp [extend] at e
  simp [e]

@[legal_auxiliary "证明用的局部不变量，只对照本行各条直接持股"]
private def Through (b : List Register) (c : Nat) (es : List Stake) (p : Route) : Prop :=
  ∃ e ∈ es, ∃ q, Recorded b e.owner q ∧ p = extend c e.fraction q

private theorem gather_exact {b : List Register} {c : Nat}
    {f : Sum Nat Nat → Option (List Route)} (es : List Stake) (ps : List Route)
    (distinct : (es.map Stake.owner).Nodup)
    (each : ∀ x qs, f x = some qs → qs.Nodup ∧ ∀ q, q ∈ qs ↔ Recorded b x q)
    (ok : gather c f es = some ps) :
    ps.Nodup ∧ ∀ p, p ∈ ps ↔ Through b c es p := by
  induction es generalizing ps with
  | nil =>
    cases ok
    simp [Through]
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rw [gather] at ok
    obtain ⟨xs,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨nx,mx⟩ := each _ _ hx
    obtain ⟨ny,my⟩ := ih ys distinct.2 hy
    refine ⟨List.nodup_append.mpr ⟨?_,ny,?_⟩, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun ne eq => ne (extend_inj eq)) nx
    · intro p hp q hq eq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      obtain ⟨d,hd,v,hv,rfl⟩ := (my q).mp hq
      obtain rfl := extend_inj eq
      exact distinct.1 (List.mem_map.mpr ⟨d,hd,start hv ((mx u).mp hu)⟩)
    · intro p
      rw [List.mem_append,List.mem_map,my]
      constructor
      · rintro (⟨q,hq,rfl⟩ | ⟨d,hd,q,hq,rfl⟩)
        · exact ⟨e,List.mem_cons_self,q,(mx q).mp hq,rfl⟩
        · exact ⟨d,List.mem_cons_of_mem e hd,q,hq,rfl⟩
      · rintro ⟨d,hd,q,hq,rfl⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact .inl ⟨q,(mx q).mpr hq,rfl⟩
        · exact .inr ⟨d,hd,q,hq,rfl⟩

private theorem walk_exact {b : List Register} (nd : (b.map Register.company).Nodup)
    (n : Nat) (x : Sum Nat Nat) (ps : List Route) (ok : walk b n x = some ps) :
    ps.Nodup ∧ ∀ p, p ∈ ps ↔ Recorded b x p := by
  have leaf (i : Nat) (qs : List Route) (h : some [Route.mk [] i] = some qs) :
      qs.Nodup ∧ ∀ p, p ∈ qs ↔ Recorded b (.inl i) p := by
    cases h
    refine ⟨by simp, fun p => ?_⟩
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact .person i
    · intro g
      cases g
      rfl
  induction n generalizing x ps with
  | zero =>
    cases x with
    | inl i => exact leaf i ps ok
    | inr _ => contradiction
  | succ n ih =>
    cases x with
    | inl i => exact leaf i ps ok
    | inr c =>
      rw [walk] at ok
      obtain ⟨r,find,row⟩ := Option.bind_eq_some_iff.mp ok
      have hr := List.mem_of_find?_eq_some find
      have eq : r.company = c := by simpa using List.find?_some find
      subst c
      split at row
      · rename_i good
        have dup := of_decide_eq_true (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp good).1).1
        obtain ⟨unique,mem⟩ := gather_exact r.stakes ps dup ih row
        refine ⟨unique, fun p => (mem p).trans ?_⟩
        constructor
        · rintro ⟨e,he,q,hq,rfl⟩
          exact .edge r hr e he q hq
        · intro via
          generalize hc : r.company = c at via
          cases via with
          | edge s hs e he q hq =>
            obtain rfl := only_row nd hr hs hc
            exact ⟨e,he,q,hq,rfl⟩
      · contradiction

/-- 逐条与原登记双向对照。相同终点不合并路径，同一路径不能出现两次。 -/
theorem routes_exact {v b c out} (ok : assess v b c = some out) :
    out.routes.Nodup ∧ ∀ p, p ∈ out.routes ↔ Recorded b (.inr c) p := by
  unfold assess at ok
  split at ok
  · rename_i h
    obtain ⟨ps,hp,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact walk_exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2) _ _ _ hp
  · contradiction

private theorem persons_exact (ps : List Route) :
    (persons ps).Nodup ∧ ∀ i, i ∈ persons ps ↔ ∃ p ∈ ps, p.person = i := by
  induction ps with
  | nil => simp [persons]
  | cons p ps ih =>
    rw [persons]
    split
    · rename_i h
      refine ⟨ih.1, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨q,hq,eq⟩ := (ih.2 i).mp hi
        exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩
      · rintro ⟨q,hq,rfl⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h
        · exact (ih.2 _).mpr ⟨q,hq,rfl⟩
    · rename_i h
      refine ⟨List.nodup_cons.mpr ⟨h,ih.1⟩, fun i => ?_⟩
      simp [ih.2,eq_comm]

private theorem report_rows {v b c out} (ok : assess v b c = some out) :
    out.people = (persons out.routes).map (resultFor out.routes) := by
  unfold assess at ok
  split at ok
  · obtain ⟨ps,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    rfl
  · contradiction

/-- 全部可达自然人各列一次，包含未达到第一项门槛的人。 -/
theorem people_exact {v b c out} (ok : assess v b c = some out) :
    (out.people.map Prod.fst).Nodup ∧
      ∀ i, i ∈ out.people.map Prod.fst ↔ ∃ p, Recorded b (.inr c) p ∧ p.person = i := by
  have rows : out.people.map Prod.fst = persons out.routes := by
    rw [report_rows ok]
    simp [List.map_map, Function.comp_def,resultFor]
  rw [rows]
  obtain ⟨unique,mem⟩ := persons_exact out.routes
  exact ⟨unique, fun i => by simp only [mem,(routes_exact ok).2]⟩

/-- 加法满足交换律和结合律。任意重排均不改变该人的份额与判断。 -/
theorem order_invariant (i : Nat) {xs ys : List Route} (perm : xs.Perm ys) :
    resultFor xs i = resultFor ys i := by
  have same : amount i xs = amount i ys := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp only [amount,ih]
    | swap _ _ _ =>
      simp only [amount]
      rw [← Rat.add_assoc, ← Rat.add_assoc]
      congr 1
      apply Rat.add_comm
    | trans _ _ h g => exact h.trans g
  simp only [resultFor,same]

private theorem amount_eq_sum_products (i : Nat) (xs : List Route) :
    amount i xs =
      ((xs.filter (fun p => p.person == i)).map (fun p => (p.steps.map Prod.snd).prod)).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.person = i
    · simp [amount, h, ih, List.prod_eq_foldr, List.foldr_map]
    · simp [amount, h, ih, Rat.zero_add]

/-- 从任意无重且列全的登记路径中筛出本人路径，逐路连乘后求和，再核对含本数的门槛。 -/
theorem amount_and_cut {v b c out} (ok : assess v b c = some out)
    (xs : List Route) (nd : xs.Nodup) (exactly : ∀ p, p ∈ xs ↔ Recorded b (.inr c) p)
    (i : Nat) (q : Rat) (hit : Bool) (row : (i,q,hit) ∈ out.people) :
    q = ((xs.filter (fun p => p.person == i)).map (fun p => (p.steps.map Prod.snd).prod)).sum ∧
      (hit = true ↔ 1/4 ≤ q) := by
  obtain ⟨unique,mem⟩ := routes_exact ok
  have perm := (List.perm_ext_iff_of_nodup unique nd).mpr
    (fun p => (mem p).trans (exactly p).symm)
  rw [report_rows ok] at row
  obtain ⟨j,_,h⟩ := List.mem_map.mp row
  rw [order_invariant j perm] at h
  cases h
  exact ⟨amount_eq_sum_products _ _, by simp⟩

/-- 任何两条终点相同、乘积相同的不同路径互相替换，可能同时保住所有人
    的比例和判断。若原清单无重，替换必丢一条且重复一条。 -/
theorem silent_replacement (x y : Route) (rest : List Route) (nd : (x :: y :: rest).Nodup)
    (person : x.person = y.person)
    (equal : x.steps.foldr (fun s q => s.2 * q) 1 = y.steps.foldr (fun s q => s.2 * q) 1) :
    (∀ i, resultFor (x :: y :: rest) i = resultFor (y :: y :: rest) i) ∧
    x ∉ (y :: y :: rest) ∧ ¬(y :: y :: rest).Nodup := by
  refine ⟨fun i => ?_, by simpa using (List.nodup_cons.mp nd).1, by simp⟩
  simp only [resultFor,amount,person,equal]
  rfl

/-- 同一自然人的合计低于、等于或高于四分之一时的精确界线。 -/
theorem inclusive_cut (ps : List Route) (i : Nat) :
    ((resultFor ps i).2.2 = true ↔ 1/4 ≤ amount i ps) ∧
    ((resultFor ps i).2.2 = false ↔ amount i ps < 1/4) := by
  simp [resultFor,Rat.not_le]

/- 以下公司 A、B、C、D 编号为 10–13。自然人甲、乙、丙、丁编号为 1–4。
   预期值直接写出，避免用被检函数产生答案。 -/
@[legal_auxiliary "示例输入的自然人直接持股简写"]
private def person (i : Nat) (q : Rat) : Stake := ⟨.inl i,q⟩

@[legal_auxiliary "示例输入的公司直接持股简写"]
private def company (c : Nat) (q : Rat) : Stake := ⟨.inr c,q⟩

@[legal_auxiliary "第二版指南正文第9页示例4的持股表"]
private def guide : List Register :=
  [⟨10,[person 1 (3/10),company 11 (7/10)]⟩,
   ⟨11,[person 2 (3/10),person 3 (1/5),company 12 (1/2)]⟩,
   ⟨12,[person 4 (1/2),person 3 (1/2)]⟩]

/-- 指南案例满足通用成功定理前提，C、B、A 依次编号 0、1、2。 -/
theorem guide_ranked :
    Ranked guide (fun c => 12 - c) ∧ (assess true guide 10).isSome := by
  constructor
  · simp [Ranked,Balanced,guide,person,company] <;> decide +kernel
  · decide +kernel

/-- 丙的两条路径分别为 14% 和 17.5%，先逐条筛选会漏掉丙。 -/
theorem guide_example_four :
    (match assess true guide 10 with
    | none => false
    | some out =>
      (out.routes.filter (·.person == 3)) ==
        [⟨[(10,7/10),(11,1/5)],3⟩,⟨[(10,7/10),(11,1/2),(12,1/2)],3⟩] &&
      out.people == [(1,3/10,true),(2,21/100,false),(4,7/40,false),(3,63/200,true)]) =
      true := by decide +kernel

@[legal_auxiliary "甲的直接份额固定为八分之一，间接份额为 n/10000"]
private def mixed (n : Nat) : List Register :=
  [⟨10,[person 1 (1/8),company 11 (1/2),person 2 (3/8)]⟩,
   ⟨11,[person 1 ((n : Rat)/5000),person 2 (1-(n : Rat)/5000)]⟩]

/-- 直接与间接持股相加得到 24.99%、25%、25.01%。 -/
theorem adjacent :
    ((assess true (mixed 1249) 10).map Report.people =
      some [(1,2499/10000,false),(2,7501/10000,true)]) ∧
    ((assess true (mixed 1250) 10).map Report.people =
      some [(1,1/4,true),(2,3/4,true)]) ∧
    ((assess true (mixed 1251) 10).map Report.people =
      some [(1,2501/10000,true),(2,7499/10000,true)]) := by decide +kernel

@[legal_auxiliary "B、C 共同经过 D，或仅更换 C 的自然人股东"]
private def branches (shared : Bool) (who : Nat) : List Register :=
  let a : Register := ⟨10,[company 11 (1/2), company 12 (1/2)]⟩
  if shared then
    [a,⟨11,[company 13 1]⟩,⟨12,[company 13 1]⟩,⟨13,[person 1 (1/4),person 2 (3/4)]⟩]
  else
    [a,⟨11,[person 1 (1/4),person 2 (3/4)]⟩,⟨12,[person who (1/4),person 2 (3/4)]⟩]

theorem shared_company :
    (match assess true (branches true 1) 10 with
    | none => false
    | some out =>
      out.routes == [⟨[(10,1/2),(11,1),(13,1/4)],1⟩,⟨[(10,1/2),(11,1),(13,3/4)],2⟩,
        ⟨[(10,1/2),(12,1),(13,1/4)],1⟩,⟨[(10,1/2),(12,1),(13,3/4)],2⟩] &&
      out.people == [(1,1/4,true),(2,3/4,true)]) = true := by decide +kernel

theorem changed_owner :
    (assess true (branches false 1) 10).map Report.people = some [(1,1/4,true),(2,3/4,true)] ∧
    (assess true (branches false 3) 10).map Report.people =
      some [(1,1/8,false),(3,1/8,false),(2,3/4,true)] := by decide +kernel

@[legal_auxiliary "甲直持 3/16，乙公司持有目标 1/4。只改变乙公司中 1/4 股权的最终持有人"]
private def sixteenth (who : Nat) : List Register :=
  [⟨10,[person 1 (3/16),company 11 (1/4),person 2 (9/16)]⟩,
   ⟨11,[person who (1/4),person 3 (3/4)]⟩]

/-- 甲经乙公司再得 1/16 时恰达 25%。换人为第四人后，两人都未达标。 -/
theorem sixteenth_owner :
    (assess true (sixteenth 1) 10).map Report.people =
      some [(1,1/4,true),(3,3/16,false),(2,9/16,true)] ∧
    (assess true (sixteenth 4) 10).map Report.people =
      some [(1,3/16,false),(4,1/16,false),(3,3/16,false),(2,9/16,true)] := by
  decide +kernel

/-- 未核实、缺表、重复登记、比例无效、循环均须停止。 -/
theorem invalid_inputs :
    (assess false guide 10).isNone ∧
    (assess true [] 10).isNone ∧
    (assess true [⟨10,[company 11 1]⟩] 10).isNone ∧
    (assess true [⟨10,[person 1 1]⟩,⟨10,[person 2 1]⟩] 10).isNone ∧
    (assess true [⟨10,[person 1 (1/2)]⟩] 10).isNone ∧
    (assess true [⟨10,[person 1 (1/2),person 1 (1/2)]⟩] 10).isNone ∧
    (assess true [⟨10,[person 1 1,person 2 (1/4)]⟩] 10).isNone ∧
    (assess true [⟨10,[person 1 1,person 2 0]⟩] 10).isNone ∧
    (assess true [⟨10,[company 11 1]⟩,⟨11,[company 10 1]⟩] 10).isNone := by decide +kernel

end CnLaw.Semantics.BeneficialOwnership.Equity
