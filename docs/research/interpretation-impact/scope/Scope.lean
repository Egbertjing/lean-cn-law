/-!
An isolated study of safe reuse. No conclusion about a case follows from
a change to a string. These lemmas use explicit, shared input domains.
-/
namespace InterpretationScope

/- One known insertion can have more than one valid history. -/
variable {A : Type} [DecidableEq A]

def inject (a t : List A) (i : Nat) := a.take i ++ t ++ a.drop i

def sites (a t b : List A) :=
  (List.range (a.length + 1)).filter fun i => decide (inject a t i = b)

theorem exactSites (a t b : List A) (i : Nat) :
    i ∈ sites a t b ↔ i ≤ a.length ∧ inject a t i = b := by
  simp [sites, Nat.lt_succ_iff]

theorem keepsAll (l t r : List A) :
    l.length ∈ sites (l ++ r) t (l ++ t ++ r) := by
  rw [exactSites]
  simp [inject]

theorem allExplained (a t b : List A) (i : Nat) :
    i ∈ sites a t b ↔ ∃ l r, a = l ++ r ∧ b = l ++ t ++ r ∧ i = l.length := by
  constructor
  · intro h
    obtain ⟨le, k⟩ := (exactSites _ _ _ _).mp h
    exact ⟨a.take i, a.drop i, (List.take_append_drop _ _).symm, k.symm,
      by simp [List.length_take, Nat.min_eq_left le]⟩
  · rintro ⟨l, r, rfl, rfl, rfl⟩
    exact keepsAll l t r

theorem noWrongLength (a t b : List A) (i : Nat) (m : i ∈ sites a t b) :
    b.length = a.length + t.length := by
  obtain ⟨l, r, rfl, rfl, rfl⟩ := (allExplained _ _ _ _).mp m
  simp only [List.length_append]
  omega

theorem ambiguity (w : A) : sites [w] [w] [w, w] = [0, 1] := by
  simp [sites, List.range_succ, inject]

omit [DecidableEq A] in
theorem noLocator (w : A) :
    ¬∃ f : List A → List A → Nat, ∀ l r, f (l ++ r) (l ++ [w] ++ r) = l.length := by
  rintro ⟨f, h⟩
  have p := h [] [w]
  have q := h [w] []
  simp at p q
  exact Nat.zero_ne_one (p.symm.trans q)

/- Across versions, atom agreement and matching successors in BOTH directions suffice. -/
variable {W V K H : Type}

inductive F (K : Type) where
  | atom (k : K)
  | neg (p : F K)
  | both (p q : F K)
  | except (base defeat : F K)
  | box (p : F K)
deriving Repr

structure Model (W K : Type) where
  holds : W → K → Prop
  step : W → W → Prop

def sat (m : Model W K) (x : W) : F K → Prop
  | .atom a => m.holds x a
  | .neg p => ¬sat m x p
  | .both p q => sat m x p ∧ sat m x q
  | .except p q => sat m x p ∧ ¬sat m x q
  | .box p => ∀ y, m.step x y → sat m y p

def tr (rename : K → H) : F K → F H
  | .atom a => .atom (rename a)
  | .neg p => .neg (tr rename p)
  | .both p q => .both (tr rename p) (tr rename q)
  | .except p q => .except (tr rename p) (tr rename q)
  | .box p => .box (tr rename p)

structure Aligned (m : Model W K) (n : Model V H) (rename : K → H)
    (link : W → V → Prop) : Prop where
  atom : ∀ x y, link x y → ∀ k, m.holds x k ↔ n.holds y (rename k)
  forth : ∀ x y, link x y → ∀ u, m.step x u → ∃ v, n.step y v ∧ link u v
  back : ∀ x y, link x y → ∀ v, n.step y v → ∃ u, m.step x u ∧ link u v

theorem transfer {m : Model W K} {n : Model V H} {r : K → H} {L : W → V → Prop}
    (h : Aligned m n r L) (p : F K) (x : W) (y : V) (a : L x y) :
    sat m x p ↔ sat n y (tr r p) := by
  induction p generalizing x y with
  | atom k => exact h.atom x y a k
  | neg p ih => exact not_congr (ih x y a)
  | both p q ip iq => exact and_congr (ip x y a) (iq x y a)
  | except p q ip iq => exact and_congr (ip x y a) (not_congr (iq x y a))
  | box p ih =>
    constructor
    · intro k v sv
      obtain ⟨u, su, t⟩ := h.back x y a v sv
      exact (ih u v t).mp (k u su)
    · intro k u su
      obtain ⟨v, sv, t⟩ := h.forth x y a u su
      exact (ih u v t).mpr (k v sv)

/- Negating a requirement differs from requiring a negative outcome. -/
theorem moveNeg (R P : W → Prop) :
    ((¬∀ y, R y → P y) ↔ (∀ y, R y → ¬P y)) ↔
      (∃ x, R x) ∧ (∀ x y, R x → R y → P x → P y) := by
  constructor
  · intro t
    constructor
    · apply Classical.byContradiction
      intro none
      exact t.mpr (fun x r => (none ⟨x, r⟩).elim) fun x r => (none ⟨x, r⟩).elim
    · intro x y rx ry a
      exact Classical.byContradiction fun b => t.mp (fun h => b (h y ry)) x rx a
  · rintro ⟨⟨x, r⟩, same⟩
    exact ⟨fun no y sy p => no fun z sz => same y z sy sz p, fun h k => h x r (k x r)⟩

theorem nonemptyMatters :
    ¬((¬∀ _ : Bool, False → True) ↔ ∀ _ : Bool, False → ¬True) :=
  fun h => h.mpr (fun _ f => f.elim) fun _ _ => trivial

theorem mixed : (¬∀ b : Bool, b = true) ∧ ¬(∀ b : Bool, ¬b = true) :=
  ⟨fun h => Bool.noConfusion (h false), fun h => h true rfl⟩

theorem scopesDiffer (P Q : Prop) :
    (¬(P ∧ Q) ↔ (¬P ∧ Q)) ↔ Q := by
  constructor
  · intro h
    exact Classical.byContradiction fun n => n (h.mp (fun a => n a.2)).2
  · intro q
    exact ⟨fun h => ⟨fun p => h ⟨p, q⟩, q⟩, fun h a => h.1 a.1⟩

/- A change is observable only when every enclosing exception passes it. -/

def chain (xs : List Bool) (tailBit : Bool) :=
  xs.foldr (fun b rest => b && !rest) tailBit

theorem layer (xs : List Bool) (a b : Bool) :
    chain xs a ≠ chain xs b ↔ (∀ i ∈ xs, i = true) ∧ a ≠ b := by
  induction xs with
  | nil => simp [chain]
  | cons x xs ih =>
    change (x && !chain xs a) ≠ (x && !chain xs b) ↔ _
    cases x <;> simp [ih]

theorem cut (left right : List Bool) (a : Bool) :
    chain (left ++ right) a = chain left (chain right a) := by simp [chain]

theorem localEdit (left right : List Bool) (a b : Bool) :
    chain (left ++ (a :: right)) false ≠ chain (left ++ (b :: right)) false ↔
      (∀ i ∈ left, i = true) ∧ chain right false = false ∧ a ≠ b := by
  rw [cut, cut, layer]
  change (_ ∧ (a && !(chain right false)) ≠ (b && !(chain right false))) ↔ _
  cases chain right false <;> simp

def nested (p q r : Bool) := p && !(q && !r)

def flat (p q r : Bool) := p && !q && !r

theorem collapse (p q r : Bool) :
    nested p q r ≠ flat p q r ↔ p = true ∧ r = true := by
  cases p <;> cases q <;> cases r <;> decide

theorem unguarded (p q r : Bool) :
    nested p q r ≠ ((p && !q) || r) ↔ p = false ∧ r = true := by
  cases p <;> cases q <;> cases r <;> decide

/- A local gate only. Leaving it open does not decide the final outcome. -/

def refusal16 (a b c d : Bool) := a && b && !(c || d)

def passes16 (a b c d : Bool) := nested a b (c || d)

theorem gate16 (a b c d : Bool) :
    passes16 a b c d = (a && !(refusal16 a b c d)) ∧
      (passes16 a b c d || refusal16 a b c d) = a ∧
      (passes16 a b c d && refusal16 a b c d) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem noVerdict (a b c d : Bool) (h : passes16 a b c d = true) :
    ∃ x y : Bool, (passes16 a b c d && x) ≠ (passes16 a b c d && y) :=
  ⟨false, true, by simp [h]⟩

/-- Losing the restriction to one specific ground matters when another ground is raised. -/
theorem onlyGround (invokes other : Bool) :
    (invokes && !other) ≠ invokes ↔ invokes = true ∧ other = true := by
  cases invokes <;> cases other <;> decide

/- Each missing field may take either value. Both versions use the SAME completion. -/

def agrees (v : Option Bool) (x : Bool) := v = none ∨ v = some x

def hi (v : Option Bool) := v.getD true

theorem hiMatches (v : Option Bool) : agrees v (hi v) := by
  cases v <;> simp [agrees, hi]

theorem hiFalse (v : Option Bool) : hi v = false ↔ v = some false := by
  cases v <;> simp [hi]

def Safe (a b c d : Option Bool) :=
  ∀ x y z w : Bool, agrees a x → agrees b y → agrees c z → agrees d w →
    passes16 x y z w = flat x y (z || w)

theorem safeExact (a b c d : Option Bool) :
    Safe a b c d ↔ a = some false ∨ (c = some false ∧ d = some false) := by
  constructor
  · intro h
    have e := h _ _ _ _ (hiMatches a) (hiMatches b) (hiMatches c) (hiMatches d)
    have n : ¬ (hi a = true ∧ (hi c || hi d) = true) :=
      fun q => (collapse ..).mpr q e
    rw [←hiFalse, ←hiFalse, ←hiFalse]
    cases ha : hi a <;> cases hc : hi c <;> cases hd : hi d <;> simp_all
  · intro h x y z w ax _ cz dw
    apply Classical.byContradiction
    intro ne
    obtain ⟨px, v⟩ := (collapse x y (z || w)).mp ne
    rcases h with ha|⟨hc, hd⟩
    · simp [agrees, ha, px] at ax
    · simp [agrees, hc] at cz
      simp [agrees, hd] at dw
      simp [cz, dw] at v

theorem alwaysChange (a b c d : Option Bool) :
    (∀ x y z w : Bool, agrees a x → agrees b y → agrees c z → agrees d w →
      passes16 x y z w ≠ flat x y (z || w)) ↔
      a = some true ∧ (c = some true ∨ d = some true) := by
  have fit (e : Option Bool) : agrees e (e.getD false) := by cases e <;> simp [agrees]
  constructor
  · intro h
    have t := (collapse ..).mp (h _ _ _ _ (fit a) (fit b) (fit c) (fit d))
    have get (e : Option Bool) : e.getD false = true ↔ e = some true := by
      cases e <;> simp
    simpa only [Bool.or_eq_true, get] using t
  · rintro ⟨ha, h⟩ x y z w ax _ cz dw
    apply (collapse x y (z || w)).mpr
    simp [agrees, ha] at ax
    refine ⟨ax, ?_⟩
    rcases h with hc|hd
    · simp [agrees, hc] at cz
      simp [cz]
    · simp [agrees, hd] at dw
      simp [dw]

/- A change of term matters only on inputs not settled by the other ground. -/

def onGround (ex human property intent gross : Bool) :=
  ex && (human || (property && (intent || gross)))

theorem humanDelta (ex old new property intent gross : Bool) :
    onGround ex old property intent gross ≠ onGround ex new property intent gross ↔
      ex = true ∧ old ≠ new ∧ (property && (intent || gross)) = false := by
  cases ex <;> cases old <;> cases new <;> cases property <;>
    cases intent <;> cases gross <;> decide

theorem reusable {X : Type} (D : X → Prop) (e h k p i g : X → Bool) :
    (∀ x, D x → onGround (e x) (h x) (p x) (i x) (g x) =
                 onGround (e x) (k x) (p x) (i x) (g x)) ↔
    (∀ x, D x → e x = true → (p x && (i x || g x)) = false → h x = k x) := by
  constructor
  · intro eq x d en off
    exact Classical.byContradiction fun ne =>
      (humanDelta ..).mpr ⟨en, ne, off⟩ (eq x d)
  · intro keep x d
    apply Classical.byContradiction
    intro ne
    obtain ⟨en, sep, off⟩ := (humanDelta ..).mp ne
    exact sep (keep x d en off)

theorem maskedChange :
    onGround true false true false true = onGround true true true false true ∧
    onGround true false false false true ≠ onGround true true false false true := by decide

/- Truth preservation does not grant permission to carry over a source. -/

def canReuse {X S : Type} (facts : X → Prop) (before after : X → Bool) (src dst : S) :=
  src = dst ∧ (∃ x, facts x) ∧ ∀ x, facts x → before x = after x

theorem sameValuesNewSource {X S : Type} (facts : X → Prop) (f : X → Bool)
    {src dst : S} (change : src ≠ dst) : ¬canReuse facts f f src dst :=
  fun h => change h.1

theorem emptyDomain {X S : Type} (f g : X → Bool) (src dst : S) :
    ¬canReuse (fun _ => False) f g src dst :=
  fun h => h.2.1.elim fun _ h => h

end InterpretationScope
