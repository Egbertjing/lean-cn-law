import AdaptiveCases
namespace Fault
open Adaptive
variable {T G : Type} {n : Nat}
def Done (D : Fin n → Prop) := ∃ k : Nat, ∀ i, D i → i.val = k
def Can (r : Fin n → T → Bool) (dead : T → T → Prop) :
    Nat → Nat → (T → Prop) → (Fin n → Prop) → Prop
  | 0, _, _, D => Done D
  | d+1, t, A, D => Done D ∨ ∃ q, A q ∧
      (∀ b, Can r dead d t A (fun i => D i ∧ r i q = b)) ∧
      (0 < t → Can r dead d (t-1) (fun u => A u ∧ ¬dead q u) D)

def Win (r : Fin n → T → Bool) (dead : T → T → Prop) (d t : Nat) :=
  Can r dead d t (fun _ => True) (fun _ => True)
variable {r : Fin n → T → Bool} {dead : T → T → Prop} {d t k : Nat}
  {A : T → Prop} {D : Fin n → Prop}

theorem clean (h : Can r dead d t A D) :
    ∃ p, ∀ i, D i → run (r i) d p = some i.val := by
  induction d generalizing D with
  | zero =>
    rw [Can] at h
    obtain ⟨v,hv⟩ := h
    exact ⟨.leaf v,fun i hi => by simp [run,hv i hi]⟩
  | succ d ih =>
    rw [Can] at h
    rcases h with ⟨v,hv⟩ | ⟨q,_,ok,_⟩
    · exact ⟨.leaf v,fun i hi => by simp [run,hv i hi]⟩
    obtain ⟨l,hl⟩ := ih (ok false)
    obtain ⟨u,hu⟩ := ih (ok true)
    refine ⟨.ask q l u, fun i hi => ?_⟩
    cases e : r i q
    · simpa [run,e] using hl i ⟨hi,e⟩
    · simpa [run,e] using hu i ⟨hi,e⟩

theorem lower (hn : 2 ≤ n) (best : Best r k)
    (h : Can r dead d t A (fun _ => True)) : k+t ≤ d := by
  have bad : ¬Done (n := n) (fun _ => True) := by
    rintro ⟨v,hv⟩
    have a : 0 = v := hv ⟨0,by omega⟩ trivial
    have b : 1 = v := hv ⟨1,by omega⟩ trivial
    omega
  induction d generalizing t A with
  | zero => rw [Can] at h; exact (bad h).elim
  | succ d ih =>
    cases t with
    | zero =>
      obtain ⟨p,hp⟩ := clean h
      exact best.2 _ p (fun i => hp i trivial)
    | succ t =>
      rw [Can] at h
      obtain ⟨_,_,_,fail⟩ := h.resolve_left bad
      have := ih (fail (by omega))
      omega

def Supply (r : Fin n → T → Bool) (dead : T → T → Prop) (A : T → Prop) (t : Nat) :=
  ∀ q, ∀ lost : List T, lost.length ≤ t →
    ∃ u, A u ∧ (∀ e ∈ lost, ¬dead e u) ∧ ∀ i, r i u = r i q

theorem liftTree (s : Supply r dead A t) (p : Tree T)
    (ok : ∀ i, D i → run (r i) k p = some i.val) (fuel : k+t ≤ d) :
    Can r dead d t A D := by
  induction d generalizing k t A D p with
  | zero =>
    rw [Can]
    have : k = 0 := by omega
    subst k
    cases p with
    | leaf v => exact ⟨v,fun i hi => by simpa [run] using (ok i hi).symm⟩
    | ask q l u => exact ⟨0,fun i hi => by have := ok i hi; simp [run] at this⟩
  | succ d ih =>
    rw [Can]
    cases p with
    | leaf v => exact .inl ⟨v,fun i hi => by simpa [run] using (ok i hi).symm⟩
    | ask q l u =>
      cases k with
      | zero => exact .inl ⟨0,fun i hi => by have := ok i hi; simp [run] at this⟩
      | succ k =>
        obtain ⟨v,hv,_,eq⟩ := s q [] (by simp)
        refine .inr ⟨v,hv,fun b => ih (k:=k) s (if b then u else l) ?_ (by omega),fun ht => ?_⟩
        · intro i hi
          have e := (eq i).symm.trans hi.2
          simpa [run,e] using ok i hi.1
        apply ih _ _ ok (by omega)
        intro w lost hl
        obtain ⟨z,hz,hf,he⟩ := s w (v::lost) (by simp; omega)
        exact ⟨z,⟨hz,hf v (by simp)⟩,fun e m => hf e (by simp [m]),he⟩

theorem retry (hn : 2 ≤ n) (best : Best r k) :
    Win r (fun _ _ => False) d t ↔ k+t ≤ d := by
  refine ⟨fun h => lower hn best h,fun f => ?_⟩
  obtain ⟨p,hp⟩ := best.1
  exact liftTree (fun q _ _ => ⟨q,trivial,fun _ _ h => h,fun _ => rfl⟩)
    p (fun i _ => hp i) f

theorem chain_retry {X : Type} {a : X → T → Bool} (c : Fixed.Chain a k) (hk : 0 < k) :
    Win (fun i => a (c.row i)) (fun _ _ => False) d t ↔ Fixed.ceilLog (k+1)+t ≤ d :=
  retry (by omega) (chain_min c)

theorem singleton (a : Fin 1 → T → Bool) : Win a dead 0 t := by
  unfold Win
  rw [Can]
  exact ⟨0,fun i _ => by omega⟩

def outage (g : T → G) (q u : T) := g q = g u

theorem escape [DecidableEq G] {g : T → G} (h : Can r (outage g) d t A D)
    (i j : Fin n) (hi : D i) (hj : D j) (ne : i ≠ j)
    (lost : List G) (hl : lost.length ≤ t) :
    ∃ q, A q ∧ r i q ≠ r j q ∧ g q ∉ lost := by
  induction d generalizing t A D lost with
  | zero =>
    rw [Can] at h
    obtain ⟨_,e⟩ := h
    exact (ne (Fin.ext ((e i hi).trans (e j hj).symm))).elim
  | succ d ih =>
    rw [Can] at h
    rcases h with ⟨_,e⟩ | ⟨q,hq,ok,fail⟩
    · exact (ne (Fin.ext ((e i hi).trans (e j hj).symm))).elim
    by_cases same : r i q = r j q
    · exact ih (ok (r j q)) ⟨hi,same⟩ ⟨hj,rfl⟩ lost hl
    by_cases m : g q ∈ lost
    · have lt := List.length_pos_of_mem m
      obtain ⟨u,hu,sep,out⟩ := ih (fail (by omega)) hi hj (lost.erase (g q))
        (by rw [List.length_erase_of_mem m]; omega)
      exact ⟨u,hu.1,sep,fun mem => out ((List.mem_erase_of_ne (Ne.symm hu.2)).mpr mem)⟩
    exact ⟨q,hq,same,m⟩

def step (n : Nat) (cut : T → Nat) (i : Fin n) (q : T) := decide (cut q ≤ i.val)
def Covers (n : Nat) (cut : T → Nat) (g : T → G) (t : Nat) :=
  ∀ b : Nat, 0 < b → b < n → ∀ lost : List G, lost.length ≤ t →
    ∃ q, cut q = b ∧ g q ∉ lost

theorem threshold [DecidableEq G] (hn : 2 ≤ n) (cut : T → Nat)
    (valid : ∀ q, 0 < cut q ∧ cut q < n) (g : T → G) :
    Win (step n cut) (outage g) d t ↔ Covers n cut g t ∧ Fixed.ceilLog n+t ≤ d := by
  have base : Covers n cut g t → Best (step n cut) (Fixed.ceilLog n) := by
    intro cv
    apply cuts_optimal
    intro b hb hbn
    obtain ⟨q,e,_⟩ := cv b hb hbn [] (by simp)
    exact ⟨q,fun i => by simp [step,e]⟩
  constructor
  · intro win
    have cv : Covers n cut g t := by
      intro b hb hbn lost hl
      obtain ⟨q,_,sep,out⟩ := escape win ⟨b-1,by omega⟩ ⟨b,hbn⟩ trivial trivial
        (by intro e; have := congrArg Fin.val e; simp at this; omega) lost hl
      refine ⟨q,?_,out⟩
      simp [step] at sep
      omega
    exact ⟨cv,lower hn (base cv) win⟩
  · rintro ⟨cv,f⟩
    obtain ⟨p,hp⟩ := (base cv).1
    refine liftTree ?_ p (fun i _ => hp i) f
    intro q lost hl
    obtain ⟨u,e,out⟩ := cv _ (valid q).1 (valid q).2 (lost.map g) (by simpa)
    exact ⟨u,trivial,fun v m eq => out (List.mem_map.mpr ⟨v,m,eq⟩),
      fun i => by simp [step,e]⟩

open IncidentChecks CnLaw.Semantics.PiplIncident
theorem incident_retry : Win answer (fun _ _ => False) d t ↔ 2+t ≤ d :=
  retry (by decide) AdaptiveCases.pipl_best

theorem incident_out [DecidableEq G] (g : Response → G) (ht : 0 < t) :
    ¬Win answer (outage g) d t := by
  intro win
  obtain ⟨q,_,sep,out⟩ := escape win 0 1 trivial trivial (by decide) [g first] (by simp; omega)
  rw [profile,profile] at sep
  have e : level q = 1 := by
    change decide (level q ≤ 0) ≠ decide (level q ≤ 1) at sep
    simp at sep
    omega
  exact out (by simp [(unique_first q).mp e])
end Fault
