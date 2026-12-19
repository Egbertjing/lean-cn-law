import Fields
import IncidentChecks
import Erasure
import DayLoss

namespace Evidence
open Days Fields Rank CnLaw.Semantics.LegacyAcceptance

def lostDay (t : Test) :=
  proceduralStep some .draftNotice 0 (.beforeDeath none)
    (match t.kind with
     | .accept => .accepted 76 none
     | .waive => .waived 76 none
     | .silent => .noneEstablished) t.q none t.willing

theorem always_pending (t : Test) : lostDay t = .needsEvidence := by
  rcases t with ⟨q,k,w⟩
  cases k <;> simp [lostDay,proceduralStep,assessAt,anchor,legacyParty,Option.any]

def Amb (hq hs : Bool) (x : Input) :=
  ∃ n ≤ 76, (hq = false → Q x = Q ⟨n,x.t⟩) ∧ (hs = false → S x = S ⟨n,x.t⟩) ∧
    out x ≠ result x.t n

theorem status (n m q : Nat) (hn : n ≤ q) (hm : m ≤ q) (hq : 60 ≤ q)
    (e : assessAt some .draftNotice 0 (.beforeDeath (some n)) q none =
        assessAt some .draftNotice 0 (.beforeDeath (some m)) q none) :
    (n < q-60 ↔ m < q-60) ∧ (n = q-60 ↔ m = q-60) := by
  rw [window n q hn,window m q hm] at e
  (repeat' split at e) <;> first | contradiction | omega

theorem description (x : Input) (c : C x) (hq hs : Bool) :
    Amb hq hs x ↔
      (x.t.kind = .silent ∧ hq = true ∧ x.t.q = 120) ∨
      (x.t.kind ≠ .silent ∧ hs = true ∧ (hq = true ∨ x.t.q = 140 ∨ x.n < 60)) := by
  rcases x with ⟨n,q,k,w⟩
  change n ≤ 76 ∧ (q = 120 ∨ q = 140) at c
  have g : 77 ≤ q := by omega
  constructor
  · rintro ⟨m,l,a,b,ne⟩
    have A (e : hq = false) := status n m q (by omega) (by omega) (by omega) (a e)
    have B (e : hs = false) (z : k ≠ .silent) :
        (n < 16 ↔ m < 16) ∧ (n = 16 ↔ m = 16) := by
      have u : atDay ⟨n,q,k,w⟩ 76 = atDay ⟨m,q,k,w⟩ 76 := by
        cases k <;> simp [S] at z b <;> exact b e
      exact status n m 76 c.1 l (by decide) u
    have d : ¬ ((n < center ⟨q,k,w⟩ ↔ m < center ⟨q,k,w⟩) ∧
        (n = center ⟨q,k,w⟩ ↔ m = center ⟨q,k,w⟩)) := by
      rintro ⟨a1,a2⟩
      apply ne
      simp only [out,normal ⟨q,k,w⟩ n g c.1,normal ⟨q,k,w⟩ m g l,a1,a2]
    by_cases z : k = .silent
    · subst k
      left
      simp only [center] at d
      exact ⟨rfl,by cases e : hq; exact False.elim (d (A e)); rfl,by change q = 120; omega⟩
    · right
      have u : center ⟨q,k,w⟩ = 16 := by cases k <;> first | rfl | contradiction
      rw [u] at d
      refine ⟨z,by cases e : hs; exact False.elim (d (B e z)); rfl,?_⟩
      cases e : hq
      · have := A e
        simp only
        omega
      · exact Or.inl rfl
  · intro h
    have pair (i j : Nat) (li : i ≤ 76) (lj : j ≤ 76)
        (ai : hq = false → Q ⟨n,q,k,w⟩ = Q ⟨i,q,k,w⟩)
        (aj : hq = false → Q ⟨n,q,k,w⟩ = Q ⟨j,q,k,w⟩)
        (bi : hs = false → S ⟨n,q,k,w⟩ = S ⟨i,q,k,w⟩)
        (bj : hs = false → S ⟨n,q,k,w⟩ = S ⟨j,q,k,w⟩)
        (d : result ⟨q,k,w⟩ i ≠ result ⟨q,k,w⟩ j) : Amb hq hs ⟨n,q,k,w⟩ := by
      by_cases eq : out ⟨n,q,k,w⟩ = result ⟨q,k,w⟩ i
      · exact ⟨j,lj,aj,bj,eq.symm ▸ d⟩
      · exact ⟨i,li,ai,bi,eq⟩
    simp only at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨a,rfl,b⟩
    · apply pair 0 60 (by decide) (by decide) (by simp) (by simp) (by intro; rfl) (by intro; rfl)
      cases w <;> decide
    · have eq (m : Nat) (l : m ≤ 16) (e : hq = false) :
          Q ⟨n,q,k,w⟩ = Q ⟨m,q,k,w⟩ := by
        have u : n+60 < q := by simp [e] at b; omega
        simp only [Q,atDay,window n q (by omega),window m q (by omega)]
        (repeat' split) <;> first | omega | rfl
      apply pair 0 16 (by decide) (by decide) (eq 0 (by decide)) (eq 16 (by decide))
        (by simp) (by simp)
      rw [normal ⟨q,k,w⟩ 0 g (by decide),normal ⟨q,k,w⟩ 16 g (by decide)]
      cases k <;> simp [center] at a ⊢

def code (n : Nat) : Fin 5 := ⟨five n,by unfold five; (repeat' split) <;> decide⟩

theorem restore (x y : Nat) (hx : x ≤ 76) (hy : y ≤ 76) (lost : List (Fin 5))
    (l : lost.length ≤ 1) (eq : ∀ i, i ∉ lost →
      Erasure.signature (code x) i = Erasure.signature (code y) i) : Same old x y := by
  have g : code x = code y := Erasure.five lost l _ _ (fun i _ => eq i)
  rw [classes old hx hy,old_rank,old_rank]
  exact congrArg Fin.val g

theorem combined_loss (x : Input) (c : C x) :
    (Amb true true x ∧ ¬ Amb true false x ∧ ¬ Amb false true x) ↔
      x.t.kind ≠ .silent ∧ x.t.q = 120 ∧ 60 ≤ x.n := by
  rw [description x c,description x c,description x c]
  have := c.2
  by_cases z : x.t.kind = .silent <;> simp [z] <;> omega

theorem disjoint (x : Input) (c : C x) : ¬ (Amb true false x ∧ Amb false true x) := by
  rw [description x c,description x c]
  by_cases z : x.t.kind = .silent <;> simp [z]


open IncidentChecks CnLaw.Semantics.PiplIncident in
theorem unique_loss (w : List Response) : ¬ Erasure.Robust id answer w 1 := by
  intro h
  have g : (0 : Fin 4) = 1 := h [first] (by simp) 0 1 (by
    intro r _ ne
    have d : level r ≠ 1 := fun e => ne (by simp [(unique_first r).mp e])
    rw [profile,profile,decide_eq_decide]
    change level r ≤ 0 ↔ level r ≤ 1
    omega)
  contradiction

end Evidence
