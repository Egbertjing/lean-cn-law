import Adaptive
import IncidentChecks
import Rank

namespace AdaptiveCases
open Adaptive
open CnLaw.Semantics.PiplIncident IncidentChecks

-- Left edges are false. Right edges are true.
def health : Tree (Fin 2) := .ask 0 (.ask 1 (.leaf 0) (.leaf 2)) (.leaf 1)
def science : Tree (Fin 2) := .ask 0 (.leaf 0) (.ask 1 (.leaf 1) (.leaf 2))
def firearm : Tree (Fin 3) :=
  .ask 0 (.leaf 0) (.ask 1 (.ask 2 (.leaf 4) (.leaf 3)) (.ask 2 (.leaf 2) (.leaf 1)))
def assembly : Tree (Fin 3) :=
  .ask 0 (.ask 1 (.leaf 2) (.ask 2 (.leaf 1) (.leaf 3)))
    (.ask 1 (.ask 2 (.leaf 0) (.leaf 4)) (.leaf 5))

theorem health_best : Best Replay.Health.bits 2 :=
  optimum (p := health) (by unfold Solves; decide)
theorem science_best : Best Replay.Science.bits 2 :=
  optimum (p := science) (by unfold Solves; decide)
theorem firearm_best : Best Replay.Firearms.bits 3 :=
  optimum (p := firearm) (by unfold Solves; decide)
theorem assembly_best : Best Replay.Assembly.bits 3 :=
  optimum (p := assembly) (by unfold Solves; decide)

def pipl : Tree Response :=
  .ask second (.ask first (.leaf 0) (.leaf 1)) (.ask third (.leaf 2) (.leaf 3))

theorem pipl_best : Best answer 2 := optimum (p := pipl) (by unfold Solves; decide)

theorem one_more {T : Type} {n} (r : Fin n → T → Bool) (p : Tree T)
    (i j k : Fin n) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (u : run (r i) 1 p = some i.val) (v : run (r j) 1 p = some j.val)
    (w : run (r k) 1 p = some k.val) : False := by
  let row : Fin 3 → Fin n := [i,j,k].get
  have inj : ∀ x y, row x = row y → x = y := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,row,Replay.getNext,List.get_cons_zero]
    simp [a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]
  have ok : ∀ x, run (r (row x)) 1 p = some (row x).val := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,row,Replay.getNext,List.get_cons_zero]
    simp [u,v,w]
  have z := Fixed.count (fun x => (row x).val) (outputs 1 p)
    (fun x => reached _ _ _ _ (ok x)) (fun x y e => inj x y (Fin.ext e))
  have g := size 1 p
  omega

theorem root_required (t : Response) (l u : Tree Response)
    (h : Solves answer 2 (.ask t l u)) : level t = 2 := by
  have below (i : Fin 4) (a : i.val < level t) : run (answer i) 1 l = some i.val := by
    have e := h i
    rw [run,ite_eq_right (by rw [profile]; simp; omega)] at e
    exact e
  have above (i : Fin 4) (a : level t ≤ i.val) : run (answer i) 1 u = some i.val := by
    have e := h i
    rw [run,ite_eq_left (by rw [profile]; exact decide_eq_true a)] at e
    exact e
  rcases Nat.lt_trichotomy (level t) 2 with s|s|s
  · exact False.elim (one_more answer u 1 2 3 (by decide) (by decide) (by decide)
      (above 1 (by change level t ≤ 1; omega)) (above 2 (by change level t ≤ 2; omega))
      (above 3 (by change level t ≤ 3; omega)))
  · exact s
  · exact False.elim (one_more answer l 0 1 2 (by decide) (by decide) (by decide)
      (below 0 (by change 0 < level t; omega)) (below 1 (by change 1 < level t; omega))
      (below 2 (by change 2 < level t; omega)))

theorem second_required (q : Response) (l u : Tree Response)
    (h : Solves answer 2 (.ask q l u)) :
    ∃ x y, l = .ask first x y := by
  have hq := root_required q l u h
  have f (i : Fin 4) (a : i.val < 2) : run (answer i) 1 l = some i.val := by
    have e := h i
    rw [run,ite_eq_right (by rw [profile,hq]; simp; omega)] at e
    exact e
  have a := f 0 (by decide)
  have b := f 1 (by decide)
  cases l with
  | leaf => simp [run] at a b; omega
  | ask t x y =>
    have g : level t = 1 := by
      by_cases d : answer 0 t = answer 1 t
      · rw [run,d] at a
        rw [run] at b
        generalize (if answer 1 t then y else x) = w at a b
        cases w <;> simp [run] at a b <;> omega
      rw [profile,profile,decide_eq_decide] at d
      change ¬ (level t ≤ 0 ↔ level t ≤ 1) at d
      omega
    exact ⟨x,y,by rw [(unique_first t).mp g]⟩

def threshold : Tree Nat :=
  .ask 2 (.ask 3 (.ask 4 (.leaf 4) (.leaf 3)) (.leaf 2)) (.ask 1 (.leaf 1) (.leaf 0))
theorem five_best : Best Rank.threshold 3 :=
  optimum (p := threshold) (by unfold Solves; decide)

def policy (q l u : Response) : Tree Response :=
  .ask q (.ask l (.leaf 0) (.leaf 1)) (.ask u (.leaf 2) (.leaf 3))

theorem policy_exact (q l u : Response) :
    Solves answer 2 (policy q l u) ↔ level q = 2 ∧ l = first ∧ level u = 3 := by
  constructor
  · intro h
    have root := root_required _ _ _ h
    obtain ⟨x,y,e⟩ := second_required _ _ _ h
    have g : l = first := by injection e
    refine ⟨root,g,?_⟩
    have two := h 2
    have three := h 3
    have u2 : answer 2 q = true := by rw [profile,root]; decide
    have u3 : answer 3 q = true := by rw [profile,root]; decide
    simp only [policy,run,u2,u3,ite_true] at two three
    by_cases v : level u ≤ 2
    · have a : answer 2 u = true := by rw [profile]; exact decide_eq_true v
      rw [ite_eq_left a,run] at two
      contradiction
    by_cases w : level u ≤ 3
    · omega
    · have a : ¬answer 3 u = true := by rw [profile]; exact fun b => w (of_decide_eq_true b)
      rw [ite_eq_right a,run] at three
      contradiction
  · rintro ⟨a,rfl,b⟩
    unfold Solves
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    have f : level first = 1 := rfl
    have q0 : answer 0 q = false := by rw [profile,a]; decide
    have q1 : answer (Fin.succ (0 : Fin 3)) q = false := by rw [profile,a]; decide
    have q2 : answer (Fin.succ (Fin.succ (0 : Fin 2))) q = true := by rw [profile,a]; decide
    have q3 : answer (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) q = true := by rw [profile,a]; decide
    simp only [policy,run,q0,q1,q2,q3,Bool.false_eq_true,ite_false,ite_true]
    simp only [profile,b,f]
    decide

theorem interval_best (m : Nat) :
    Best (@Intervals.ask m) (Fixed.ceilLog m) := by
  apply cuts_optimal
  intro b _ _
  refine ⟨(b,m),?_⟩
  intro i
  simp [Intervals.ask,i.isLt]
end AdaptiveCases
