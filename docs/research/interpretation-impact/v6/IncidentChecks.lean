import Masks
import CnLaw.Semantics.Economic.PersonalInformation.PiplIncident
namespace IncidentChecks
open CnLaw.Semantics.PiplIncident

def full : Notice := ⟨true,true,true,true,true,true⟩
def first : Response := ⟨true,some full,none⟩
def second : Response := ⟨true,some full,some ⟨false,true,true,true,true,true⟩⟩
def third : Response := ⟨false,none,none⟩
def base (r : Response) := r.remediedImmediately && r.toDepartment.any complete
def level (r : Response) : Nat :=
  if base r then match r.toIndividual with
  | none => 1
  | some n => if complete n then 0 else 2
  else 3

def duty : Facts := ⟨⟨.possible,.absent,.absent⟩,false,.noFinding⟩
def optional : Facts := { duty with effectivePrevention := true }
def inactive : Facts := ⟨⟨.absent,.absent,.absent⟩,false,.noFinding⟩
def mutant (f : Facts) (r : Response) :=
  passes f (if required f .notifyIndividual then r else {r with toIndividual := none})
def answer (i : Fin 4) (r : Response) :=
  [passes duty, passes optional, mutant optional, passes inactive].get i r

theorem profile (i : Fin 4) (r : Response) : answer i r = decide (level r ≤ i.val) := by
  have a : ∀ j, answer j r = decide (level r ≤ j.val) := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero,answer,Replay.getNext,List.get_cons_zero]
    rcases r with ⟨b,d,p⟩
    have d1 : required duty .notifyIndividual = true := rfl
    have d2 : required optional .notifyIndividual = false := rfl
    have d3 : required inactive .notifyIndividual = false := rfl
    have tr : triggered duty.incident = true := rfl
    have tr' : triggered optional.incident = true := rfl
    have tr'' : triggered inactive.incident = false := rfl
    have d4 (f : Facts) := (fixed_duties f).1
    have d5 (f : Facts) := (fixed_duties f).2
    cases p with
    | none =>
      cases b <;> cases z : d.any complete <;>
        simp [mutant,passes,d1,d2,d3,d4,d5,tr,tr',tr'',level,base,z] <;> decide
    | some n =>
      cases b <;> cases z : d.any complete <;> cases c : complete n <;>
        simp [mutant,passes,d1,d2,d3,d4,d5,tr,tr',tr'',level,base,z,c] <;> decide
  exact a i

theorem unique_first (r : Response) : level r = 1 ↔ r = first := by
  rcases r with ⟨b,d,p⟩
  cases b <;> cases d <;> cases p <;> simp [level,base,first,Option.any]
  all_goals
    first
    | (repeat' split) <;> decide
    | skip
  all_goals
    rename_i n
    cases n
    simp [complete,full,and_assoc]

theorem criterion (w : List Response) : Fixed.Separates answer w ↔
    ∀ b : Nat, 1 ≤ b → b ≤ 3 → ∃ r ∈ w, level r = b := by
  constructor
  · intro h b l u
    apply Classical.byContradiction
    intro no
    have e := h ⟨b-1,by omega⟩ ⟨b,by omega⟩ (by
      intro r hr
      have ne : level r ≠ b := fun a => no ⟨r,hr,a⟩
      simp only [profile,decide_eq_decide]
      omega)
    have := congrArg Fin.val e
    simp only at this
    omega
  · intro h i j eq
    have le (x y : Fin 4) (g : ∀ r ∈ w, answer x r = answer y r) : x.val ≤ y.val := by
      by_cases a : x.val = 0
      · omega
      obtain ⟨r,m,t⟩ := h x.val (by omega) (by omega)
      have := g r m
      simp [profile,t] at this
      exact this
    exact Fin.ext (Nat.le_antisymm (le i j eq) (le j i fun r m => (eq r m).symm))

theorem indispensable {w} (h : Fixed.Separates answer w) : first ∈ w := by
  obtain ⟨r,m,t⟩ := (criterion w).mp h 1 (by decide) (by decide)
  rwa [((unique_first r).mp t)] at m

def witnesses : Fin 3 → Response := [first,second,third].get
theorem matrix : ∀ i j, answer i (witnesses j) = Masks.chain i j := by decide

theorem minimum : Fixed.Separates answer [first,second,third] ∧
    ∀ w, Fixed.Separates answer w → 3 ≤ w.length := by
  constructor
  · apply (criterion _).mpr
    intro b l u
    have : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases this with rfl|rfl|rfl
    · exact ⟨first,by simp,rfl⟩
    · exact ⟨second,by simp,rfl⟩
    · exact ⟨third,by simp,rfl⟩
  · intro w h
    have g : [1,2,3] ⊆ w.map level := by
      intro b hb
      simp at hb
      exact List.mem_map.mpr ((criterion w).mp h b (by omega) (by omega))
    have := (by decide : [1,2,3].Nodup).length_le_of_subset g
    simpa using this

def mode (f : Facts) (changed : Bool) : Fin 4 :=
  if triggered f.incident then
    if required f .notifyIndividual then 0 else if changed then 2 else 1
  else 3

theorem reduction (f : Facts) (r : Response) (changed : Bool) :
    (if changed then mutant f r else passes f r) = answer (mode f changed) r := by
  have act (g : Facts) := (fixed_duties g).1
  have dep (g : Facts) := (fixed_duties g).2
  have da : triggered duty.incident = true := rfl
  have oa : triggered optional.incident = true := rfl
  have ia : triggered inactive.incident = false := rfl
  have di : required duty .notifyIndividual = true := rfl
  have oi : required optional .notifyIndividual = false := rfl
  by_cases a : triggered f.incident = true
  · by_cases b : required f .notifyIndividual = true
    · have h : mode f changed = 0 := by simp [mode,a,b]
      rw [h]
      change _ = passes duty r
      simp [passes,mutant,b,a,act,dep,di,da]
    · cases changed
      · have h : mode f false = 1 := by simp [mode,a,b]
        rw [h]
        change passes f r = passes optional r
        simp [passes,a,b,act,dep,oi,oa]
      · have h : mode f true = 2 := by simp [mode,a,b]
        rw [h]
        change mutant f r = mutant optional r
        simp [mutant,passes,a,b,act,dep,oi,oa]
  · have h : mode f changed = 3 := by simp [mode,a]
    rw [h]
    change _ = passes inactive r
    simp [mutant,passes,a,act,dep,ia]

theorem sorted_triple (x y z : Response) (a : level x ≤ level y) (b : level y ≤ level z) :
    Fixed.Separates answer [x,y,z] ↔ x = first ∧ level y = 2 ∧ level z = 3 := by
  rw [criterion,← unique_first]
  constructor
  · intro h
    obtain ⟨p,m,u⟩ := h 1 (by decide) (by decide)
    obtain ⟨q,n,v⟩ := h 2 (by decide) (by decide)
    obtain ⟨r,o,w⟩ := h 3 (by decide) (by decide)
    simp at m n o
    rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl <;>
      rcases o with rfl|rfl|rfl <;> omega
  · rintro ⟨f,g,h⟩ i l u
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl
    · exact ⟨x,by simp,f⟩
    · exact ⟨y,by simp,g⟩
    · exact ⟨z,by simp,h⟩
end IncidentChecks
