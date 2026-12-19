import Days
namespace Fields
open Days CnLaw.Semantics.LegacyAcceptance

structure Input where
  n : Nat
  t : Test

def C (x : Input) := x.n ≤ 76 ∧ (x.t.q = 120 ∨ x.t.q = 140)
def B (x : Input) := C x ∧ x.t.q = 140 ∧ x.t.kind ≠ .silent
def A (x : Input) := B x ∧ x.t.kind = .accept ∧ x.t.willing = false
def out (x : Input) := result x.t x.n
def atDay (x : Input) (d : Nat) :=
  assessAt some .draftNotice 0 (.beforeDeath (some x.n)) d none
def Q (x : Input) := atDay x x.t.q
def S (x : Input) := match x.t.kind with
  | .silent => none
  | _ => some (atDay x 76)
def O (x : Input) := match x.t.kind with
  | .silent => none
  | _ => some (decide (76 ≤ x.t.q))

structure Keep where
  q : Bool
  s : Bool
  t : Bool
  o : Bool
  w : Bool

def Agree (k : Keep) (x y : Input) :=
  (k.q = true → Q x = Q y) ∧ (k.s = true → S x = S y) ∧
  (k.t = true → x.t.kind = y.t.kind) ∧ (k.o = true → O x = O y) ∧
  (k.w = true → x.t.willing = y.t.willing)

def Enough (D : Input → Prop) (k : Keep) :=
  ∀ x y, D x → D y → Agree k x y → out x = out y

def recover (q : Window) (s : Option Window) (kind : Kind) (w : Bool) :=
  match kind with
  | .silent => legacyParty .noDeclaration q w
  | k => match s with
    | some .within => match k with
      | .accept => remainingParty w
      | _ => PartyStep.exclude
    | some .late => legacyParty .noDeclaration q w
    | _ => .needsEvidence

theorem reconstruction (x : Input) (h : C x) :
    out x = recover (Q x) (S x) x.t.kind x.t.willing := by
  rcases x with ⟨n,q,k,w⟩
  simp [C] at h
  have g : ¬ q < 76 := by omega
  cases k <;> simp only [out,result,proceduralStep,Nat.not_lt_zero,g,ite_false,
    recover,Q,S,atDay] <;> (try rfl)
  all_goals
    cases assessAt some .draftNotice 0 (.beforeDeath (some n)) 76 none <;> rfl

theorem late (x : Input) (h : B x) : Q x = .late := by
  unfold Q atDay
  have := h.1.1
  rw [h.2.1,Days.window x.n 140 (by omega)]
  (repeat' split) <;> first | omega | rfl

theorem restrict {D E : Input → Prop} {k} (inc : ∀ x, D x → E x)
    (h : Enough E k) : Enough D k :=
  fun x y a b => h x y (inc x a) (inc y b)

theorem exactA (k : Keep) : Enough A k ↔ k.s = true := by
  constructor
  · intro h
    cases e : k.s
    · have a := h ⟨10,140,.accept,false⟩ ⟨75,140,.accept,false⟩
        (by simp [A,B,C]) (by simp [A,B,C]) (by simp [Agree,e]; (repeat' apply And.intro) <;> intros <;> rfl)
      contradiction
    · rfl
  · intro e x y a b g
    rw [reconstruction _ a.1.1,reconstruction _ b.1.1,late _ a.1,late _ b.1,
      g.2.1 e,a.2.1,b.2.1,a.2.2,b.2.2]

theorem exactB (k : Keep) : Enough B k ↔ k.s = true ∧ k.t = true ∧ k.w = true := by
  constructor
  · intro h
    refine ⟨(exactA k).mp (restrict (fun _ a => a.1) h),?_,?_⟩
    · cases e : k.t
      · have a := h ⟨75,140,.accept,false⟩ ⟨75,140,.waive,false⟩
          (by simp [B,C]) (by simp [B,C]) (by simp [Agree,e]; (repeat' apply And.intro) <;> intros <;> rfl)
        contradiction
      · rfl
    · cases e : k.w
      · have a := h ⟨75,140,.accept,false⟩ ⟨75,140,.accept,true⟩
          (by simp [B,C]) (by simp [B,C]) (by simp [Agree,e]; (repeat' apply And.intro) <;> intros <;> rfl)
        contradiction
      · rfl
  · rintro ⟨s,t,w⟩ x y a b g
    rw [reconstruction _ a.1,reconstruction _ b.1,late _ a,late _ b,
      g.2.1 s,g.2.2.1 t,g.2.2.2.2 w]

theorem exactC (k : Keep) :
    Enough C k ↔ k.q = true ∧ k.s = true ∧ k.t = true ∧ k.w = true := by
  constructor
  · intro h
    refine ⟨?_,(exactB k).mp (restrict (fun _ a => a.1) h)⟩
    cases e : k.q
    · have a := h ⟨75,120,.silent,false⟩ ⟨75,140,.silent,false⟩
        (by simp [C]) (by simp [C]) (by simp [Agree,e]; (repeat' apply And.intro) <;> intros <;> rfl)
      contradiction
    · rfl
  · rintro ⟨q,s,t,w⟩ x y a b g
    rw [reconstruction _ a,reconstruction _ b,g.1 q,g.2.1 s,g.2.2.1 t,g.2.2.2.2 w]

theorem boundaries :
    out ⟨10,140,.accept,false⟩ = .exclude ∧ out ⟨75,140,.accept,false⟩ = .joinAsCoPlaintiff ∧
    out ⟨16,140,.accept,false⟩ = .needsEvidence ∧ out ⟨60,120,.silent,false⟩ = .needsEvidence ∧
    proceduralStep some .caseDeath 0 (.beforeDeath (some 75)) (.accepted 76 none) 140 none false =
      .exclude ∧ out ⟨61,121,.silent,false⟩ = .needsEvidence ∧
      out ⟨62,121,.silent,false⟩ = .joinAsCoPlaintiff := by decide
end Fields
