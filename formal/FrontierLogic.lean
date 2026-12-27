import FrontierScan

/-! A successful finite scan decides both palindrome conventions, up to four
    explicitly named propositions. A referral is an exact equivalence. -/
namespace Frontier
open Half Shift Middle
set_option maxHeartbeats 2400000
variable {x i v q : Nat}

abbrev Strict := Coded.Lychrel base
abbrev Positive := VanLandingham.Lychrel 2

theorem advance (p : 0<x) : jump x=next 2 x := by rw [jump,flipOK p,next]
theorem more (p : 0<x) : 0<jump x := by unfold jump;omega

theorem bridge (p : 0<x) : Strict x ↔ Positive x ∧ x≠flip x := by
  rw [flipOK p];exact VanLandingham.strict_iff base

theorem suffix (p : 0<x) : Positive x ↔ Strict (jump x) := by
  rw [advance p,next];exact VanLandingham.next_iff base p

def Anchor (v : Nat) : Prop :=
  if v=0 then False else if v=1 then True else Strict (witness v)

theorem stop (p : 0<x) (d : done v x=true) : Strict x ↔ Anchor v := by
  unfold done at d
  unfold Anchor
  by_cases a : v=0
  · rw [ite_eq_left a] at d ⊢
    rw [bridge p]
    have q := eq_of_beq d
    exact ⟨fun g => g.2 q,False.elim⟩
  rw [ite_eq_right a] at d ⊢
  by_cases b : v=1
  · rw [ite_eq_left b] at d ⊢
    have h := Bool.and_eq_true_iff.mp d
    have k : 8≤x := of_decide_eq_true h.1
    have u : 3≤x.log2 := by
      apply Nat.le_of_not_lt;intro t
      have z := (Nat.log2_lt (Nat.ne_of_gt p)).mp t
      omega
    have t : jump (jump (jump (jump x)))=atTime 2 x 4 := by
      rw [advance (more (more (more p))),advance (more (more p)),advance (more p),advance p]
      rfl
    refine iff_true_intro (strict ?_)
    unfold Four
    rw [digitsWidth p,Nat.add_sub_cancel,←t]
    exact ⟨by omega,eq_of_beq h.2⟩
  rw [ite_eq_right b] at d ⊢
  rw [eq_of_beq d]

theorem certified (p : 0<x) (e : test v i x=true) : Strict x ↔ Anchor v := by
  induction i generalizing x with
  | zero => exact stop p e
  | succ i ih =>
    rw [test,Bool.and_eq_true_iff] at e
    have d : x≠flip x := by
      exact bne_iff_ne.mp e.1
    rw [bridge p,suffix p,ih (more p) e.2,and_iff_left d]

def pivot (k : Nat) := if k=2 then 4262 else if k=3 then 17498 else
  if k=4 then 33378 else 33898

def Answer (v : Nat) : Prop :=
  if v=0 then False else if v=1 then True else Strict (pivot v)

theorem anchors (v : Nat) : Anchor v ↔ Answer v := by
  by_cases a : v=0
  · simp [Anchor,Answer,a]
  by_cases b : v=1
  · simp [Anchor,Answer,b]
  have h : 0<pivot v ∧ test v 9 (pivot v)=true := by
    by_cases f : v=2
    · subst v;decide +kernel
    by_cases g : v=3
    · subst v;decide +kernel
    by_cases l : v=4
    · subst v;decide +kernel
    have y : ∀ x i, test v i x=test 5 i x := by
      intro x i
      induction i generalizing x with
      | zero => simp [test,done,a,b,witness,f,g,l]
      | succ i ih => simp only [test,ih]
    rw [y,show pivot v=33898 by simp [pivot,f,g,l]]
    decide +kernel
  rw [Answer,ite_eq_right a,ite_eq_right b]
  exact (certified h.1 h.2).symm

theorem tells (p : 0<x) (d : check x q=true) :
    (Positive x ↔ Answer (q%8)) ∧ (Strict x ↔ Answer (q%8) ∧ q/8%2=1) := by
  rw [check,Bool.and_eq_true_iff] at d
  have e := (suffix p).trans ((certified (more p) d.2).trans (anchors _))
  refine ⟨e,?_⟩
  rw [bridge p,e]
  have g := eq_of_beq d.1
  simp only [← bne_iff_ne, g, beq_iff_eq]

#print axioms tells
end Frontier
