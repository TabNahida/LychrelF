import QuadGate

/-!
Finite predicates on quaternary tapes. A branch stores the responses to
the five ways a tape can end, then one child per opposite sum. The check
is backwards: a step to an accepted target must start in an accepted source.
-/
namespace Quaternary
open Coded
set_option maxHeartbeats 4000000
variable {x y z u v : Tape} {a f i j : Digit} {k m n : Nat}

inductive Tree
  | no
  | yes
  | fork (ends : Nat) (child : Nat → Tree)

def node (mask : Nat) (a b c d e f g : Tree) : Tree :=
  .fork mask fun
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | 5 => f
    | _ => g

def subtree (x : Tree) (i : Nat) : Tree :=
  match x with
  | .fork _ g => g i
  | _ => x

def answer (x : Tree) (i : Nat) : Bool :=
  match x with
  | .yes => true
  | .no => false
  | .fork s _ => s.testBit i

inductive Accept : Tree → Tape → Prop
  | nil {t : Tree} : answer t 0=true → Accept t []
  | one {t : Tree} {i : Digit} : answer t (i.val+1)=true → Accept t [i]
  | pair {t : Tree} {x : Tape} {a b : Digit} : Accept (subtree t (a.val+b.val)) x → Accept t (frame a x b)

variable {A B C : Tree} {p : Gate}

theorem Accept.nil_iff : Accept A [] ↔ answer A 0=true := by
  constructor
  · intro h
    cases h with
    | nil e => exact e
  · exact .nil

theorem Accept.one_iff : Accept A [a] ↔ answer A (a.val+1)=true := by
  constructor
  · intro h
    generalize e : [a]=v at h
    cases h with
    | nil => simp at e
    | one c => simp at e;rw [e];exact c
    | pair => have := congrArg List.length e;rw [frameLen] at this;simp at this
  · exact .one

theorem Accept.pair_iff : Accept A (frame a x f) ↔ Accept (subtree A (a.val+f.val)) x := by
  constructor
  · intro h
    generalize e : frame a x f=v at h
    cases h with
    | nil => have := congrArg List.length e;rw [frameLen] at this;simp at this
    | one => have := congrArg List.length e;rw [frameLen] at this;simp at this
    | pair c => obtain ⟨rfl,rfl,rfl⟩ := frameInj e;exact c
  · exact .pair

theorem always (x : Tape) : Accept .yes x := by
  by_cases h : 2≤x.length
  · obtain ⟨a,u,f,rfl⟩ := split x h
    exact .pair (always u)
  · match x with
    | [] => exact .nil rfl
    | [_] => exact .one rfl
    | _::_::_ => simp at h
termination_by x.length
decreasing_by subst x;rw [frameLen];omega

theorem never (x : Tape) : ¬Accept .no x := by
  by_cases h : 2≤x.length
  · obtain ⟨a,u,f,rfl⟩ := split x h
    exact fun a => never u (Accept.pair_iff.mp a)
  · match x with
    | [] => simp [Accept.nil_iff,answer]
    | [_] => simp [Accept.one_iff,answer]
    | _::_::_ => simp at h
termination_by x.length
decreasing_by subst x;rw [frameLen];omega

def trivial (a b c : Tree) : Bool :=
  match a,b,c with
  | .no,_,_ | _,.no,_ | _,_,.yes => true
  | _,_,_ => false

theorem trivial_ok (d : trivial A B C=true) (src : Accept A x) (dst : Accept B y) :
    Accept C x := by
  cases A with
  | no => exact False.elim (never x src)
  | _ =>
    cases B with
    | no => exact False.elim (never y dst)
    | _ => cases C <;> first | exact always x | contradiction

def terminals (p : Gate) (a b c : Tree) : Bool :=
  (!(empty p && answer a 0 && answer b (p.z.val+1)) || answer c 0) &&
  digits4.all fun d =>
    match single p d with
    | none => true
    | some e =>
        (!(answer a (d.val+1) && answer (subtree b (p.z.val+e.val)) 0) ||
          answer c (d.val+1))

def check : Nat → Gate → Tree → Tree → Tree → Bool
  | 0, _,a,b,c => trivial a b c
  | d+1,p,a,b,c => trivial a b c ||
    (terminals p a b c &&
      sums.all fun s => (moves p s).all fun r =>
        check d r.2 (subtree a s) (subtree b r.1) (subtree c s))

theorem sound (h : check k p A B C=true) (step : Step p x y)
    (src : Accept A x) (dst : Accept B y) : Accept C x := by
  induction k generalizing p A B C x y with
  | zero => exact trivial_ok h src dst
  | succ k ih =>
    rw [check,Bool.or_eq_true] at h
    rcases h with done|h
    · exact trivial_ok done src dst
    obtain ⟨t,all⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases long : 2≤x.length
    · obtain ⟨d,u,f,rfl⟩ := split x long
      obtain ⟨v,l,r,rfl,next,choice⟩ := step.split
      have one := List.all_eq_true.mp all _ (inSums d f)
      have row := List.all_eq_true.mp one _ choice
      exact .pair (ih row next (Accept.pair_iff.mp src) (Accept.pair_iff.mp dst))
    unfold terminals at t
    obtain ⟨end0,end1⟩ := Bool.and_eq_true _ _ |>.mp t
    match x with
    | [] =>
      obtain ⟨yes,rfl⟩ := step.nil
      exact .nil (by simpa [yes,Accept.nil_iff.mp src,Accept.one_iff.mp dst] using end0)
    | [d] =>
      obtain ⟨e,ok,rfl⟩ := step.one
      have g := List.all_eq_true.mp end1 _ (inDigits d)
      rw [ok] at g
      have u := Accept.nil_iff.mp (Accept.pair_iff.mp dst)
      exact .one (by simpa [Accept.one_iff.mp src,u] using g)
    | _::_::_ => simp at long

end Quaternary
