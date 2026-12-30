import SyntheticPulse

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]
variable {x y z u a b c h s t : R} {f g : Nat → R} {w : List Int}

/-- Expressions in z and its inverse. Identities below hold uniformly
at every invertible element, and divisibility supplies one expression
for the quotient before making any substitution. -/
inductive Term
  | num : Int → Term
  | forward
  | back
  | add : Term → Term → Term
  | mul : Term → Term → Term

namespace Term

def eval {S : Type} [Ring S] (z u : S) : Term → S
  | .num a => (a:S)
  | .forward => z
  | .back => u
  | .add f g => eval z u f+eval z u g
  | .mul f g => eval z u f*eval z u g

def minus (f g : Term) := add f (mul (num (-1)) g)
def pi := minus (num A) (mul (num B) forward)

theorem eval_sub (f g : Term) : eval z u (minus f g)=eval z u f-eval z u g := by
  simp only [minus,eval]
  grind

theorem eval_pi : eval z u pi=P z := by
  rw [pi,eval_sub];rfl

def den : Int := A*B

def Cleared (v : Term) (n : Nat) (a : Int) (e : Term) :=
  ∀ {R : Type} [CommRing R] (z u : R), z*u=1 →
    ((den^n:Int):R)*eval z u v=(a:R)+P z*eval z u e

theorem clear (v : Term) : ∃ n a e, Cleared v n a e := by
  induction v with
  | num a =>
    refine ⟨0,a,num 0,?_⟩
    intro R _ z u _
    rw [Int.pow_zero,eval,eval];grind
  | forward =>
    refine ⟨1,A*A,num (-A),?_⟩
    intro R _ z u _
    rw [Int.pow_one,den,P,eval,eval]
    grind
  | back =>
    refine ⟨1,B*B,mul (num B) back,?_⟩
    intro R _ z u inv
    rw [Int.pow_one,den,P,eval,eval,eval,eval]
    grind
  | add f g ih ik =>
    obtain ⟨m,a,e,r⟩ := ih
    obtain ⟨n,b,d,s⟩ := ik
    refine ⟨m+n,a*den^n+b*den^m,add (mul (num (den^n)) e) (mul (num (den^m)) d),?_⟩
    intro R _ z u inv
    have v := r z u inv
    have w := s z u inv
    simp only [eval,Int.pow_add]
    grind
  | mul f g ih ik =>
    obtain ⟨m,a,e,r⟩ := ih
    obtain ⟨n,b,d,s⟩ := ik
    refine ⟨m+n,a*b,add (mul (num a) d) (mul e (mul (num (den^n)) g)),?_⟩
    intro R _ z u inv
    have v := r z u inv
    have w := s z u inv
    simp only [eval,Int.pow_add]
    grind

theorem inverse :
    ∃ i e : Term, ∀ {R : Type} [CommRing R] (z u : R), z*u=1 →
      (den:R)*eval z u i=1+P z*eval z u e := by
  obtain ⟨a,b,t⟩ := DecimalSignal.base
  let v := mul (num b) back
  let i := mul (add (num a) v) (add (num b) (mul (num a) forward))
  let e := minus (minus v (num a)) (mul pi (mul v (num a)))
  refine ⟨i,e,?_⟩
  intro R _ z u inv
  have h := congrArg (Int.cast : Int → R) t
  have p : (A:R)*((a:R)+(b:R)*u)=1+P z*((b:R)*u) := by rw [P];grind
  have q : (B:R)*((b:R)+(a:R)*z)=1-P z*(a:R) := by rw [P];grind
  simp only [i,e,v,eval_sub,eval,eval_pi,den]
  grind

def Divides (v : Term) :=
  ∃ e : Term, ∀ {R : Type} [CommRing R] (z u : R), z*u=1 → eval z u v=P z*eval z u e

theorem descend (v e : Term) (n : Nat)
    (r : ∀ {R : Type} [CommRing R] (z u : R), z*u=1 →
      ((den^n:Int):R)*eval z u v=P z*eval z u e) : Divides v := by
  induction n generalizing e with
  | zero =>
    refine ⟨e,?_⟩
    intro R _ z u inv
    simpa only [Int.pow_zero,Ring.intCast_one,Semiring.one_mul] using r z u inv
  | succ n ih =>
    obtain ⟨i,h,t⟩ := inverse
    apply ih (minus (mul i e) (mul h (mul (num (den^n)) v)))
    intro R _ z u inv
    have a := r z u inv
    have b := t z u inv
    rw [Int.pow_succ] at a
    simp only [eval_sub,eval]
    grind

end Term

end DecimalSynthetic
