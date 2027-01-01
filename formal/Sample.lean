import SampleOuter
import SampleDual
import SampleInit
import SamplePrice

/-! Deterministic conclusions for actual decimal integers. The proof
of the tail estimate additionally uses the finite automata and a
probability argument described in docs/decimal-samples. -/
namespace DecimalSample
open Ordinary (orbit rev)
open Middle (width next)

variable {a b n t : Nat} {l r : Tape}

theorem witness (A : Gate (rows a) n (bits a) t l r)
    (f : n ≤ width ten a) (h : n ≤ width ten b)
    (p : Agree (real a) (real b) 0 (r 0)) :
    (rows a t).q (r t) = (rows b t).q (r t) ∧ bits a t = bits b t :=
  let z := A.predict f h p (Nat.le_refl t)
  ⟨z.1 _ (Nat.zero_le _) (Nat.le_refl _),z.2⟩

def Protect (a n t : Nat) : Prop :=
  ∃ l r u v : Tape, Gate (rows a) n (bits a) t l r ∧
    Gate (rows a) n (bits a) t u v ∧ 9 < (rows a t).q (r t) ∧
    (rows a t).q (v t) ≠ 0 ∧ (rows a t).q (v t) ≠ 11

theorem exclude_extension (f : n ≤ width ten a) (h : n ≤ width ten b)
    (p : ∀ j, j < n → (real a).q j = (real b).q j) (pr : Protect a n t) :
    orbit 10 b (t+1) ≠ rev 10 (orbit 10 b (t+1)) := by
  obtain ⟨x,y,z,w,u,v,big,pos,other⟩ := pr
  have same {i : Nat} (d : i < n) : Agree (real a) (real b) 0 i :=
    fun j _ l => p j (Nat.lt_of_le_of_lt l d)
  have eq := (witness u f h (same (u.bounded _ (Nat.zero_le _)))).1
  have eq' := (witness v f h (same (v.bounded _ (Nat.zero_le _)))).1
  rw [eq] at big
  rw [eq'] at pos other
  exact excludes (orbit 10 b t) n (y t) (w t) (fits_later h t)
    (u.bounded _ (Nat.le_refl _)) (v.bounded _ (Nat.le_refl _)) big pos other

theorem protected_range {T : Nat} (f : n ≤ width ten a) (h : n ≤ width ten b)
    (p : ∀ j, j < n → (real a).q j = (real b).q j)
    (initial : b ≠ rev 10 b) (good : ∀ i, i < T → Protect a n i) :
    ∀ j, j ≤ T → orbit 10 b j ≠ rev 10 (orbit 10 b j) := by
  intro j d
  cases j with
  | zero => exact initial
  | succ i => exact exclude_extension f h p (good i d)

end DecimalSample
