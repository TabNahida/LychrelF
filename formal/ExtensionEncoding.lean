import ExtensionRank
import DecimalSynthetic

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

open DecimalSignal (A B)
open DecimalSynthetic (Gaussian LogLaw)
open DecimalSynthetic.Term
open Lean.Grind
attribute [local instance 100] Semiring.natCast Ring.intCast
variable {U : Grid} {l₁ l₂ : Nat → Bit}

/-- These are encodings of binary *low* carries. They do not prescribe
neutral high offsets, and XOR is not a superposition of decimal orbits. -/
def signature (U : Grid) (x n : Nat) (l : Nat → Bit) :=
  word (encode U (W x) n l) n

def delta (U : Grid) (x n : Nat) (l₁ l₂ : Nat → Bit) :=
  minus (signature U x n l₁) (signature U x n l₂)

theorem record (U : Grid) (x n : Nat) (l : Nat → Bit) :
    Record n (encode U (W x) n l) := fun i _ => binary _ _ _ _ i

theorem separate (p : 0<x) (h : Board x n U) :
    Divides (delta U x n l₁ l₂) ↔ ∀ i, i<21*n → l₁ i=l₂ i :=
  (distinguish (record _ _ _ l₁) (record _ _ _ l₂)).trans (decode p h)

theorem signs (p : 0<x) (h : Board x n U) (a : 0<n) :
    (ideal (root^n-1) (val (delta U x n l₁ l₂)) ↔ ∀ i, i<21*n → l₁ i=l₂ i) ∧
    (ideal (root^n+1) (val (delta U x n l₁ l₂)) ↔ ∀ i, i<21*n → l₁ i=l₂ i) := by
  obtain ⟨u,v⟩ := both_signs a (record U x n l₁) (record U x n l₂)
  exact ⟨u.trans (decode p h),v.trans (decode p h)⟩

theorem realized {S : Type} [Ring S] {z u : S}
    (div : Divisible S) (inv : z*u=1) (rel : (B:S)*z=(A:S))
    (p : 0<x) (h : Board x n U) (j : ∃ i, i<21*n ∧ l₁ i≠l₂ i) :
    UnitAt (eval z u (delta U x n l₁ l₂)) := by
  obtain ⟨i,k,q⟩ := j
  exact iso div inv rel (fun d => q ((separate p h).mp d _ k))

/-- After relabelling by the 21n binary coefficients, the two-site
equality tensor has 2^(21n) labels. External input: the diagonal
Gaussian formula at unit distance. -/
theorem price {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    {L value : Int → R} (l : LogLaw L) (g : Gaussian L value) (n : Nat) :
    value (2^(21*n))=((21*n:Nat):R) := by
  have a : (0:R)<L 2 := by
    have h := l.mono 1 2 (by decide) (by decide)
    have b := l.mul 1 1 (by decide) (by decide)
    rw [Int.one_mul] at b
    grind
  have r := DecimalSynthetic.gaussian_value g
    (show (0:Int)<2^(21*n) from Int.pow_pos (by decide))
  rw [l.power (by decide)] at r
  have k := Field.mul_inv_cancel (a:=L 2) (by grind)
  grind

end DecimalExtension
