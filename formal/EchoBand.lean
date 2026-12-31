import GaugeColumns
import MarkerBudget
import CopyBudget

namespace DecimalEcho
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalRead (A B C T O H L W G Same at_pos pos gain)
open Ordinary (rev)

def Pal (x : Nat) := x = rev 10 x

def Tracks (n x t : Nat) :=
  Same G n x t ∧ ∀ i, i ≤ t → Guard.Same ten (O n i) (O x i) (W (O x i))

/-- The central strip is allowed one unit of deficit at each end. -/
def Packed (n a m : Nat) :=
  Marker.Band ten n a (a+m-1) 1 ∧ low ten n a ≠ high ten n a

theorem safe (h : Packed n a m) (len : 3*t+10 < 4*m) :
    ∀ i, i ≤ t → ¬Pal (O n i) := by
  intro i hi
  cases i with
  | zero =>
    intro e
    have f : a < W n := by
      have : a+m-1 < W n := h.1.fit
      omega
    exact h.2 ((Guard.pal_iff ten n).mp e a f)
  | succ i =>
    have p : 0 < n := Middle.positive ten (by have := h.1.fit; omega)
    have g := Maximum.growth ten (by decide) p i
    have u := Maximum.rate_max ten n
    apply Marker.Band.last ten (by decide) (r:=4) (by decide) (by decide) h.1 (by decide)
      (by intro e; omega)
    unfold Marker.Budget
    omega

theorem tracking (h : Guard.Copies ten n x k) (enough : (3*t+10)/5 ≤ k) :
    Tracks n x t := by
  have init := (Guard.Budget.bound h).1
  constructor
  · intro i hi
    obtain ⟨u,le,c,p⟩ := Guard.Budget.follow h (t:=i) (by omega)
    have step := (Guard.Budget.bound c).2
    have cap : Guard.Budget.cost (O n i) (O x i) (k-u) ≤ k-u := by
      unfold O
      omega
    apply Guard.Budget.equalRise c
    unfold Guard.Budget.cost O at cap
    omega
  · exact fun i hi => Guard.Budget.copies h (by omega)

theorem Tracks.lengths (p : 0<n) (q : 0<x) (h : Tracks n x t) (le : i≤t) :
    W (O n i) + W x = W (O x i) + W n := by
  induction i with
  | zero => exact Nat.add_comm _ _
  | succ i ih =>
    have r := ih (by omega)
    have z := h.1 i le
    have u := gain (at_pos p i)
    have v := gain (at_pos q i)
    change W (T (O n i)) + W x = W (T (O x i)) + W n
    omega

theorem Tracks.no_hit (wide : W x ≤ W n) (p : 0<n) (q : 0<x) (h : Tracks n x t) (le : i≤t)
    (ne : ¬Pal (O x i)) : ¬Pal (O n i) := by
  intro e
  apply ne
  apply (Guard.pal_iff ten _).mpr
  intro j hj
  have u := h.2 i le j hj
  have z := h.lengths p q le
  have a : j < W (O n i) := by unfold W at *; omega
  rw [←u.1,←u.2]
  exact (Guard.pal_iff ten _).mp e j a

end DecimalEcho
