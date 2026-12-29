import SignalEleven

namespace DecimalSignal
set_option maxHeartbeats 5000000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}
variable {s₀ s₁ : Int} {u₀ u₁ : Nat → Nat}

/-- Each entry is twice the selected phase plus the complement flag.
Index 53 is the fixed value zero. -/
def map53 : List Nat :=
  [106,107,106,107,8,9,106,106,107,106,107,22,23,
   106,106,107,32,33,36,106,40,41,44,106,106,107,
   106,107,68,69,106,68,69,106,68,69,68,69,82,
   82,106,82,83,82,83,94,106,94,95,94,100,102,
   106]

def lane (i : Nat) := (map53[i]?.getD 106)/2
def plus (i : Nat) := (map53[i]?.getD 106)%2=0
instance (i : Nat) : Decidable (plus i) := inferInstanceAs (Decidable (_%2=0))
def sign (j : Nat) : Int := if plus j then 1 else -1

def pattern (p : Nat → Bool) (i : Nat) : Nat :=
  let z := if lane i=53 then 0 else (p (lane i)).toNat
  if plus i then z else 1-z

def stencil (r i : Nat) : Int := if lane i=r then sign i else 0

theorem palette (h : i<53) :
    (lane i=53 ∨ lane i∈positions) ∧
    (i∈positions → lane i=i ∧ plus i) ∧
    (block[i]?=some 10 → i+1<53 ∧ lane i=lane (i+1) ∧ (plus i ↔ ¬plus (i+1))) := by
  have g : (List.range 53).all (fun i => decide
      ((lane i=53 ∨ lane i∈positions) ∧ (i∈positions → lane i=i ∧ plus i) ∧
       (block[i]?=some 10 → i+1<53 ∧ lane i=lane (i+1) ∧ (plus i ↔ ¬plus (i+1)))))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp g i (List.mem_range.mpr h))

theorem pattern_bit (p : Nat → Bool) (i : Nat) : pattern p i≤1 := by
  unfold pattern
  cases p (lane i) <;> simp only [Bool.toNat_true,Bool.toNat_false] <;>
    split <;> split <;> omega

theorem pattern_turn (p : Nat → Bool) (h : i<53) (e : block[i]?=some 10) :
    i+1<53 ∧ pattern p (i+1)+pattern p i=1 := by
  obtain ⟨a,b,c⟩ := (palette h).2.2 e
  refine ⟨a,?_⟩
  unfold pattern; rw [b]
  by_cases u : plus (i+1)
  · have f : ¬plus i := fun h => c.mp h u
    cases p (lane (i+1)) <;> simp [u,f] <;> split <;> decide
  have f := c.mpr u
  cases p (lane (i+1)) <;> simp [u,f] <;> split <;> decide

theorem picked (p : Nat → Bool) (e : i∈positions) : pattern p i = (p i).toNat := by
  have h : i<53 := by simp [positions] at e; omega
  obtain ⟨a,b⟩ := (palette h).2.1 e
  simp [pattern,a,b,show i≠53 by omega]

def coeff (p q : Nat → Bool) (i : Nat) : Int :=
  ((p i).toNat : Int)-(q i).toNat

def tally (p q : Nat → Bool) (i : Nat) : List Nat → Int
  | [] => 0
  | r::l => coeff p q r*stencil r i+tally p q i l

theorem tally_formula (p q : Nat → Bool) (i : Nat) {l : List Nat} (e : l.Nodup) :
    tally p q i l = if lane i∈l then coeff p q (lane i)*sign i else 0 := by
  induction l with
  | nil => simp [tally]
  | cons r l ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp e
    rw [tally,ih n,stencil]
    by_cases y : lane i=r
    · simp [y,h]
    simp [List.mem_cons,y]

theorem expand (p q : Nat → Bool) (h : i<53) :
    tally p q i positions = diff (pattern p) (pattern q) i := by
  rw [tally_formula _ _ _ (by decide +kernel)]
  rcases (palette h).1 with z|z
  · simp [z,show 53∉positions by decide,diff,pattern]
  have s : lane i ≠53 := by intro g;rw [g] at z;exact (show 53∉positions by decide) z
  simp only [z,s,diff,pattern,sign,coeff,↓reduceIte]
  cases p (lane i) <;> cases q (lane i) <;> split <;> decide

end DecimalSignal
