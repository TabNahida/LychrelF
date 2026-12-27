import CadenceLift

/-! A repeat at fixed depths bounds the radix without knowing any carry. -/
namespace Cadence
set_option maxHeartbeats 4500000

variable {g d : Nat} {R : Rhythm g} {u : Record R} {b : Int}

def span (m : Int) (j : Nat) := 6*(2^j-1)*m

theorem span_step (m : Int) (j : Nat) : span m (j+1) = 2*span m j+6*m := by
  unfold span
  rw [Int.pow_succ]
  grind

/-- A violation would increase strictly around the entire time cycle. -/
theorem escape (x : Nat → Int) (loop : ∀ i, x (i+g) = x i)
    (N m : Int) (pn : 0 ≤ N) (pm : 0 ≤ m)
    (step : ∀ i, R.a i*(x i-N)-(4*R.a i-2)*m ≤ x (i+1)) (i : Nat) :
    x i ≤ 2*N+6*m := by
  by_cases h : 2*N+6*m < x i
  · have grow (k : Nat) : x i + k ≤ x (i+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have a := Int.mul_nonneg (show 0 ≤ R.a (i+k)-2 by have := R.low (i+k); omega)
          (show 0 ≤ x (i+k)-N-4*m by omega)
        have c := step (i+k)
        have e : R.a (i+k)*(x (i+k)-N)-(4*R.a (i+k)-2)*m =
            (R.a (i+k)-2)*(x (i+k)-N-4*m) + 2*x (i+k) - 2*N - 6*m := by grind
        rw [e] at c
        rw [←Nat.add_assoc]
        omega
    have bad := grow g
    rw [loop] at bad
    have := R.pos
    omega
  · omega

namespace Readout
variable (p : Readout u b d)

def Law (u : Record R) (d : Nat) :=
  ∀ j i, j < d → 0 ≤ u.K j i ∧ u.K j i ≤ 4*R.a i-2

theorem margin (law : Law u d) (j : Nat) (h : j ≤ d) (i : Nat) :
    -span (R.D^d) j ≤ p.residue j i ∧ p.residue j i ≤ span (R.D^d) j := by
  induction j generalizing i with
  | zero => simp [residue,Record.slope,Record.num,p.root,span]
  | succ j ih =>
    let m := R.D^d
    let N := span m j
    have pm : 0 ≤ m := Int.le_of_lt (Int.pow_pos R.large)
    have pn : 0 ≤ N := by
      have := ih (by omega) i
      change -N ≤ _ ∧ _ ≤ N at this
      omega
    have a (k : Nat) : R.a (k%g) = R.a k := by
      induction k using Nat.strongRecOn with
      | ind k step =>
        by_cases e : k < g
        · rw [Nat.mod_eq_of_lt e]
        · have prev := step (k-g) (by have := R.pos; omega)
          rw [Nat.mod_eq_sub_mod (by omega : k ≥ g),prev]
          exact (R.turn (k-g)).symm.trans (by rw [Nat.sub_add_cancel (by omega)])
    have bounds (k : Nat) :
        0 ≤ m*u.K j (k%g) ∧ m*u.K j (k%g) ≤ (4*R.a k-2)*m := by
      have e := law j (k%g) h
      rw [a] at e
      rw [Int.mul_comm _ m]
      exact ⟨Int.mul_nonneg pm e.1,Int.mul_le_mul_of_nonneg_left e.2 pm⟩
    rw [span_step]
    constructor
    · suffices -p.residue (j+1) i ≤ 2*N+6*m by unfold N m at *; omega
      apply escape (R:=R) _ (fun k => congrArg Neg.neg (p.cycleResidue (j+1) k)) _ _ pn pm _ i
      intro k
      rw [p.residual h]
      have f := Int.mul_le_mul_of_nonneg_left (ih (by omega) k).2
        (show 0 ≤ R.a k by have := R.low k; omega)
      have z := (bounds k).2
      change R.a k*p.residue j k ≤ R.a k*N at f
      rw [Int.mul_sub, Int.mul_neg, Int.mul_add (R.a k)]
      unfold N m at *
      omega
    · apply escape (R:=R) _ (p.cycleResidue (j+1)) _ _ pn pm _ i
      intro k
      rw [p.residual h]
      have f := Int.mul_le_mul_of_nonneg_left (ih (by omega) k).1
        (show 0 ≤ R.a k by have := R.low k; omega)
      have z := bounds k
      rw [Int.mul_neg] at f
      rw [Int.mul_sub,Int.mul_add (R.a k)]
      unfold N m at *
      omega

def shorter {t : Nat} (h : t ≤ d) : Readout u b t where
  z := p.z
  root := p.root
  cycle := p.cycle
  step j i e := p.step j i (by omega)

/-- The exponent d is the later of the two equal offsets. -/
theorem ceiling (law : Law u d) (positive : 0 < b) {s : Nat} (lt : s < d)
    (same : p.Repeat s d) : b ≤ span (R.D^d) s + span (R.D^d) d := by
  have pos : 0 < d := by omega
  by_cases h : span (R.D^d) s + span (R.D^d) d < b
  · apply False.elim
    apply (u.contrast pos).apart lt (Nat.le_refl _)
    intro i
    have v := p.margin law s (by omega) i
    have w := p.margin law d (Nat.le_refl d) i
    have e : p.residue s i - p.residue d i =
        b * (u.slope d d i - u.slope d s i) := by
      unfold residue
      rw [same i, Int.mul_sub]
      omega
    let a := u.slope d d i - u.slope d s i
    change _ = b*a at e
    have zero : a = 0 := by
      by_cases k : 1 ≤ a
      · have := Int.mul_le_mul_of_nonneg_left k (Int.le_of_lt positive)
        rw [Int.mul_one] at this
        omega
      by_cases l : a ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt positive)
        rw [Int.mul_neg,Int.mul_one] at this
        omega
      omega
    change Vanish _ a
    rw [zero]
    exact Vanish.zero
  · omega

end Readout

theorem Columns.ceiling {u : Sheet R} (p : Columns u b d) {s t : Nat} (lt : s < t) (h : t ≤ d)
    (same : ∀ i, p.z s i = p.z t i) :
    b ≤ 6*(2^s+2^t-2)*(2^R.total 0 g-1)^t := by
  have law : Readout.Law u.record t :=
    fun j i hj => p.correction j i (by omega)
  have a := (p.read.shorter h).ceiling law (by have := p.size; omega) lt same
  unfold span Rhythm.D Rhythm.B at a
  grind

end Cadence
