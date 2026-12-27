/-! Radial carry records in a nonalternating schedule.
Each growing row is followed by at least one ordinary addition.
All indices run from zero. The group length s counts the ordinary rows.
A contrast is the offset difference for two copies of the same record. -/
namespace Cadence
set_option maxHeartbeats 3000000

structure Rhythm (g : Nat) where
  pos : 0 < g
  s : Nat → Nat
  period : ∀ i, s (i+g) = s i
  gap : ∀ i, 1 ≤ s i
  longer : ∃ i, 2 ≤ s i

variable {g d : Nat} {R : Rhythm g} {m : Int}

def Rhythm.a (r : Rhythm g) (i : Nat) : Int := 2^r.s i

theorem Rhythm.low (r : Rhythm g) (i : Nat) : 2 ≤ r.a i := by
  have h := r.gap i
  unfold a
  match he : r.s i with
  | 0 => omega
  | t+1 =>
    have : (0:Int) < 2^t := Int.pow_pos (by decide)
    rw [Int.pow_succ]
    omega

theorem Rhythm.high (r : Rhythm g) : ∃ i, 4 ≤ r.a i := by
  obtain ⟨i,h⟩ := r.longer
  refine ⟨i,?_⟩
  unfold a
  match he : r.s i with
  | 0 | 1 => omega
  | t+2 =>
    have : (0:Int) < 2^t := Int.pow_pos (by decide)
    rw [Int.pow_succ,Int.pow_succ]
    omega

/-- Congruence to zero after clearing some power of two. -/
def Vanish (m u : Int) := ∃ k : Nat, m ∣ 2^k * u

namespace Vanish
variable {u v : Int}
theorem of_dvd (h : m ∣ u) : Vanish m u :=
  ⟨0,by simpa using h⟩

theorem zero : Vanish m 0 := of_dvd (Int.dvd_zero _)

theorem sub (h : Vanish m u) (j : Vanish m v) : Vanish m (u-v) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,j⟩ := j
  refine ⟨a+b,?_⟩
  rw [Int.pow_add,Int.mul_sub]
  apply Int.dvd_sub
  · rw [Int.mul_comm ((2:Int)^a),Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_right h
  · rw [Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_right j

theorem add (h : Vanish m u) (j : Vanish m v) : Vanish m (u+v) := by
  have := h.sub (zero.sub j)
  rwa [Int.zero_sub,Int.sub_neg] at this

theorem mul (h : Vanish m u) (r : Int) : Vanish m (r*u) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,?_⟩
  rw [Int.mul_left_comm]
  exact Int.dvd_mul_of_dvd_right h

theorem clear {k : Nat} (h : Vanish m (2^k*u)) : Vanish m u := by
  obtain ⟨j,h⟩ := h
  exact ⟨j+k,by rwa [Int.pow_add,Int.mul_assoc]⟩

end Vanish

structure Contrast (R : Rhythm g) (m : Int) (d : Nat) where
  gap : 0 < m
  depth : 0 < d
  x : Nat → Nat → Int
  cycle : ∀ j i, x j (i+g) = x j i
  root : ∀ i, x 0 i = 0
  first : ∀ i, x 1 (i+1) = R.a i * x 1 i - m
  advance : ∀ j i, j < d →
    m ∣ x (j+1) (i+1) - R.a i * (x (j+1) i + x j i)

namespace Contrast
variable (z : Contrast R m d)

/-- The first differences are positive and no larger than the base gap. -/
theorem band (i : Nat) : 0 < z.x 1 i ∧ z.x 1 i ≤ m := by
  have pm := z.gap
  have pg := R.pos
  constructor
  · by_cases h : z.x 1 i ≤ 0
    · have step (k : Nat) : z.x 1 (i+k) ≤ z.x 1 i - k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc,z.first]
          have e := Int.mul_nonneg (show 0 ≤ R.a (i+k)-1 by have := R.low (i+k); omega)
            (show 0 ≤ -z.x 1 (i+k) by omega)
          rw [Int.sub_mul,Int.mul_neg,Int.one_mul] at e
          omega
      have bad := step g
      rw [z.cycle] at bad
      omega
    · omega
  · by_cases h : m < z.x 1 i
    · have step (k : Nat) : z.x 1 (i+k) ≥ z.x 1 i + k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc,z.first]
          have := Int.mul_le_mul_of_nonneg_right (R.low (i+k))
            (show 0 ≤ z.x 1 (i+k) by omega)
          omega
      have bad := step g
      rw [z.cycle] at bad
      omega
    · omega

theorem small : ∃ i, 0 < z.x 1 i ∧ z.x 1 i < m := by
  obtain ⟨i,h⟩ := R.high
  have a := z.band i
  have b := z.band (i+1)
  have e := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt a.1)
  rw [z.first] at b
  exact ⟨i,a.1,by omega⟩

/-- Moving forward around the cycle absorbs a factor of two at each turn. -/
theorem whole (i : Nat) (u : Int) (v : Vanish m (u*z.x 1 i)) : m ∣ u*z.x 1 i := by
  obtain ⟨k,h⟩ := v
  have move (j n : Nat) (hn : n ≤ j) (p : Nat)
      (a : m ∣ 2^n * (u*z.x 1 p)) : m ∣ u*z.x 1 (p+j) := by
    induction j generalizing p n with
    | zero => simpa [show n=0 by omega] using a
    | succ j ih =>
      rw [show p+j.succ=p+1+j by omega]
      apply ih (n-1) (by omega)
      rw [z.first,Int.mul_sub,Int.mul_sub]
      apply Int.dvd_sub
      · rw [Int.mul_left_comm u,← Int.mul_assoc]
        unfold Rhythm.a
        rw [←Int.pow_add]
        have hn' : n ≤ n-1+R.s p := by have := R.gap p; omega
        let r := n-1+R.s p-n
        rw [show n-1+R.s p=r+n by unfold r; omega,Int.pow_add,Int.mul_assoc]
        exact Int.dvd_mul_of_dvd_right a
      · exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_left _ _)
  have ret (j : Nat) : z.x 1 (i+j*g) = z.x 1 i := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,z.cycle,ih]
  have ok := move (k*g) k (by simpa using Nat.mul_le_mul_left k R.pos) i h
  rwa [ret] at ok

end Contrast
end Cadence
