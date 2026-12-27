import CadenceBound

/-! Compute a code alphabet from the first turn of the schedule. -/
namespace Cadence
set_option maxHeartbeats 3200000
variable {g d : Nat} {R : Rhythm g} {L : Nat} {m : Int}

def Rhythm.A (r : Rhythm g) (i : Nat) := r.lift (fun _ => 1) i

def Rhythm.OrderAtLeast (r : Rhythm g) (L : Nat) :=
  ∀ h : Nat, 0 < h → h < L → ¬ ∀ i, r.D ∣ (h:Int) * r.A i

namespace Contrast
variable (z : Contrast R m d)

theorem three : z.OrderAtLeast 3 := by
  intro r pos h all
  apply z.start
  intro i
  have v := Vanish.of_dvd (all i)
  rcases (show r=1 ∨ r=2 by omega) with a|a
  · simpa [a] using v
  · apply Vanish.clear (k:=1)
    simpa [a] using v

theorem origin (i : Nat) : R.D * z.x 1 i = m*R.A i := by
  have t := R.around (x:=z.x 1) (f:=fun k => m*1) (by simpa using z.first) (z.cycle 1) i
  unfold Rhythm.A
  rw [←R.scalar]
  exact t

theorem alphabet (ok : R.OrderAtLeast L) : z.OrderAtLeast L := by
  intro r pos h all
  apply ok r pos h
  intro i
  obtain ⟨y,e⟩ := all i
  refine ⟨y,?_⟩
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt z.gap)
  have k := z.origin i
  calc
    m * (r * R.A i) = (r:Int) * (m * R.A i) := by ac_rfl
    _ = R.D * (r * z.x 1 i) := by rw [←k]; ac_rfl
    _ = m * (R.D*y) := by rw [e]; ac_rfl

end Contrast

namespace Readout
variable {u : Record R} {b c : Int} (p : Readout u b d) (q : Readout u c d)
include p q

theorem separation (lt : c < b) (e : 0 < d) : 3^d ≤ (b-c).toNat^g :=
  (p.diff q lt e).bound (p.diff q lt e).three (by decide)

theorem precision (lt : c < b) (e : 0 < d) (o : R.OrderAtLeast L) (l : 0 < L) :
    L^d ≤ (b-c).toNat^g :=
  (p.diff q lt e).bound ((p.diff q lt e).alphabet o) l

theorem short {w : Nat} (h : b-c ≤ w) (k : c-b ≤ w)
    (e : 0 < d) (wide : w^g < 3^d) : b = c := by
  by_cases bc : c < b
  · have q1 := p.separation q bc e
    have q2 := Nat.pow_le_pow_left (show (b-c).toNat ≤ w by omega) g
    omega
  by_cases cb : b < c
  · have q1 := q.separation p cb e
    have q2 := Nat.pow_le_pow_left (show (c-b).toNat ≤ w by omega) g
    omega
  omega

end Readout

namespace Columns
variable {u : Sheet R} {b c : Int} (p : Columns u b d) (q : Columns u c d)
include p q

theorem determine {s t : Nat} (lt : s < t) (dpt : t ≤ d)
    (left : ∀ i, p.z s i = p.z t i) (right : ∀ i, q.z s i = q.z t i) : b = c :=
  p.read.rule q.read lt dpt left right

theorem identify {w : Nat} (lo : b-c ≤ w) (hi : c-b ≤ w)
    (enough : w^g < 3^d) : b = c :=
  p.read.short q.read lo hi p.pos enough

theorem separation (lt : c < b) : 3^d ≤ (b-c).toNat^g :=
  p.read.separation q.read lt p.pos

theorem precision (lt : c < b) (o : R.OrderAtLeast L) (l : 0 < L) :
    L^d ≤ (b-c).toNat^g :=
  p.read.precision q.read lt p.pos o l

end Columns
end Cadence
