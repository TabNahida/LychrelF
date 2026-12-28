import UniformError

/-! The offsets just after a growth step stay in a common interval.
A disagreement of ordinary carries fixes one point of the phase orbit. -/
namespace Cadence.Uniform.Rail
set_option maxHeartbeats 3600000
variable {a g d j t : Nat} {m : Int} {F : Flow a g d m} (v : Rail F)

def normal (j i : Nat) := v.C (j+1) i=v.R j i

theorem edge (dep : j<d) {i : Nat} (bad : ¬v.normal j i) :
    v.gamma j i=m ∧ m ∣ F.x (j+1) (i+1) := v.badRow _ _ dep bad

theorem limits (dep : j<d) (good : F.Good j) (i : Nat) :
    -m ≤ 2*v.gamma j i ∧ 2*v.gamma j i ≤ 5*m := by
  have pm := F.pos
  have pa := F.large
  have p : (0:Int)<a-1 := by omega
  have am := Int.mul_le_mul_of_nonneg_right (show (4:Int)≤a by omega) (Int.le_of_lt pm)
  constructor
  · obtain ⟨r,lo⟩ := (v.cycle dep).low F.groups
    suffices -m ≤ 2*v.gamma j r by have := lo i; omega
    by_cases ok : v.normal j r
    · have e := (v.bounds (j+1) (r+1) dep).2.2.1
      unfold bit at e
      have := (v.bounds j r (by omega)).2.2.2.1
      have h := Int.mul_nonneg (Int.le_of_lt pm)
        (show 0≤v.e (j+1) (r+1)+2*v.R j r by omega)
      have z := v.fraction (by omega) good (r+1)
      have u := lo (r+1)
      have w := v.ordinary dep ok
      apply Int.le_of_mul_le_mul_left _ p
      grind
    · rw [(v.edge dep ok).1]; omega
  · obtain ⟨r,hi⟩ := (v.cycle dep).high F.groups
    suffices 2*v.gamma j r ≤ 5*m by have := hi i; omega
    by_cases ok : v.normal j r
    · have e := (v.bounds (j+1) (r+1) dep).2.2.1
      unfold bit at e
      have := (v.bounds j r (by omega)).2.2.2.2.1
      have h := Int.mul_le_mul_of_nonneg_left
        (show v.e (j+1) (r+1)+2*v.R j r≤2*a-1 by omega) (Int.le_of_lt pm)
      have z := v.fraction (by omega) good (r+1)
      have u := hi (r+1)
      have w := v.ordinary dep ok
      apply Int.le_of_mul_le_mul_left _ p
      grind
    · rw [(v.edge dep ok).1]; omega

theorem normalStep (dep : j<d) (prior : v.Repeats j t) (r i k : Nat)
    (u : v.normal j (r+t*i)) (w : v.normal j (r+t*k)) :
    (a:Int)*(v.gamma j (r+t*i)-v.gamma j (r+t*k)) ≤
      v.gamma j (r+1+t*i)-v.gamma j (r+1+t*k)+m := by
  rw [Int.mul_sub,v.ordinary dep u,v.ordinary dep w,
    Nat.add_right_comm r (t*i),Nat.add_right_comm r (t*k),
    prior.x.roll,prior.x.roll,prior.r.roll,prior.r.roll]
  have e := (v.bounds (j+1) (r+1+t*i) dep).2.2.1
  have f := (v.bounds (j+1) (r+1+t*k) dep).2.2.1
  unfold bit at e f
  have z := Int.mul_le_mul_of_nonneg_left
    (show v.e (j+1) (r+1+t*i)≤v.e (j+1) (r+1+t*k)+1 by omega) (Int.le_of_lt F.pos)
  grind

theorem pairBound (dep : j<d) (good : F.Good j) (prior : v.Repeats j t)
    (r i k : Nat) :
    2*(v.gamma j (r+t*i)-v.gamma j (r+t*k)) ≤ 3*m := by
  have pm := F.pos
  have pa := F.large
  by_cases u : v.normal j (r+t*i)
  · by_cases w : v.normal j (r+t*k)
    · have z := v.normalStep dep prior r i k u w
      have h := v.limits dep good (r+1+t*i)
      have f := v.limits dep good (r+1+t*k)
      have e := Int.mul_le_mul_of_nonneg_right (show (4:Int)≤a by omega) (Int.le_of_lt pm)
      apply Int.le_of_mul_le_mul_left _ (show 0<(a:Int) by omega)
      grind
    · rw [(v.edge dep w).1]
      have := v.limits dep good (r+t*i)
      omega
  · rw [(v.edge dep u).1]
    have := v.limits dep good (r+t*k)
    omega

theorem inside (dep : j<d) (good : F.Good j) (prior : v.Repeats j t)
    (r i k : Nat) (u : v.normal j (r+t*i)) (w : v.normal j (r+t*k)) :
    2*((a:Int)*(v.gamma j (r+t*i)-v.gamma j (r+t*k))) ≤ 5*m := by
  have := v.pairBound dep good prior (r+1) i k
  have := v.normalStep dep prior r i k u w
  omega

end Cadence.Uniform.Rail
