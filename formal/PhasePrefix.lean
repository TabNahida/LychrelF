import PhaseCycle

/-! Restrict a rotation to a fixed prefix of binary carries.
Among t rotations with 2^l possible prefixes, a common prefix
gives a separation estimate of order a^l. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

namespace Rail
variable (v : Rail F)

def tag (j i : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 2*tag j i r+(v.f j (i+r+1)).toNat

theorem tagBound (dep : j<d) (i r : Nat) : v.tag j i r < 2^r := by
  induction r with
  | zero => simp [tag]
  | succ r ih =>
    have := (v.grows j (i+r+1) dep).2
    rw [tag,Nat.pow_succ]
    omega
end Rail

namespace FirstCycle
variable (s : FirstCycle F j t n) (v : Rail F)
include s

theorem amplify (i k l : Nat) (eq : v.tag j i l=v.tag j k l) :
    F.x (j+1) (l+i)-F.x (j+1) (l+k) =
      ((a^l:Nat):Int)*(F.x (j+1) (0+i)-F.x (j+1) (0+k)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have bi := v.grows j (i+l+1) s.dep
    have bk := v.grows j (k+l+1) s.dep
    unfold bit at bi bk
    rw [Rail.tag,Rail.tag] at eq
    have last : v.f j (i+l+1)=v.f j (k+l+1) := by omega
    have prev := ih (by omega)
    have z := v.repeats (Nat.le_of_lt s.dep) s.old
    have e (u : Nat) :
        (a:Int)*F.x (j+1) (l+u) = F.x (j+1) (l.succ+u)-a*F.x j l +
          m*(2*v.R j l+v.f j (u+l+1)) := by
      rw [v.simple s.dep ((F.good v.borders s.dep).2 (by omega)),
        show l+u+1=l.succ+u by omega,show u+l+1=l.succ+u by omega]
      have ex := z.x.roll l u
      have er := z.r.roll l u
      rw [Nat.one_mul] at ex er
      rw [ex,er]
    rw [Nat.pow_succ',Int.natCast_mul,Int.mul_assoc,←prev,Int.mul_sub,e i,e k,last]
    simp only [Nat.succ_eq_add_one]
    omega

include v in
theorem packed {l b : Nat} (few : 2^l*b < t) :
    (a-1)*a^l*b ≤ n := by
  have u := v.narrow s.dep ((F.good v.borders s.dep).2 (by omega))
    (v.repeats (Nat.le_of_lt s.dep) s.old)
  apply (s.classes 0).colours (s.classes l) _ (fun i => v.tag j i l)
    (fun i => v.tagBound s.dep i l) (fun i k => s.amplify v i k l)
    (Nat.pow_pos (by have := F.large; omega)) few
  intro i k
  rw [Int.natCast_sub (by have := F.large; omega),Int.natCast_one]
  simpa only [Nat.one_mul] using u l i k

include v in
theorem atThree (big : 3≤t) : (a-1)*a≤n := by
  simpa using s.packed v (show 2^1*1<t by omega)

include v in
theorem atFive (big : 5≤t) : (a-1)*a^2≤n := by
  simpa using s.packed v (show 2^2*1<t by omega)

include v in
theorem three (e : t=3) : n=a*a+a+1 := by
  have k := s.seriesOrder
  rw [e] at k
  have eq : series a 3=a*a+a+1 := by simp [series,Nat.mul_add]
  rw [eq] at k
  have le := s.atThree v (by omega)
  rw [Nat.sub_mul,Nat.one_mul] at le
  have h := Nat.mul_le_mul_right a F.large
  obtain ⟨r,hr⟩ := k
  have pn := (s.ord 0).positive
  by_cases b : 2≤r
  · have := Nat.mul_le_mul_left n b
    have := F.large
    omega
  have u : r=1 := by
    by_cases z : r=0
    · rw [z,Nat.mul_zero] at hr; omega
    omega
  rw [u,Nat.mul_one] at hr
  exact hr.symm

end FirstCycle
end Cadence.Uniform
