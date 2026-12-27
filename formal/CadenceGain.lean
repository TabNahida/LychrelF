import CadenceScale

/-! A per-factor spacing theorem. In the prime case h is the valuation of
the number of groups, u the valuation of the initial numerator, and h+l
is any lower bound on the valuation of the common denominator. -/
namespace Cadence
set_option maxHeartbeats 4500000

variable {g p h u l : Nat} {R : Rhythm g}

structure Gain (R : Rhythm g) (p h u l : Nat) : Prop where
  pos : 1 < p
  odd : ∃ z : Int, (p:Int) = 2*z+1
  count : ∃ v, g = p^h*v ∧ UnitAt p (v:Int)
  den : (p:Int)^(h+l) ∣ R.D
  init : ∃ w, R.A 0 = (p:Int)^u*w ∧ UnitAt p w
  larger : u < l

namespace Gain
variable (a : Gain R p h u l)
include a

theorem lift : Nonempty (Scale R p ((p:Int)^h) ((p:Int)^u)) := by
  obtain ⟨v,hv,unit⟩ := a.count
  obtain ⟨z,hz⟩ := a.den
  let S := (p:Int)^l*z
  have div : (p:Int)*p^u ∣ S := by
    unfold S
    rw [Int.mul_comm,←Int.pow_succ]
    have lt := a.larger
    exact ⟨(p:Int)^(l-(u+1))*z,by rw [←Int.mul_assoc,←Int.pow_add,show (u+1)+(l-(u+1))=l by omega]⟩
  have near := Pascal.Near.cover (Int.dvd_trans (Int.dvd_mul_right _ _) div) a.odd
    (show p^h ∣ g from ⟨v,hv⟩)
  refine ⟨⟨v,S,?_,?_,div,a.init,unit,near⟩⟩
  · rw [hv,Int.natCast_mul,Int.natCast_pow]
  · rw [hz,Int.pow_add,Int.mul_assoc]

theorem exactFactor (r : Record R) (n : Nat) :
    ∃ w, r.num (n+1) 0 = (p:Int)^(u+h*n)*w ∧ UnitAt p w := by
  obtain ⟨s⟩ := a.lift
  rw [Int.pow_add,Int.pow_mul]
  exact s.factor r n

/-- A common input modulus clears at least this much of the denominator.
There is no assumption that the same schedule has an actual infinite return. -/
theorem spacing {r : Record R} {b c : Int} {n : Nat}
    (left : Readout r b (n+1)) (right : Readout r c (n+1)) :
    (p:Int)^(h+(l-u)+l*n) ∣ b-c := by
  obtain ⟨w,hw,unit⟩ := a.exactFactor r n
  have pp := a.pos
  have pos : 0 < (p:Int) := by omega
  apply unit.powers pos
  have div : (p:Int)^((h+l)*(n+1)) ∣ R.D^(n+1) := by
    obtain ⟨z,hz⟩ := a.den
    exact ⟨z^(n+1),by rw [hz,Int.mul_pow,Int.pow_mul]⟩
  have v : (p:Int)^((h+l)*(n+1)) ∣ R.D^(n+1)*(left.z (n+1) 0-right.z (n+1) 0) := Int.dvd_mul_of_dvd_left div
  have pow : (h+l)*(n+1) = (u+h*n) + (h+(l-u)+l*n) := by
    rw [Nat.mul_succ, Nat.add_mul]
    have := a.larger
    omega
  rw [left.integral right 0,hw,pow,Int.pow_add,Int.mul_left_comm (b-c)] at v
  exact Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt (Int.pow_pos pos)) v

theorem columns {r : Sheet R} {b c : Int} {n : Nat}
    (left : Columns r b (n+1)) (right : Columns r c (n+1)) :
    (p:Int)^(h+(l-u)+l*n) ∣ b-c := a.spacing left.read right.read

end Gain
end Cadence
