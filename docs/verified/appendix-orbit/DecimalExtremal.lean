import DecimalOrbit

/-! Endpoint stability for any repeated two-ended tape. At 2g = p the
    three sums are forced to traverse the distinguished eight states. -/
namespace FourPhase

theorem Triple.timing (v : Triple) {e : Nat} (b : e ≤ 1) (s : v.face < 8) :
    v.inc e = v.face%2 := by
  unfold face at *
  split at * <;> simp only [inc,hi₁,hi₂] <;> omega

namespace Tape
variable (r : Tape) (t : Int) {p g : Nat}
def toll (t : Int) := (r.view t).toll (r.view (t+1))
def misses (t : Int) : Nat → Nat
  | 0 => 0
  | n+1 => r.toll t + misses (t+1) n

theorem charge :
    r.toll t + 70*r.bit t + (r.view (t+1)).price ≤ 35+(r.view t).price := by
  have a := (Triple.charge (r.sum_good t) (r.bits t 3).2).2
  rw [(r.sum_step t).1,(r.sum_step t).2] at a
  exact a

theorem stability (n : Nat) :
    r.misses t n + 70*r.growth t n + (r.view (t+n)).price ≤ 35*n+(r.view t).price := by
  induction n generalizing t with
  | zero => simp [misses,growth]
  | succ n ih =>
    have := r.charge t
    have := ih (t+1)
    rw [misses,growth,show t+↑(n+1:Nat) = t+1+(n:Int) by omega]
    omega

theorem closed (z : r.Cycle p g) : r.misses t p + 70*g ≤ 35*p := by
  have a := r.stability t p
  rw [z.change,r.sum_period t z] at a
  omega

theorem upper (z : r.Cycle p g) : 2*g ≤ p := by have := r.closed 0 z; omega

def phaseAt (t : Int) := (r.view t).face

theorem forced (z : r.Cycle p g) (eq : 2*g = p) :
    r.phaseAt t < 8 ∧ r.phaseAt (t+1) = (r.phaseAt t+1)%8 ∧ r.bit t = r.phaseAt t%2 := by
  have free : r.toll t = 0 := by
    have a := r.closed t z
    obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt z.pos)
    rw [h,misses] at a
    omega
  have a := Triple.on_face free
  exact ⟨a.1,a.2,(r.sum_step t).1.symm.trans
    (Triple.timing (r.view t) (r.bits t 3).2 a.1)⟩

theorem phase_shift (z : r.Cycle p g) (eq : 2*g = p) (n : Nat) :
    r.phaseAt (t+n) = (r.phaseAt t+n)%8 := by
  induction n with
  | zero => simpa using (Nat.mod_eq_of_lt (r.forced t z eq).1).symm
  | succ n ih =>
    rw [Int.natCast_succ,← Int.add_assoc,(r.forced (t+n) z eq).2.1,ih]
    omega

theorem divides_eight (z : r.Cycle p g) (eq : 2*g = p) : 8 ∣ p := by
  have a := r.phase_shift 0 z eq p
  unfold phaseAt at a
  rw [r.sum_period 0 z] at a
  omega

theorem flip (z : r.Cycle p g) (eq : 2*g = p) :
    r.bit t + r.bit (t+1) = 1 := by
  have a := r.forced t z eq
  have b := r.forced (t+1) z eq
  omega

theorem powers (k : Nat) : 2^k%9 = 2^(k%6)%9 := by
  calc
    _ = 2^(k%6 + 6*(k/6))%9 := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^6),show (2^6)%9 = 1 by decide,
        Nat.one_pow]
      simp

theorem periodic_digit (z : r.Cycle p g) :
    p%2 = 0 ∧ (6 ∣ p → 3 ∣ g) ∧ (r.d t = 3 ∨ r.d t = 6 ∨ (6 ∣ p ∧ 9 ∣ g)) := by
  have pos := r.nonextreme t z
  have m := r.interior t p
  have a := r.accumulated t p
  rw [r.repeats t z,Nat.mul_mod,powers,←Nat.mul_mod] at m
  rw [r.repeats t z,r.period_total t z,z.change,Nat.mul_mod (2^p),powers,←Nat.mul_mod] at a
  have c : p%6 = 0 ∨ p%6 = 1 ∨ p%6 = 2 ∨ p%6 = 3 ∨ p%6 = 4 ∨ p%6 = 5 := by omega
  rcases c with h|h|h|h|h|h
  · rw [h,show 2^0 = 1 by decide,Nat.one_mul] at a
    have v : g*r.d t%9 = 0 := by omega
    have cases : r.d t=1 ∨ r.d t=2 ∨ r.d t=3 ∨ r.d t=4 ∨ r.d t=5 ∨ r.d t=6 ∨ r.d t=7 ∨
        r.d t=8 := by omega
    rcases cases with k|k|k|k|k|k|k|k <;> rw [k] at v <;> omega
  · rw [h,show 2^1 = 2 by decide] at m
    omega
  · rw [h,show 2^2 = 4 by decide] at m
    omega
  · rw [h,show 2^3 = 8 by decide] at m
    omega
  · rw [h,show 2^4 = 16 by decide] at m
    omega
  · rw [h,show 2^5 = 32 by decide] at m
    omega

#print axioms FourPhase.Tape.closed
#print axioms FourPhase.Tape.upper
#print axioms FourPhase.Tape.forced
#print axioms FourPhase.Tape.divides_eight
#print axioms FourPhase.Tape.periodic_digit
end Tape
end FourPhase
