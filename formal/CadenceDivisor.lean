import CadenceOrder

/-! A much stronger spacing test when an odd divisor of the common
denominator survives the first turn and is coprime to the group count. -/
namespace Cadence
set_option maxHeartbeats 4500000

variable {g d : Nat} {R : Rhythm g} {b c : Int}

/-- Equivalent to coprimality when m is positive. -/
def UnitAt (m a : Int) : Prop := ∀ n : Int, m ∣ n*a → m ∣ n

namespace UnitAt
variable {m a r : Int}

theorem of_inverse (x y : Int) (h : x*a + y*m = 1) : UnitAt m a := by
  intro n e
  have v := Int.dvd_mul_of_dvd_right (b:=x) e
  have w := Int.dvd_mul_left (n*y) m
  have q := Int.dvd_add v w
  rwa [show x*(n*a)+n*y*m = n by rw [show x*(n*a)+n*y*m=n*(x*a+y*m) by grind,h,Int.mul_one]] at q

theorem times (u : UnitAt m a) (v : UnitAt m r) : UnitAt m (a*r) := by
  intro n h
  rw [←Int.mul_assoc] at h
  exact u _ (v _ h)

theorem congruent (u : UnitAt m r) (h : m ∣ a+r) : UnitAt m a := by
  intro n v
  have q := Int.dvd_mul_of_dvd_right (b:=n) h
  rw [Int.mul_add, Int.dvd_add_right v] at q
  exact u n q

theorem powers (u : UnitAt m a) (p : 0 < m) (d : Nat) : UnitAt (m^d) a := by
  induction d with
  | zero =>
    intro n _
    simp
  | succ d ih =>
    intro n h
    rw [Int.pow_succ,Int.mul_comm (m^d)] at h
    have e := u _ (Int.dvd_trans (Int.dvd_mul_right _ _) h)
    obtain ⟨t,rfl⟩ := e
    rw [Int.mul_assoc] at h
    have z := ih t (Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt p) h)
    rw [Int.pow_succ,Int.mul_comm (m^d)]
    exact Int.mul_dvd_mul_left m z

end UnitAt

namespace Record
variable (u : Record R)

private theorem sameTerm {m a b : Int} (h : m ∣ a) (e : a=b) : m ∣ b := e ▸ h

theorem startNum (i : Nat) : u.num 1 i = R.A i := by
  simp [num,Rhythm.A,u.first]

theorem slab (j i : Nat) :
    R.D ∣ u.num (j+1) (i+1) - R.a i * u.num (j+1) i := by
  refine ⟨R.a i * u.num j i - R.D^j*u.L j (i%g),?_⟩
  rw [u.next,Int.pow_succ]
  grind

/-- One turn gives g identical terms modulo D. -/
theorem factor (j i : Nat) :
    R.D ∣ u.num (j+2) i + (g:Int) * u.num (j+1) i := by
  let f := fun k => R.D^(j+1)*u.L (j+1) (k%g) - R.a k*u.num (j+1) k
  have step (k : Nat) : R.D ∣ f k + u.num (j+1) (k+1) := by
    have a := u.slab j k
    have h := Int.dvd_mul_right R.D (R.D^j*u.L (j+1) (k%g))
    have v := (Int.dvd_add_right h).mpr a
    unfold f
    rw [Int.pow_succ]
    exact sameTerm v (by grind)
  have h (n : Nat) : R.D ∣ R.scan f i n + (n:Int)*u.num (j+1) (i+n) := by
    induction n with
    | zero => simp [Rhythm.scan]
    | succ n ih =>
      have x := Int.dvd_mul_of_dvd_right (b:=R.a (i+n)) ih
      have y := Int.dvd_mul_of_dvd_right (b:=(n:Int)) (u.slab j (i+n))
      have e := Int.dvd_add (Int.dvd_add x y) (step (i+n))
      rw [Rhythm.scan,Int.natCast_succ,←Nat.add_assoc]
      exact sameTerm e (by grind)
  have r := h g
  rw [u.recur] at r
  exact r

theorem invertible {z : Int} (div : z ∣ R.D)
    (rotation : UnitAt z (g:Int)) {i : Nat} (outer : UnitAt z (R.A i)) (j : Nat) :
    UnitAt z (u.num (j+1) i) := by
  induction j with
  | zero => rw [u.startNum]; exact outer
  | succ j ih =>
    exact (rotation.times ih).congruent (Int.dvd_trans div (u.factor j i))

end Record

namespace Readout
variable {u : Record R} (p : Readout u b d) (q : Readout u c d)

theorem invariant {j : Nat} (h : j ≤ d) (i : Nat) : p.residue j i = q.residue j i := by
  induction j generalizing i with
  | zero => simp [residue,Record.slope,Record.num,p.root,q.root]
  | succ j ih =>
    let x := fun k => p.residue (j+1) k - q.residue (j+1) k
    have step (k : Nat) : x (k+1) = R.a k*x k - 0 := by
      unfold x
      rw [p.residual h,q.residual h,ih (by omega) k]
      grind
    have loop (k : Nat) : x (k+g) = x k := by
      unfold x
      rw [p.cycleResidue,q.cycleResidue]
    have v := R.around (f:=fun _ => 0) step loop i
    have zero : R.lift (fun _ => 0) i = 0 := by
      simpa using R.scalar 0 (fun _ => 0) i
    rw [zero,←Int.mul_zero R.D,Int.mul_eq_mul_left_iff (Int.ne_of_gt R.large)] at v
    unfold x at v
    omega

theorem integral (i : Nat) : R.D^d * (p.z d i - q.z d i) = (b-c)*u.num d i := by
  have h := p.invariant q (Nat.le_refl d) i
  simp only [residue,Record.slope,Nat.sub_self,Int.pow_zero,Int.one_mul] at h
  rw [Int.mul_sub,Int.sub_mul]
  omega

include p q

theorem progression {z : Int} (positive : 0 < z) (div : z ∣ R.D) (pos : 0 < d)
    (rotation : UnitAt z (g:Int)) {i : Nat} (outer : UnitAt z (R.A i)) :
    z^d ∣ b-c := by
  have unit : UnitAt z (u.num d i) := by
    have f := u.invertible div rotation outer (d-1)
    rwa [Nat.sub_add_cancel pos] at f
  apply unit.powers positive d
  rw [←p.integral q]
  apply Int.dvd_mul_of_dvd_left
  obtain ⟨w,hw⟩ := div
  exact ⟨w^d,by rw [hw,Int.mul_pow]⟩

end Readout
end Cadence
