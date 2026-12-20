import DecimalRate

/-! Digit sums on both boundaries. One step multiplies by 2 modulo 9,
    with a single correction for the shifted high edge on overflow. -/
namespace FourPhase.Tape
variable (r : Tape) (t : Int) {g p : Nat}

def sum (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sum x k + x k

def pair (t : Int) (n : Nat) := sum (r.x t) n + sum (r.y t) n

theorem low_sum (n : Nat) :
    (sum (r.x (t+1)) n + r.c t n) % 9 = r.pair t n % 9 := by
  induction n with
  | zero => simp [pair,sum,(r.first t).1]
  | succ n ih =>
    have v := r.low t n
    unfold pair at *
    simp only [sum]
    omega

theorem high_sum (n : Nat) :
    (sum (fun j => r.y (t+1) (j+r.bit t)) n + r.bit t) % 9 =
      (r.pair t n + r.h t n) % 9 := by
  induction n with
  | zero => simp [pair,sum,bit]
  | succ n ih =>
    have v := r.high t n
    unfold pair bit at *
    simp only [sum]
    omega

theorem slide (x : Nat → Nat) (n : Nat) :
    sum (fun j => x (j+1)) n + x 0 = sum x n + x n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,sum]
    omega

def total (t : Int) := r.pair t r.K

theorem digit_sum :
    (r.total (t+1) + r.bit t * r.d (t+1)) % 9 = (2*r.total t) % 9 := by
  have h := r.high_sum t r.K
  have l := r.low_sum t r.K
  have eq : r.c t r.K = r.h t r.K :=
    (r.steady t (Nat.le_refl _)).1.trans (r.steady t (Nat.le_refl _)).2.1.symm
  unfold total pair at *
  by_cases b : r.bit t = 0
  · simp only [b,Nat.add_zero,Nat.zero_mul] at h ⊢
    change sum (r.y (t+1)) r.K % 9 = _ at h
    omega
  · have u : r.bit t = 1 := by have := (r.bits t 0).2; unfold bit at *; omega
    rw [u] at h ⊢
    rw [Nat.one_mul]
    have shift := slide (r.y (t+1)) r.K
    rw [r.inserted t u,(r.middle (t+1) r.K (by unfold K; omega)).2] at shift
    omega

theorem mulEq {u v : Nat} (k : Nat) (h : u%9 = v%9) :
    k*u%9 = k*v%9 := by rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem interior (n : Nat) :
    r.d (t+n)%9 = 2^n*r.d t%9 := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have v : r.d (t+1)%9 = 2*r.d t%9 := by have := r.advance t; omega
    rw [show t+↑(n+1:Nat) = t+1+(n:Int) by omega, ih (t+1), Nat.pow_succ,
      Nat.mul_assoc, mulEq _ v]

theorem accumulated (n : Nat) :
    (r.total (t+n) + r.growth t n * r.d (t+n))%9 = 2^n*r.total t%9 := by
  induction n generalizing t with
  | zero => simp [growth]
  | succ n ih =>
    have a := mulEq (2^n) (r.digit_sum t)
    rw [Nat.mul_add, Nat.mul_left_comm (2^n) (r.bit t),←Nat.mul_assoc (2^n) 2] at a
    have b := mulEq (r.bit t) (r.interior (t+1) n)
    have c := ih (t+1)
    rw [show t+↑(n+1:Nat) = t+1+(n:Int) by omega,growth,Nat.add_mul,Nat.pow_succ]
    omega

theorem period_total (z : r.Cycle p g) : r.total (t+p) = r.total t := by
  have e : r.x (t+p) = r.x t := funext (z.low t)
  have f : r.y (t+p) = r.y t := funext (z.high t)
  simp only [total,pair,e,f]

theorem pow_block (g : Nat) : 2^(4*g)%9 = 2^(4*(g%3))%9 := by
  rw [Nat.pow_mul, Nat.pow_mul]
  calc
    _ = (2^4)^(g%3 + 3*(g/3))%9 := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod ((2^4)^3),
        show ((2^4)^3)%9 = 1 by decide,Nat.one_pow]
      simp

/-- At equality, a nonalternating middle requires growth divisible by nine. -/
theorem alternating (z : r.Cycle (4*g) g) (ng : g%9 ≠ 0) :
    r.d t = 3 ∨ r.d t = 6 := by
  have h := r.nonextreme t z
  have m := r.interior t (4*g)
  have a := r.accumulated t (4*g)
  rw [r.repeats t z,Nat.mul_mod, pow_block,←Nat.mul_mod] at m
  rw [r.repeats t z,r.period_total t z,z.change,Nat.mul_mod (2^(4*g)),pow_block,←Nat.mul_mod] at a
  have c : g%3 = 0 ∨ g%3 = 1 ∨ g%3 = 2 := by omega
  rcases c with x|x|x
  · rw [x,show 2^(4*0) = 1 by decide,Nat.one_mul] at a
    have y : g*r.d t % 9 = 0 := by omega
    rw [Nat.mul_mod] at y
    have q : g%9 = 3 ∨ g%9 = 6 := by omega
    rcases q with q|q <;> rw [q] at y <;> omega
  · rw [x,show 2^(4*1) = 16 by decide] at m
    omega
  · rw [x,show 2^(4*2) = 256 by decide] at m
    omega

#print axioms FourPhase.Tape.digit_sum
#print axioms FourPhase.Tape.accumulated
#print axioms FourPhase.Tape.alternating
end FourPhase.Tape
