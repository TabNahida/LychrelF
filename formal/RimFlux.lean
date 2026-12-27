import RimScore

/-! The carry record determines a linear equation in the radix.
The terms at neighboring time slots telescope. -/
namespace Rim
set_option maxHeartbeats 5600000
variable {b q s f u : Int} {a d : Side} {g : Nat}

def Side.weight (x : Side) := x.z + x.e - x.c + x.r

theorem cost_eq (b v : Int) (hv : 0 ≤ v ∧ v ≤ 1) : cost b v = b*v := by
  have : v=0 ∨ v=1 := by omega
  rcases this with rfl|rfl <;> simp [cost]

theorem Group.transport (h : Group b a d q s f u) (r : Int) :
    d.weight = -2*a.weight - 3*(a.c-r+(f-d.e)) + (b-1)*(d.c+a.r+2*d.e-f) +
      (2*u-3*r)-(2*q-3*a.r) := by
  unfold Group Side.ok at h
  rw [cost_eq b d.c (by omega), cost_eq b a.r (by omega),
      cost_eq b d.e (by omega), cost_eq b f (by omega)] at h
  unfold Side.weight
  grind

def sum (v : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => sum v i + v i

theorem sum_eq {v w : Nat → Int} (h : ∀ i, i < g → v i = w i) :
    sum v g = sum w g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [sum,sum,ih (fun i hi => h i (by omega)),h g (by omega)]

theorem sum_lt {v w : Nat → Int} (hg : 0 < g) (h : ∀ i, v i < w i) :
    sum v g < sum w g := by
  induction g with
  | zero => omega
  | succ g ih =>
    rw [sum,sum]
    cases g with
    | zero => simp only [sum]; have := h 0; omega
    | succ g => exact Int.add_lt_add (ih (by omega)) (h _)

theorem sum_cap {v : Nat → Int} {lo hi : Int} (g : Nat) (h : ∀ i, lo ≤ v i ∧ v i ≤ hi) :
    g*lo ≤ sum v g ∧ sum v g ≤ g*hi := by
  induction g with
  | zero => simp [sum]
  | succ g ih =>
    rw [sum, Int.natCast_succ, Int.add_mul, Int.add_mul _ _ hi, Int.one_mul, Int.one_mul]
    have := h g
    omega

namespace Panel
variable (z : Panel b g)

def inc (j i : Nat) : Int := (z.a (j+1) i).c + (z.a j i).r + 2*(z.a (j+1) i).e - z.f j i
def flux (j i : Nat) : Int := 2*z.q j i - 3*(z.a j i).r
def data (j i : Nat) : Int := (z.a j i).weight + 3*z.score i j
def weight (j : Nat) : Int := sum (fun i => (z.a j i).weight) g
def tally (j : Nat) : Int := sum (fun i => z.score i j) g
def coeff : Nat → Int
  | 0 => 0
  | j+1 => -2*coeff j + sum (z.inc j) g

theorem localStep (j i : Nat) (hj : j < z.len) :
    z.data (j+1) i = -2*z.data j i + (b-1)*z.inc j i + z.flux j (i+1)-z.flux j i := by
  have := (z.step j i hj).transport (z.a j (i+1)).r
  unfold data inc flux
  rw [score,change,jump]
  omega

theorem radial (j k : Nat) (hj : j < z.len) :
    sum (z.data (j+1)) k = -2*sum (z.data j) k + (b-1)*sum (z.inc j) k +
                             z.flux j k-z.flux j 0 := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    rw [sum,sum,sum,ih,z.localStep _ _ hj,Int.mul_add (b-1)]
    omega

theorem total (j : Nat) (hj : j ≤ z.len) : z.weight j + 3*z.tally j = (b-1)*z.coeff j := by
  have id : z.weight j + 3*z.tally j = sum (z.data j) g := by
    unfold weight tally
    suffices aux : ∀ k, sum (fun i => (z.a j i).weight) k +
        3*sum (fun i => z.score i j) k = sum (z.data j) k from aux g
    intro k
    induction k with
    | zero => simp [sum]
    | succ k ih =>
      rw [sum,sum,sum]
      unfold data at *
      omega
  rw [id]
  clear id
  induction j with
  | zero =>
    suffices ∀ k, sum (z.data 0) k = 0 by simp [coeff, this]
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [sum, ih, data, score, z.start, empty, Side.weight]
  | succ j ih =>
    have h : z.flux j g = z.flux j 0 := by rw [flux, flux, z.cycle, z.seam]
    rw [z.radial j g (by omega), ih (by omega), h, coeff]
    grind

end Panel
end Rim
