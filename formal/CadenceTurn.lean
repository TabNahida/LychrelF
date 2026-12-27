import CadenceColumns

/-! Solve the linear equation around one turn of the time cycle.
All denominators are cleared by D = 2^(number of ordinary steps) - 1. -/
namespace Cadence.Rhythm
set_option maxHeartbeats 4000000

variable {g : Nat} (R : Rhythm g)

theorem turn (i : Nat) : R.a (i+g) = R.a i := by
  unfold a
  rw [R.period]

def total (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total i n + R.s (i+n)

theorem shift (i n : Nat) :
    R.total i n + R.s (i+n) = R.total (i+1) n + R.s i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,show i+n.succ=i+1+n by omega]
    omega

def B : Int := 2^R.total 0 g
def D : Int := R.B - 1

theorem large : 0 < R.D := by
  have pg := R.pos
  have h (n : Nat) : n ≤ R.total 0 n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [total]
      have := R.gap (0+n)
      omega
  have q := h g
  unfold D B
  match he : R.total 0 g with
  | 0 => omega
  | j+1 =>
    have : (0:Int) < 2^j := Int.pow_pos (by decide)
    rw [Int.pow_succ]
    omega

theorem common (i : Nat) : (2:Int)^R.total i g = R.B := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := R.shift i g
    rw [R.period] at e
    rw [show R.total (i+1) g = R.total i g by omega]
    exact ih

/-- Coefficients accumulated while going forward n groups from i. -/
def scan (f : Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => R.a (i+n) * scan f i n + f (i+n)

theorem shiftScan (f : Nat → Int) (i n : Nat) :
    R.scan f i (n+1) = 2^R.total (i+1) n * f i + R.scan f (i+1) n := by
  induction n with
  | zero => simp [scan,total]
  | succ n ih =>
    rw [scan,ih,show i+n.succ=i+1+n by omega,total,Int.pow_add,scan]
    unfold a
    grind

def lift (f : Nat → Int) (i : Nat) := R.scan f i g

theorem transfer {f : Nat → Int} (period : ∀ i, f (i+g) = f i) (i : Nat) :
    R.a i * R.lift f i - R.lift f (i+1) = R.D * f i := by
  have e := R.shiftScan f i g
  rw [scan, R.common, period, R.turn] at e
  unfold lift D
  rw [Int.sub_mul,Int.one_mul]
  omega

theorem loop {f : Nat → Int} (period : ∀ i, f (i+g) = f i) (i : Nat) :
    R.lift f (i+g) = R.lift f i := by
  have h (n : Nat) : R.scan f (i+g) n = R.scan f i n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [scan,scan,ih,show i+g+n=i+n+g by omega,period,R.turn]
  exact h g

theorem around {f x : Nat → Int} (step : ∀ i, x (i+1) = R.a i * x i - f i)
    (looped : ∀ i, x (i+g) = x i) (i : Nat) :
    R.D * x i = R.lift f i := by
  have h (n : Nat) : x (i+n) = 2^R.total i n * x i - R.scan f i n := by
    induction n with
    | zero => simp [scan,total]
    | succ n ih =>
      rw [← Nat.add_assoc,step,ih,total,Int.pow_add,scan]
      unfold a
      grind
  have a := h g
  rw [R.common,looped] at a
  unfold D lift
  rw [Int.sub_mul,Int.one_mul]
  omega

theorem scalar (c : Int) (f : Nat → Int) (i : Nat) :
    R.lift (fun k => c*f k) i = c*R.lift f i := by
  have h (n : Nat) : R.scan (fun k => c*f k) i n = c*R.scan f i n := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      rw [scan,scan,ih]
      grind
  exact h g

end Cadence.Rhythm
