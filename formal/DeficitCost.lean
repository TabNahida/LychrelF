import GaugeOrbit

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- A potential on the outer digit sum. -/
def price (a : Nat) : Nat :=
  match a with
  | 4 | 6 | 7 | 8 | 10 | 11 | 12 | 14 => 1
  | 9 | 13 | 15 | 16 | 17 => 2
  | 18 => 3
  | _ => 0

def payment (a b g : Nat) := 1 + price a - (2*g + price b)
def tax (x : Nat) := payment (A x) (A (T x)) (G x)

theorem gate (hx : 0<x) : G x = up (A x) (upper ten x 1) := (highEq x 0 hx).1

theorem inRange (_hx : 0<x) : A x - 1 < 18 := by
  have h : A x < 19 := qBound x 0
  omega

theorem eachA {f : Nat → Bool} (u : each 18 (fun a => f (a+1)) = true) (hx : 0<x) :
    f (A x) = true := by
  simpa only [Nat.sub_add_cancel (sumPos hx)] using extract u (inRange hx)

/-- The six listed ordered pairs are the only positive
payments. The first projection has no negative slack. -/
def checkPay (a h : Nat) : Bool :=
  let b := one a h
  let g := up a h
  let c := payment a b g
  c ≤ 1 && 2*g + price b + c == 1 + price a &&
    (c == 0 || ((a == 1 && (b == 2 || b == 3)) || (a == 2 && b == 5) ||
      (a == 4 && b == 8) || (a == 6 && b == 12) || (a == 7 && b == 14)))

theorem numbers (hx : 0<x) : tax x ≤ 1 ∧
    2*G x + price (A (T x)) + tax x = 1 + price (A x) ∧
    (tax x = 0 ∨ ((A x=1 ∧ (A (T x)=2 ∨ A (T x)=3)) ∨
      (A x=2 ∧ A (T x)=5) ∨ (A x=4 ∧ A (T x)=8) ∨
      (A x=6 ∧ A (T x)=12) ∨ (A x=7 ∧ A (T x)=14))) := by
  have test : each 18 (fun a => each 2 (checkPay (a+1))) = true := by decide +kernel
  have z := extract (eachA (f:=fun a => each 2 (checkPay a)) test hx) (hiBound x 1)
  unfold tax
  rw [stepA hx,gate hx]
  simpa only [checkPay,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    and_assoc,or_assoc] using z

def run (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tax x + run (T x) n

theorem balance (hx : 0<x) (n : Nat) :
    2*W (O x n) + price (A (O x n)) + run x n = 2*W x + price (A x) + n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [run,←along]
    have h := ih (pos hx)
    have k := (numbers hx).2.1
    rw [gain hx] at h
    omega

theorem plus (x m n : Nat) : run x (m+n) = run x m + run (O x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,run,Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add,run,run,←along,ih,Nat.add_assoc]

theorem last (x n : Nat) : run x (n+1) = run x n + tax (O x n) := by
  rw [plus,run,run,Nat.add_zero]

theorem monotone (x : Nat) (le : m≤n) : run x m ≤ run x n := by
  rw [show n=m+(n-m) by omega,plus]
  omega

theorem none (h : run x n = 0) (j : Nat) (hj : j<n) : tax (O x j) = 0 := by
  have a := monotone x (show j+1≤n by omega)
  rw [last] at a
  omega

theorem allZero (h : ∀ j, j<n → tax (O x j)=0) : run x n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,ih (fun j hj => h j (by omega)),h _ (by omega)]

end DecimalRead.Deficit
