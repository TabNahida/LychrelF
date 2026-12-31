import DeficitCost

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open Deficit (eachA gate)

/-- The small potential compensates for the position in a slow turn. -/
def price : Nat → Nat
  | 1 => 4
  | 2 => 3
  | 3 | 4 | 5 => 2
  | 6 | 7 | 8 | 9 | 10 => 1
  | _ => 0

def cost (a b g : Nat) := 4*g+price a-(1+price b)
def fee (x : Nat) := cost (A x) (A (T x)) (G x)

theorem numbers (hx : 0<x) :
    price (A x)≤4 ∧ fee x≤3 ∧
    4*G x+price (A x)=1+price (A (T x))+fee x := by
  let f (a h : Nat) :=
    let b := one a h
    let g := up a h
    let c := cost a b g
    decide (price a≤4 ∧ c≤3 ∧ 4*g+price a=1+price b+c)
  have data : each 18 (fun i => each 2 (f (i+1)))=true := by decide +kernel
  have a := extract (eachA (f:=fun a => each 2 (f a)) data hx) (hiBound x 1)
  unfold fee
  rw [stepA hx,gate hx]
  exact of_decide_eq_true a

def run (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => fee x + run (T x) n

theorem balance (hx : 0<x) (n : Nat) :
    4*W (O x n) + price (A x) = n + 4*W x + price (A (O x n)) + run x n := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [run,←along]
    have h := ih (pos hx)
    have k := (numbers hx).2.2
    rw [gain hx] at h
    omega

theorem plus (x m n : Nat) : run x (m+n) = run x m + run (O x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,run,Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add,run,run,←along,ih,Nat.add_assoc]

theorem last (x n : Nat) : run x (n+1) = run x n + fee (O x n) := by
  rw [plus,run,run,Nat.add_zero]

theorem monotone (x : Nat) (le : m≤n) : run x m ≤ run x n := by
  rw [show n=m+(n-m) by omega,plus]
  omega

theorem none (h : run x n = 0) (j : Nat) (hj : j<n) : fee (O x j) = 0 := by
  have a := monotone x (show j+1≤n by omega)
  rw [last] at a
  omega

theorem allZero (h : ∀ j, j<n → fee (O x j)=0) : run x n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,ih (fun j hj => h j (by omega)),h _ (by omega)]

theorem lower (hx : 0<x) (n : Nat) : n+4*W x≤4*W (O x n)+4 := by
  have a := balance hx n
  have b := (numbers hx).1
  omega

theorem sharp : W (O 10000 4) = W 10000 := by
  decide +kernel

end DecimalRead.Quarter
