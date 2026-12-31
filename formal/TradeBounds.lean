import TradeValue

namespace DecimalTrade
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower next)
open DecimalRead
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
variable {x y i j a b k n r t m u v p : Nat} {z : Bank} {s : Point}

/-- Visits at outputs 1 through n. The orbit always continues. -/
def hits (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => hit x + hits (T x) n

def incl (x n : Nat) :=
  (if x=Ordinary.rev 10 x then 1 else 0) + hits x n

def gains (x n : Nat) := W (O x n) - W x

theorem rising (hx : 0<x) (n : Nat) : W x≤W (O x n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change W x≤W (T (O x n))
    rw [gain (at_pos hx n)]
    omega

theorem splitTime (x i n : Nat) : hits x (i+n)=hits x i+hits (O x i) n := by
  induction i generalizing x with
  | zero => rw [Nat.zero_add,hits,Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add,hits,hits,←along,ih,Nat.add_assoc]

theorem telescope (data : accepts z r=true) (hx : 0<x) (n : Nat) :
    hits x n+2*W (O x n)+price z r (O x n) ≤ n+2*W x+price z r x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have v := ih (pos hx)
    rw [gain hx] at v
    have a := oneStep data hx
    rw [hits,←along]
    omega

theorem combined (data : accepts z r=true) (hx : 0<x) (n : Nat) :
    hits x n+2*gains x n ≤ n+5 ∧ incl x n+2*gains x n ≤ n+6 := by
  have b := telescope data hx n
  have c := maxPrice z r x
  have d := rising hx n
  unfold incl gains
  split <;> omega

/-- One palindrome start attains both constants at the same time. -/
theorem bothSharp : hits 10001 17=10 ∧ incl 10001 17=11 ∧ gains 10001 17=6 := by
  decide +kernel

theorem otherSharp : hits 902110009 14=3 ∧ gains 902110009 14=8 := by
  decide +kernel

theorem prefix196 :
    every 17 (fun t =>
      let z := hits 196 t+2*gains 196 t
      if t==9 then z==t+1 else
      if t==0 || t==2 || t==4 || t==8 || t==10 then z==t else z<t) = true := by
  decide +kernel

theorem anchor (data : accepts z r=true) (hx : 0<x)
    (hi : i≤n) (u : hits x i+2*W (O x i)+price z r (O x i)<i+2*W x) :
    hits x n+2*gains x n<n := by
  have a := telescope data (at_pos hx i) (n-i)
  rw [shift,Nat.add_sub_of_le hi] at a
  have b := splitTime x i (n-i)
  rw [Nat.add_sub_of_le hi] at b
  have c := rising hx n
  unfold gains
  omega

theorem for196 (data : accepts z r=true)
    (u : hits 196 17+2*W (O 196 17)+price z r (O 196 17)<17+2*W 196) (n : Nat) :
    hits 196 n+2*gains 196 n≤n+1 ∧
    (hits 196 n+2*gains 196 n=n+1 ↔ n=9) ∧
    (hits 196 n+2*gains 196 n=n ↔ n=0 ∨ n=2 ∨ n=4 ∨ n=8 ∨ n=10) := by
  by_cases h : n<17
  · have a := every_ok prefix196 h
    simp only [Bool.or_eq_true,beq_iff_eq] at a
    split at a
    · rw [beq_iff_eq] at a
      omega
    split at a
    · rw [beq_iff_eq] at a
      omega
    rw [decide_eq_true_eq] at a
    omega
  have b := anchor data (by decide : 0<196) (by omega : 17≤n) u
  omega

end DecimalTrade
