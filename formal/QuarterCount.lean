import QuarterStripe
import TradeBounds

namespace DecimalRead.Quarter.Band
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalTrade (hits splitTime hit gains)

/-- Two finite tests on actual orbits. All positions are counted at
outputs, beginning with the result of the addition at offset zero. -/
def smallWindow : Prop := ∀ x, 0<x → hits x 105 ≤ 12

def spaced (k l r : Nat) : Prop :=
  ∀ x, 0<x → ∀ m, m≤k → stripe x (l+m+r) → hits (O x l) m ≤ 1

def rooms (x n k l r : Nat) : Prop :=
  ∀ i m, l≤i → m≤k → i+m+r≤n → hits (O x i) m ≤ 1

theorem crop (a : stripe x n) (b : i+m≤n) : stripe (O x i) m := by
  intro j hj
  rw [shift,shift,←Nat.add_assoc]
  exact a _ (by omega)

theorem padding (hx : 0<x) (h : run x n<3) (test : spaced k a b) :
    rooms x n k (6+a) (b+12) := by
  intro i m le small done
  let v := i-(6+a)
  have sum : run (O x v) (6+(a+m+b)+12) < 3 := by
    have t := monotone x (show v+(6+(a+m+b)+12) ≤ n by omega)
    rw [plus] at t
    omega
  have band := protectedStripe (at_pos hx v) sum
  have e := test _ (at_pos (at_pos hx v) 6) _ small band
  rwa [shift,shift,show v+(6+a)=i by omega] at e

theorem pack {l : Nat} (ok : rooms x n k l r) (hk : 0<k)
    (hl : l≤i) (hr : i+m+r≤n) : k*hits (O x i) m + 1 ≤ m+k := by
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    by_cases a : m<k
    · by_cases z : m=0
      · subst m; rw [hits]; omega
      have b := Nat.mul_le_mul_left k (ok i m hl (by omega) hr)
      omega
    have t := Nat.mul_le_mul_left k (ok i k hl (Nat.le_refl _) (by omega))
    have e := ih (m-k) (by omega) (i:=i+k) (by omega) (by omega)
    have f := splitTime (O x i) k (m-k)
    rw [shift,show k+(m-k)=m by omega] at f
    rw [f,Nat.mul_add]
    omega

theorem smallCount (q : smallWindow) (hx : 0<x) (le : n≤105) : hits x n≤12 := by
  have a := splitTime x n (105-n)
  rw [Nat.add_sub_of_le le] at a
  have b := q x hx
  omega

theorem twoEnds (q : smallWindow) (hx : 0<x) (le : 210≤n) :
    hits x n ≤ hits (O x 105) (n-210) + 24 := by
  have a := splitTime x 105 (n-105)
  have b := splitTime (O x 105) (n-210) 105
  rw [show 105+(n-105)=n by omega] at a
  rw [show n-210+105=n-105 by omega] at b
  have c := q x hx
  have d := q _ (at_pos (at_pos hx 105) (n-210))
  omega

/-- A low-cost interval has two ends of length 105, two strips of
length 96 with at most two hits each, and a sparse center. Shorter
intervals require no additional assumptions. -/
theorem segment (q : smallWindow) (a : spaced 48 78 90) (b : spaced 156 195 189)
    (hx : 0<x) (h : run x n<3) :
    156*hits x n ≤ n+4121 := by
  by_cases short : n<210
  · have c := splitTime x (min n 105) (n-min n 105)
    rw [Nat.add_sub_of_le (show min n 105≤n by omega)] at c
    have d := smallCount q hx (show min n 105≤105 by omega)
    have e := smallCount q (at_pos hx (min n 105)) (show n-min n 105≤105 by omega)
    omega
  have ends := twoEnds q hx (show 210≤n by omega)
  have mid := padding hx h a
  by_cases medium : n<402
  · have c := pack mid (by decide) (i:=105) (m:=n-210) (by decide) (by omega)
    omega
  have left := pack mid (by decide) (i:=105) (m:=96) (by decide) (by omega)
  have right := pack mid (by decide) (i:=n-201) (m:=96) (by omega) (by omega)
  have center := pack (padding hx h b) (by decide) (i:=201) (m:=n-402) (by decide) (by omega)
  have u := splitTime (O x 105) 96 (n-306)
  rw [show 96+(n-306)=n-210 by omega,shift, show 105+96=201 by decide] at u
  have v := splitTime (O x 201) (n-402) 96
  rw [show (n-402)+96=n-306 by omega,shift,show 201+(n-402)=n-201 by omega] at v
  omega

theorem threshold (h : 3≤run x n) :
    ∃ i, i<n ∧ run x i < 3 ∧ 3≤run x (i+1) := by
  induction n with
  | zero => rw [run] at h;omega
  | succ n ih =>
    by_cases e : run x n < 3
    · exact ⟨n,by omega,e,h⟩
    obtain ⟨i,a,b,c⟩ := ih (by omega)
    exact ⟨i,by omega,b,c⟩

/-- Split at the first step which brings the cost to at least three.
Every such step is charged once even if the cost jumps past three. -/
theorem bound (q : smallWindow) (a : spaced 48 78 90) (b : spaced 156 195 189)
    (hx : 0<x) (n : Nat) :
    156*hits x n ≤ n+4121+4276*(run x n / 3) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : run x n < 3
    · have e := segment q a b hx h
      omega
    obtain ⟨i,hi,low,high⟩ := threshold (x:=x) (n:=n) (by omega)
    have first := segment q a b hx low
    let m := n-(i+1)
    have rest := ih m (by omega) (at_pos hx (i+1))
    have cut := splitTime x (i+1) m
    have cost := plus x (i+1) m
    rw [show i+1+m=n by omega] at cut cost
    have single := splitTime x i 1
    have v : hits (O x i) 1 ≤ 1 := by
      rw [hits,hits]
      unfold hit
      split <;> omega
    omega

theorem slope (q : smallWindow) (a : spaced 48 78 90) (b : spaced 156 195 189)
    (hx : 0<x) (n : Nat) :
    468*hits x n + 4273*n ≤ 17104*gains x n + 29467 := by
  have e := bound q a b hx n
  have u := balance hx n
  have v := (numbers hx).1
  unfold gains
  omega

/-- A rational density statement, also valid along subsequences.
The precision p can be chosen arbitrarily large. -/
theorem density (q : smallWindow) (a : spaced 48 78 90) (b : spaced 156 195 189)
    (hx : 0<x) (big : 29467*p≤n) (near : p*(4*gains x n) ≤ p*n+n/4276) :
    p*(156*hits x n) ≤ (p+1)*n := by
  have d := Nat.mul_le_mul_left p (slope q a b hx n)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm p 468,Nat.mul_left_comm p 4273,
    Nat.mul_left_comm p 17104,Nat.mul_comm p 29467] at d
  rw [Nat.mul_left_comm p 4] at near
  rw [Nat.mul_left_comm p 156,Nat.add_mul,Nat.one_mul]
  omega

end DecimalRead.Quarter.Band
