import TradeLocal

namespace DecimalTrade
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower next)
open DecimalRead
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {x y i j a b k n r t m u v p : Nat} {z : Bank} {s : Point}

/-- The price is the smallest bound along a path. No consistency of
the bank is assumed. It suffices to check the input child bounds. -/
def value (z : Bank) (x : Nat) : Nat → Nat → Nat → Nat
  | 0,_,i => i%8
  | n+1,j,i => min (i%8) (value z x n (j+1) (read z i (pair ten x j)))

def price (z : Bank) (r x : Nat) :=
  min 5 (value z x 13 1 (read z r (A x)))

theorem valueBound (z : Bank) (x n j i : Nat) : value z x n j i ≤ i%8 := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [value]; exact Nat.min_le_left _ _

theorem leaf (z : Bank) (x n j : Nat) (h : i<8) : value z x n j i=i%8 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [value,read,ite_eq_left h,ih,Nat.min_self]

theorem maxPrice (z : Bank) (r x : Nat) : price z r x≤5 := Nat.min_le_left _ _

theorem finish (hs : Actual x j s) (a : s.final=true) :
    hit x + 2*G x + s.y%8 ≤ 1+s.x%8 := by
  have m : hit x≤s.m := by
    unfold hit
    split
    · rename_i h
      rw [hs.2.2.2 h]
      exact Nat.le_refl _
    · omega
  have g : (if s.d=0 then 0 else 2)=2*G x := by
    rw [hs.1]
    rcases Middle.bit ten (n:=x) (j:=0) with v|v <;> simp [lag,G,v]
  unfold Point.final at a
  rw [decide_eq_true_eq,g] at a
  omega

theorem desc (hx : 0<x) (hs : Actual x j s) (h : verify z n s=true) :
    hit x+2*G x+value z (T x) n j s.y ≤ 1+value z x n j s.x := by
  induction n generalizing j s with
  | zero => exact finish hs h
  | succ n ih =>
    rw [verify] at h
    by_cases b : s.x<8
    · rw [ite_eq_left b] at h
      have a := finish hs h
      rw [leaf _ _ _ _ b]
      have := valueBound z (T x) (n+1) j s.y
      omega
    rw [ite_eq_right b] at h
    obtain ⟨v,hv,u,f,g⟩ := hs.select hx z
    have t := every_ok h hv
    dsimp only at t
    rw [Bool.and_eq_true,decide_eq_true_eq] at t
    have a := ih u t.2
    have e := Nat.le_trans (valueBound z x n (j+1) (step z s v).x) t.1
    rw [value,value,←f,←g,Nat.min_eq_right e]
    have w := Nat.min_le_right (s.y%8) (value z (T x) n (j+1) (step z s v).y)
    omega

theorem oneStep (data : accepts z r=true) (hx : 0<x) :
    hit x+2*G x+price z r (T x) ≤ 1+price z r x := by
  have ab : good z r (A x) (upper ten x 1)=true := by
    have a : A x<19 := qBound x 0
    have b := sumPos hx
    have u := every_ok data (show A x-1<18 by omega)
    rw [Nat.sub_add_cancel b,Bool.and_eq_true] at u
    rcases Middle.bit ten (n:=x) (j:=1) with h|h
    · rw [h];exact u.1
    rw [h];exact u.2
  let s := start z r (A x) (upper ten x 1)
  have g : (A x+upper ten x 1)/10=G x := (highEq x 0 hx).1.symm
  have w : Actual x 1 s ∧ s.x=read z r (A x) ∧ s.y=read z r (A (T x)) := by
    unfold s start
    simp only [g]
    exact (startActual hx r).advance hx z
  change (decide (s.x%8≤5) && verify z 13 s)=true at ab
  rw [Bool.and_eq_true,decide_eq_true_eq] at ab
  have a := desc hx w.1 ab.2
  have b := Nat.le_trans (valueBound z x 13 1 s.x) ab.1
  unfold price
  rw [←w.2.1,←w.2.2,Nat.min_eq_right b]
  have v := Nat.min_le_right 5 (value z (T x) 13 1 s.y)
  omega

end DecimalTrade
