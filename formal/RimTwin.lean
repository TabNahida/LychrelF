import RimRay

/-! A matching pair of paths in bases 2^k-2 and 2^k-1. -/
namespace Rim.Near
set_option maxHeartbeats 5500000
variable {k i : Nat} {a : Int}

def side (k : Nat) (a : Int) (i : Nat) : Side :=
  if i = 0 then empty else
    ⟨prev k a i, bit k a i, 1-prev k a i, off k a i⟩

def input (k : Nat) (a : Int) (i : Nat) :=
  if i = 0 then radix k a-2 else radix k a + cost (radix k a) (bit k a i)
     -2+bit k a i-off k a i-bit k a (i+1)

def inner (k : Nat) (a : Int) (i : Nat) :=
  off k a (i+1)+cost (radix k a) (1-bit k a i)

theorem digit {b u v r c h x y : Int}
    (hb : 62 ≤ b) (hr : r=0 ∨ r=1) (hc : c=0 ∨ c=1) (hh : h=0 ∨ h=1)
    (hx : 1 ≤ x ∧ x ≤ b-3 ∧ 2*x = u-5-2*r+c)
    (hy : 1 ≤ y ∧ y ≤ b-3 ∧ 2*y = v-5-2*h+r)
    (eq : v+2*u = 2*b+7+(if r = 1 then 2*b+7 else 0)) :
    let q := b + cost b r - 2 + r - x - h
    Group b ⟨c,r,1-c,x⟩ ⟨r,h,1-r,y⟩ q (y+cost b (1-r)) (1-r) q := by
  dsimp [Group,Side.ok,cost]
  split at eq <;> (repeat' split) <;> omega

theorem path (hk : 6 ≤ k) (ha : a=3 ∨ a=5) (hi : i < 2*k-1) :
    Group (radix k a) (side k a i) (side k a (i+1))
      (input k a i) (inner k a i) (1-bit k a i) (input k a i) := by
  have b := good hk ha
  by_cases j : i=0
  · subst i
    obtain ⟨r,h,e⟩ := zero hk ha
    simp [Group, Side.ok, side, input, inner, prev, r,h,e,empty,cost]
    omega
  have link : prev k a (i+1) = bit k a i := by simp [prev]
  have z := band hk ha (i := i+1) (by omega) hi
  rw [link] at z
  have g := ellRule hk ha hi
  rw [b.2] at g
  have y := digit b.1 (bits k a i) (bits k a (i-1)) (bits k a (i+1))
    (band hk ha (i:=i) (by omega) (by omega)) z g
  simp only [side, input, inner, j, Nat.succ_ne_zero, ite_false, link]
  exact y

def board (k : Nat) (a : Int) (hk : 6 ≤ k) (ha : a=3 ∨ a=5) :
    Panel (radix k a) 1 where
  size := by have := good hk ha; omega
  len := 2*k-1
  depth := by omega
  count := by decide
  a j _ := side k a j
  q j _ := input k a j
  f j _ := 1-bit k a j
  s j _ := inner k a j
  step _ _ hj := path hk ha hj
  start _ := rfl
  lead _ := by have := zero hk ha; omega
  seam _ := rfl
  cycle _ := rfl

theorem indistinguishable (hk : 6 ≤ k) :
    ∃ (x : Panel ((2:Int)^k-2) 1) (y : Panel ((2:Int)^k-1) 1),
      x.len = 2*k-1 ∧ y.len = 2*k-1 ∧ ∀ i, i < 2*k-1 →
      x.symbol i = y.symbol i := by
  have l : (2:Int)^k-2 = radix k 3 := by unfold radix; omega
  have r : (2:Int)^k-1 = radix k 5 := by unfold radix; omega
  rw [l,r]
  refine ⟨board k 3 hk (.inl rfl), board k 5 hk (.inr rfl), rfl, rfl, ?_⟩
  intro i hi
  have e := matchBit hk hi
  have f := matchBit hk (show i-1 < 2*k-1 by omega)
  simp only [Panel.symbol, Panel.C, Panel.R, Panel.E, Panel.H, board, sum,
             side, prev, Nat.succ_ne_zero,ite_false,Nat.succ_sub_one, e, f]
  split <;> rfl

#print axioms indistinguishable
end Rim.Near
