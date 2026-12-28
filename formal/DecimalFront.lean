import MarkerBand

/-!
Track the three sums adjacent to one end of a maximal interval.
The finite potential is a separate input, checked by the two programs.
The same lemma applies at the other end by digit reflection.
-/
namespace DecimalTypical
open Middle (pair low high lower upper next width)
abbrev ten : 1 < 10 := by decide
set_option maxHeartbeats 2000000

structure Frame where
  a : Nat
  b : Nat
  c : Nat

def here (x i : Nat) : Frame :=
  ⟨pair ten x (i-1), pair ten x (i-2), pair ten x (i-3)⟩

def Frame.ok (d : Frame) := d.a < 18 ∧ d.b ≤ 18 ∧ d.c ≤ 18

def gain (x : Nat) := upper ten x 0

def head (q h : Nat) :=
  q%10 + (if (q+h)/10 = 0 then (q+h)%10 else 1)

def inward (d : Frame) (u : Nat) :=
  (d.a+(d.b+(d.c+u)/10)/10)/10

def loss (g : Nat) (d : Frame) (u : Nat) :=
  if g = 1 then 1 else if inward d u = 0 then 1 else 0

def after (g : Nat) (d : Frame) (u : Nat) : Frame :=
  let l₃ := (d.c+u)%10
  let l₂ := (d.b+(d.c+u)/10)%10
  let l₁ := (d.a+(d.b+(d.c+u)/10)/10)%10
  let h₁ := (d.a+1)%10
  let h₂ := (d.b+(d.a+1)/10)%10
  let h₃ := (d.c+(d.b+(d.a+1)/10)/10)%10
  if g = 1 then ⟨8+inward d u+h₁,l₁+h₂,l₂+h₃⟩
  else if inward d u = 0 then ⟨17,l₁+h₁,l₂+h₂⟩
  else ⟨l₁+h₁,l₂+h₂,l₃+h₃⟩

structure Certificate (v : Nat → Frame → Nat) : Prop where
  span : ∀ q d, 0 < q → q ≤ 18 → d.ok → v q d ≤ 149
  step : ∀ q d h u, 0 < q → q ≤ 18 → d.ok → h ≤ 1 → u ≤ 1 →
    let g := (q+h)/10
    (after g d u).ok ∧
    122*loss g d u + v q d ≤ 45 + 61*g + v (head q h) (after g d u)

variable {x i : Nat}

theorem peek (x i : Nat) : pair ten x i ≤ 18 := Marker.peak ten x i

theorem small_low (x i : Nat) :
    low ten (next 10 x) i = (pair ten x i+lower ten x i)%10 ∧
    lower ten x (i+1) = (pair ten x i+lower ten x i)/10 := by
  have a := Middle.low_column ten x i
  have b : low ten (next 10 x) i < 10 := Middle.small ten _ _
  omega

theorem small_high (h : i < width ten x) :
    high ten (next 10 x) (i+gain x) = (pair ten x i+upper ten x (i+1))%10 ∧
    upper ten x i = (pair ten x i+upper ten x (i+1))/10 := by
  have a := Middle.high_column ten x i h
  have b : high ten (next 10 x) (i+upper ten x 0) < 10 := Middle.small ten _ _
  unfold gain
  omega

theorem new_head (p : 0 < x) :
    pair ten (next 10 x) 0 = head (pair ten x 0) (upper ten x 1) := by
  obtain ⟨hh,hg⟩ := small_high (i:=0) (Middle.width_pos ten p)
  have l := (small_low x 0).1
  rw [show lower ten x 0 = 0 from rfl,Nat.add_zero] at l
  unfold gain at hh
  rw [Nat.zero_add] at hh
  rw [pair,l,head,←hg]
  rcases Middle.bit ten (n:=x) (j:=0) with g|g
  · rw [g] at hh
    simp only [g,ite_true,hh]
  · simp only [g,Nat.one_ne_zero,ite_false,(Middle.grows ten x p).2 g]

def advance (x i : Nat) := loss (gain x) (here x i) (lower ten x (i-3))

theorem advance_bounds (x i : Nat) : gain x ≤ advance x i ∧ advance x i ≤ 1 := by
  unfold advance loss gain
  have := Middle.bit ten (n:=x) (j:=0)
  split
  · omega
  split <;> omega

theorem actual_frame (room : 3 ≤ i) (fit : i+1 < width ten x)
    (p : pair ten x i = 18) (q : pair ten x (i+1) = 18) :
    let d := here x i
    let u := lower ten x (i-3)
    lower ten x i = inward d u ∧
    here (next 10 x) (i+advance x i) = after (gain x) d u := by
  have h₀ := Guard.explode ten (by exact fit) (by omega)
  have h₁ := Guard.explode ten (n:=x) (j:=i) (by omega) (by omega)
  obtain ⟨a₁,b₁⟩ := small_high (x:=x) (i:=i-1) (by omega)
  obtain ⟨a₂,b₂⟩ := small_high (x:=x) (i:=i-2) (by omega)
  obtain ⟨a₃,_⟩ := small_high (x:=x) (i:=i-3) (by omega)
  obtain ⟨l₁,c₁⟩ := small_low x (i-1)
  obtain ⟨l₂,c₂⟩ := small_low x (i-2)
  obtain ⟨l₃,c₃⟩ := small_low x (i-3)
  have a₀ := (small_high (x:=x) (i:=i) (by omega)).1
  have l₀ := (small_low x i).1
  rw [show i-1+1=i by omega,h₁] at a₁ b₁
  rw [show i-2+1=i-1 by omega,b₁] at a₂ b₂
  rw [show i-3+1=i-2 by omega,b₂] at a₃
  rw [show i-3+1=i-2 by omega] at c₃
  rw [show i-2+1=i-1 by omega,c₃] at c₂
  rw [show i-1+1=i by omega,c₂] at c₁
  rw [c₃] at l₂
  rw [c₂] at l₁
  rw [p,h₀] at a₀
  rw [p] at l₀
  have z : low ten (next 10 x) i = 8+lower ten x i := by
    have := Middle.either ten (n:=x) (j:=i)
    omega
  refine ⟨c₁,?_⟩
  have cur : inward (here x i) (lower ten x (i-3)) = lower ten x i := c₁.symm
  have g : gain x = 0 ∨ gain x = 1 := Middle.bit ten
  rcases g with g|g
  · simp only [g,Nat.add_zero] at a₀ a₁ a₂ a₃
    simp only [after,advance,loss,cur,g,Nat.zero_ne_one,ite_false]
    by_cases f : lower ten x i = 0
    · simp only [f,ite_true,here,pair,show i+1-1=i by omega,
        show i+1-2=i-1 by omega,show i+1-3=i-2 by omega,
        z,a₀,a₁,a₂,l₁,l₂]
    · simp only [f,ite_false,Nat.add_zero,here,pair,a₁,a₂,a₃,l₁,l₂,l₃]
  · simp only [g,show i-1+1=i by omega,show i-2+1=i-1 by omega,
      show i-3+1=i-2 by omega] at a₁ a₂ a₃
    simp only [after,advance,loss,cur,g,ite_true]
    simp only [here,pair,
      show i+1-1=i by omega,show i+1-2=i-1 by omega,show i+1-3=i-2 by omega,
      z,a₁,a₂,a₃,l₁,l₂]

#print axioms DecimalTypical.actual_frame
end DecimalTypical
