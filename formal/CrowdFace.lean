import CrowdFront
import CrowdBlocks
import DecimalSweep

/-! Complement sums, digits and carries together to treat a run of
zeros by the same local rule as a run of eighteens. -/
namespace DecimalCrowds.Face
open DecimalRoots
open DecimalTypical (Frame inward after head loss new_head)
open Middle (upper lower)
set_option maxHeartbeats 2000000
variable {x i j : Nat} (c : Bool)

def left (x i : Nat) := if c then L x i else 9 - L x i
def right (x i : Nat) := if c then H x i else 9 - H x i
def up (x i : Nat) := if c then upper ten x i else 1 - upper ten x i
def down (x i : Nat) := if c then lower ten x i else 1 - lower ten x i
def sum (x i : Nat) := left c x i + right c x i

theorem shade (x i : Nat) : sum c x i = if c then Q x i else 18 - Q x i := by
  have := wl x i
  have := wh x i
  rw [sum,left,right,total]
  split <;> omega

theorem cap (x i : Nat) : sum c x i ≤ 18 := by
  rw [shade]
  have := qb x i
  split <;> omega

theorem bit (x i : Nat) : down c x i ≤ 1 := by
  have := lb x i
  unfold down
  split <;> omega

theorem small_low (x i : Nat) :
    left c (T x) i = (sum c x i+down c x i)%10 ∧
    down c x (i+1) = (sum c x i+down c x i)/10 := by
  rw [shade]
  have := lo x i
  have := lb x i
  have := lb x (i+1)
  have := qb x i
  have := wl (T x) i
  unfold left down
  split <;> omega

theorem small_high (fit : i < W x) :
    right c (T x) (i+E x) = (sum c x i+up c x (i+1))%10 ∧
    up c x i = (sum c x i+up c x (i+1))/10 := by
  have := hi x i fit
  have := ub x i
  have := ub x (i+1)
  have := qb x i
  have := wh (T x) (i+E x)
  rw [shade]
  unfold right up
  split <;> omega

theorem pushed (fit : i < W x) (p : sum c x i = 18) : up c x i = 1 := by
  have := (small_high c fit).2
  have u : up c x (i+1) ≤ 1 := by
    unfold up; have := ub x (i+1); split <;> omega
  omega

def here (x i : Nat) : Frame :=
  ⟨sum c x (i-1),sum c x (i-2),sum c x (i-3)⟩

def advance (x i : Nat) := loss (E x) (here c x i) (down c x (i-3))

theorem advance_bounds (x i : Nat) : E x ≤ advance c x i ∧ advance c x i ≤ 1 := by
  have := eb x
  unfold advance loss
  split
  · omega
  split <;> omega

theorem actual (room : 3 ≤ i) (fit : i+1 < W x)
    (p : sum c x i = 18) (q : sum c x (i+1) = 18) :
    let d := here c x i
    let u := down c x (i-3)
    down c x i = inward d u ∧
    here c (T x) (i+advance c x i) = after (E x) d u := by
  have h₀ := pushed c fit q
  have h₁ := pushed c (by omega) p
  obtain ⟨a₁,b₁⟩ := small_high c (x:=x) (i:=i-1) (by omega)
  obtain ⟨a₂,b₂⟩ := small_high c (x:=x) (i:=i-2) (by omega)
  obtain ⟨a₃,_⟩ := small_high c (x:=x) (i:=i-3) (by omega)
  obtain ⟨l₁,c₁⟩ := small_low c x (i-1)
  obtain ⟨l₂,c₂⟩ := small_low c x (i-2)
  obtain ⟨l₃,c₃⟩ := small_low c x (i-3)
  have a₀ := (small_high c (x:=x) (i:=i) (by omega)).1
  have l₀ := (small_low c x i).1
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
  have z : left c (T x) i = 8+down c x i := by
    have := bit c x i
    omega
  refine ⟨c₁,?_⟩
  have cur : inward (here c x i) (down c x (i-3)) = down c x i := c₁.symm
  have g : E x = 0 ∨ E x = 1 := Middle.bit ten
  rcases g with g|g
  · simp only [g,Nat.add_zero] at a₀ a₁ a₂ a₃
    simp only [after,advance,loss,cur,g,Nat.zero_ne_one,ite_false]
    by_cases f : down c x i = 0
    · simp only [f,ite_true,here,sum,show i+1-1=i by omega,
        show i+1-2=i-1 by omega,show i+1-3=i-2 by omega,
        z,a₀,a₁,a₂,l₁,l₂]
    · simp only [f,ite_false,Nat.add_zero,here,sum,a₁,a₂,a₃,l₁,l₂,l₃]
  · simp only [g,show i-1+1=i by omega,show i-2+1=i-1 by omega,
      show i-3+1=i-2 by omega] at a₁ a₂ a₃
    simp only [after,advance,loss,cur,g,ite_true]
    simp only [here,sum,
      show i+1-1=i by omega,show i+1-2=i-1 by omega,show i+1-3=i-2 by omega,
      z,a₁,a₂,a₃,l₁,l₂]

#print axioms actual
end DecimalCrowds.Face
