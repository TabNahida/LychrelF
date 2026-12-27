import RimCounts

/-! Two close radices follow the same branch of the doubling map
through layer 2*k-2. We work with ordinary integers, without division. -/
namespace Rim.Near
set_option maxHeartbeats 7000000
variable {k i : Nat} {a : Int}

def radix (k : Nat) (a : Int) := (2:Int)^k + (a-7)/2
def modl (k : Nat) (a : Int) := 2*(2:Int)^k + a

def num (k : Nat) (a : Int) (i : Nat) : Int :=
  if i < k then 3*2^i else
  if i = k then (2:Int)^k - a else
  if i < 2*k-1 then modl k a - 3*a*2^(i-(k+1))
  else 2*modl k a - 3*a*2^(k-2)

def above (k i : Nat) : Prop := i+1 = k ∨ (k < i ∧ i+2 < 2*k)
instance (k i : Nat) : Decidable (above k i) := by unfold above; infer_instance

theorem powMono {i j : Nat} (h : i ≤ j) : (2:Int)^i ≤ 2^j := by
  induction h with
  | refl => omega
  | @step j _ ih =>
    have := Int.pow_pos (m := j) (by decide : 0 < (2:Int))
    rw [Int.pow_succ]
    omega

theorem sizes (hk : 6 ≤ k) :
    64 ≤ (2:Int)^k ∧ 2*(2:Int)^(k-1) = 2^k ∧ 4*(2:Int)^(k-2) = 2^k ∧
    8*(2:Int)^(k-3) = 2^k ∧ 16*(2:Int)^(k-4) = 2^k := by
  refine ⟨powMono (i := 6) hk, ?_, ?_, ?_, ?_⟩
  · exact (Int.pow_add 2 1 (k-1)).symm.trans (by rw [show 1+(k-1) = k by omega])
  · exact (Int.pow_add 2 2 (k-2)).symm.trans (by rw [show 2+(k-2) = k by omega])
  · exact (Int.pow_add 2 3 (k-3)).symm.trans (by rw [show 3+(k-3) = k by omega])
  · exact (Int.pow_add 2 4 (k-4)).symm.trans (by rw [show 4+(k-4) = k by omega])

theorem bands (hk : 6 ≤ k) (ha : a=3 ∨ a=5) (hi : i ≤ 2*k-1) :
    (2 ≤ i → 9 ≤ num k a i ∧ num k a i + 9 ≤ modl k a) ∧
    (i < 2*k-1 → (if above k i then modl k a < 2*num k a i
                                  else 2*num k a i < modl k a)) := by
  have hx := sizes hk
  have lo (t : Nat) : 0 < (2:Int)^t := Int.pow_pos (by decide)
  have h := lo (i-(k+1))
  have h₀ : 2 ≤ i → 4 ≤ (2:Int)^i := fun p => powMono (i := 2) p
  have h₁ : i ≤ k-2 → (2:Int)^i ≤ 2^(k-2) := powMono
  have h₂ : i = k-1 → (2:Int)^i = 2^(k-1) := fun p => by rw [p]
  have h₃ : i-(k+1) ≤ k-4 → (2:Int)^(i-(k+1)) ≤ 2^(k-4) := powMono
  have h₄ : i = 2*k-2 → (2:Int)^(i-(k+1)) = 2^(k-3) := fun p => by
    rw [show i-(k+1) = k-3 by omega]
  rcases ha with rfl|rfl <;> unfold num modl <;>
    split <;> simp only [above, Int.reduceMul] <;> (repeat' split) <;> omega

theorem nextNum (hk : 6 ≤ k) (ha : a=3 ∨ a=5) (hi : i < 2*k-1) :
    num k a (i+1) = 2*num k a i - (if above k i then modl k a else 0) := by
  have hx := sizes hk
  unfold num modl
  have small : i+1 = k → 2*(2:Int)^i = 2^k := by
    intro p
    rw [←p, Int.pow_succ]; omega
  have mid : k < i → (2:Int)^(i+1-(k+1)) = 2^(i-(k+1))*2 := by
    intro p
    rw [show i+1-(k+1) = i-(k+1)+1 by omega, Int.pow_succ]
  have endp : i = 2*k-2 → (2:Int)^(i-(k+1)) = 2^(k-3) := by
    intro p
    rw [show i-(k+1) = k-3 by omega]
  have start : i=k → (2:Int)^(i+1-(k+1)) = 1 := by
    intro p
    rw [p, Nat.sub_self,Int.pow_zero]
  rw [Int.pow_succ _ i]
  rcases ha with rfl|rfl <;> simp only [above, Int.reduceMul] <;> (repeat' split) <;> omega

end Rim.Near
