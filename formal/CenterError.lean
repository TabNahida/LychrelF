import CenterBank

/-! Propagate the price and the main weight separately.
All estimates here are integer inequalities. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
variable {u v w : W} {x y z b n k i j : Nat} {a c : D}

def Valid := ∀ j : Joint, j.good → test j

theorem collection (verified : Valid) (ws : List W) :
    amountAt ws Joint.hit ≤ amountAt ws mainTerm + amountAt ws price ∧
    amountAt ws mainTerm ≤ amountAt ws Joint.hit + amountAt ws price ∧
    amountAt ws (evolve mainTerm)=4*amountAt ws mainTerm ∧
    2*amountAt ws (evolve price)≤7*amountAt ws price := by
  induction ws with
  | nil => simp [amountAt]
  | cons a l ih =>
    have u := verified (here a) (here_good a)
    unfold test at u
    simp only [amountAt,List.map_cons,List.sum_cons] at *
    omega

theorem progress (verified : Valid) (n : Nat) (h : 0<n) :
    atWidth (n+2) mainTerm=4*atWidth n mainTerm ∧
    2*atWidth (n+2) price ≤ 7*atWidth n price := by
  rw [propagate _ h,propagate _ h]
  exact (collection verified (levels n)).2.2

theorem initial :
    atWidth 1 mainTerm=24 ∧ atWidth 1 price=330 ∧
    atWidth 2 mainTerm=48 ∧ atWidth 2 price=848 := by decide +kernel

def errorLimit (b : Nat) := if b=1 then 330 else 848

theorem propagate_all (verified : Valid) (start : b=1 ∨ b=2) (k : Nat) :
    atWidth (b+2*k) mainTerm=12*2^(b+2*k) ∧
    2^k * atWidth (b+2*k) price ≤ errorLimit b * 7^k := by
  induction k with
  | zero =>
    have h := initial
    rcases start with rfl|rfl <;> simp [errorLimit,h]
  | succ k ih =>
    have e := progress verified (b+2*k) (by omega)
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_add 2 (b+2*k),Nat.pow_succ 2,Nat.pow_succ 7]
    constructor
    · rw [e.1,ih.1]; omega
    have z := Nat.mul_le_mul_left (2^k) e.2
    rw [←Nat.mul_assoc (2^k) 2,Nat.mul_left_comm (2^k) 7] at z
    exact Nat.le_trans z (by
      rw [Nat.mul_comm (7^k) 7,Nat.mul_left_comm (errorLimit b) 7]
      exact Nat.mul_le_mul_left _ ih.2)

def Tight (b k : Nat) :=
  let value := 2^k*common (b+2*k)
  let expected := 2^k*(12*2^(b+2*k))
  let err := errorLimit b * 7^k
  value≤expected+err ∧ expected≤value+err

theorem joint_bounds (verified : Valid) (start : b=1 ∨ b=2) (k : Nat) : Tight b k := by
  obtain ⟨t,p,u⟩ := collection verified (levels (b+2*k))
  obtain ⟨main,limit⟩ := propagate_all verified start k
  change atWidth _ _ ≤ atWidth _ _ + atWidth _ _ at t p
  have a := Nat.mul_le_mul_left (2^k) t
  have c := Nat.mul_le_mul_left (2^k) p
  rw [main,Nat.mul_add] at a c
  unfold Tight
  dsimp only
  rw [common_hit]
  omega

#print axioms joint_bounds
end DecimalObstruction
