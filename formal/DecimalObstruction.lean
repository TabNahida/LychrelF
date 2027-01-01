import CenterError
import CenterLow
import CenterHigh
import CenterRadius

/-! Two alignments at the centre, including a certified leading term
for the overlap and the least length that excludes all predecessors. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
variable {u v w : W} {x y z b n k i j : Nat} {a c : D}

theorem certified : Valid := by
  apply price_bound
  intro a ha
  have split : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9

theorem overlap_bound (start : b=1 ∨ b=2) (k : Nat) : Tight b k :=
  joint_bounds certified start k

theorem obstruction_count (start : b=1 ∨ b=2) (k : Nat) :
    ∃ ws : List W, ws.Nodup ∧ (∀ v, v∈ws ↔ v.length=b+2*k ∧ Blocks v) ∧
      ws.length+supportSize (b+2*k)+10*supportSize (b+2*k-1) =
      10^(b+2*k)+common (b+2*k) ∧ Tight b k := by
  obtain ⟨a,t⟩ := exact_list (b+2*k)
  have e := identity (b+2*k-1)
  rw [show b+2*k-1+1=b+2*k by omega] at e
  exact ⟨_,a,t,e,overlap_bound start k⟩

#print axioms obstruction_count
#print axioms tight
#print axioms three
end DecimalObstruction
