import TripleList
import ParentBands

/-! Four and only four middles among the 3,946 admit a parent. -/
namespace ParentIndices
open CenterParents TripleKeys CenterTransfer
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def four : List Nat := [12188121,37111173,37388373,39633693]

def bridges : List Profile :=
  [(10,11,10,17),(12,16,10,10),(12,16,12,17),(12,18,15,12)]

def starters := bridges.flatMap classOf

def remaining := numbers.filter (fun u => !(four.contains u))

theorem tests : numbers.all (fun u => possible 8 (99999999+u) == four.contains u) := by
  decide +kernel

theorem sharp (u : Nat) (hu : u ∈ numbers) :
    possible 8 (99999999+u) = true ↔ u ∈ four := by
  have t := List.all_eq_true.mp tests u hu
  simp at t
  rw [t,decide_eq_true_eq]

theorem in_numbers (u : Nat) (hu : u ∈ four) : u ∈ numbers := by
  rw [specification]
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl <;> decide +kernel

theorem left_count : remaining.length=3942 := by decide +kernel

theorem left_distinct : remaining.Nodup := List.Pairwise.filter _ distinct

theorem starter_count : starters.length=3487 := by
  simp only [starters,List.length_flatMap,classOf,count]
  decide +kernel

theorem starter_distinct : starters.Nodup := by
  have sep : bridges.Pairwise (fun p q => total p ≠ total q) := by decide +kernel
  apply List.pairwise_flatMap.mpr
  refine ⟨fun p _ => (builtClass p).1, List.Pairwise.imp_of_mem ?_ sep⟩
  intro p q _ _ h x hx y hy eq
  exact h (((builtClass p).2 x hx).2.symm.trans
    ((congrArg (key 10 4 8) eq).trans ((builtClass q).2 y hy).2))

theorem entrance (v : Nat) (h : v ∈ starters) :
    v < 10^8 ∧ ∃ u ∈ four, key 10 4 8 v=99999999+u := by
  obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨sm,k⟩ := (builtClass p).2 _ hv
  refine ⟨sm,?_⟩
  rw [k]
  simp only [bridges,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;>
    first | exact ⟨12188121,by decide,by decide⟩
          | exact ⟨37111173,by decide,by decide⟩
          | exact ⟨37388373,by decide,by decide⟩
          | exact ⟨39633693,by decide,by decide⟩

end ParentIndices
