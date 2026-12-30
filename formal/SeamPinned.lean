import SeamJoin
import SeamPhysical

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

set_option exponentiation.threshold 1100000

open Coded (Word)

def paired (n a b : Nat) := a%P n+P n*mirror n b

theorem pair_word {a b : Nat} (h : n≤capacity) :
    word (2*n) (paired n a b) = word n a ++ (word n b).reverse := by
  apply List.ext_getElem
  · simp only [len,List.length_append,List.length_reverse];omega
  intro i s t
  have e : i<2*n := by rwa [len] at s
  apply Fin.ext
  by_cases u : i<n
  · rw [List.getElem_append_left (by rw [len];omega)]
    simp only [word,List.getElem_map,List.getElem_range]
    rw [←drop _ u,paired,Nat.add_mul_mod_self_left,Nat.mod_mod,drop _ u]
  rw [List.getElem_append_right (by rw [len];omega),List.getElem_reverse]
  simp only [word,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
  rw [show lane (paired n a b) i=lane (paired n a b) (n+(i-n)) by rw [Nat.add_sub_of_le (by omega)],
    ←slide,paired,Nat.add_mul_div_left _ _ (show 0<P n from Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (Nat.mod_lt a (show 0<P n from Nat.pow_pos (by decide))),Nat.zero_add,
    reversal b (by omega : i-n<n) h]

/-- The very same initial integer used by the infinite finite-width histories. -/
def pinned : Run :=
  ⟨110298,paired (depth+6) heads tails,32,fun i => radix (code i)⟩

theorem same_start : pinned.origin=value :=
  congrArg Coded.value (pair_word (a:=heads) (b:=tails) (by decide : depth+6≤capacity))

def change (i : Nat) := if i<31 then code i else 2

theorem tested : pinned.checked=true ∧
    (List.range 32).all (fun i => pinned.seen i depth (change i))=true := by
  decide +kernel

theorem departure : DecimalSeam.copies value depth 0 31 ∧
    atCut (O value 31) depth 2 ∧ ¬DecimalSeam.copies value depth 0 32 := by
  have h (t : Nat) (e : t<32) : atCut (O pinned.origin t) depth (change t) :=
    Run.identify tested.1 e (by decide) (List.all_eq_true.mp tested.2 t (List.mem_range.mpr e))
  rw [←same_start]
  have u : atCut (O pinned.origin 31) depth 2 := h 31 (by decide)
  refine ⟨?_,u,?_⟩
  · intro t e
    simpa only [Nat.zero_add,change,e,ite_true] using h t (by omega)
  intro b
  have a := u.2.symm.trans (b 31 (by decide)).2
  exact (by decide : gate 2≠gate (code (0+31))) a

end DecimalSeam.Bytes
