import SeamPhysical

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open Middle (high low)

namespace Run

def prefixBytes (R : Run) : Nat → Nat
  | 0 => R.input
  | i+1 => (R.frame i).H

def suffixBytes (R : Run) : Nat → Nat
  | 0 => mirror R.width R.input
  | i+1 => (R.frame i).L

variable {R T : Run}

theorem at_step (h : R.checked=true) (k : t≤R.length) (b : j<R.width) :
    high ten (O R.origin t) j=lane (R.prefixBytes t) j ∧
    low ten (O R.origin t) j=lane (R.suffixBytes t) j := by
  cases t with
  | zero => exact (sides (reduce h).1).2.2 j b
  | succ i => exact digits h k b

def agrees (R : Run) (t : Nat) (T : Run) (u n : Nat) :=
  R.prefixBytes t%P n == T.prefixBytes u%P n &&
  R.suffixBytes t%P n == T.suffixBytes u%P n

def shared (x y n : Nat) :=
  ∀ j, j<n → high ten x j=high ten y j ∧ low ten x j=low ten y j

theorem ends (a : R.checked=true) (b : T.checked=true) (l : t≤R.length) (k : u≤T.length)
    (g : n≤R.width) (f : n≤T.width) (e : agrees R t T u n=true) :
    shared (O R.origin t) (O T.origin u) n := by
  intro j h
  obtain ⟨v,w⟩ := at_step a l (Nat.lt_of_lt_of_le h g)
  obtain ⟨r,s⟩ := at_step b k (Nat.lt_of_lt_of_le h f)
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at e
  rw [v,w,r,s,←drop (R.prefixBytes t) h,←drop (R.suffixBytes t) h,
    e.1,e.2,drop _ h,drop _ h]
  exact ⟨rfl,rfl⟩

theorem observe {A : Nat → Nat} (h : R.checked=true) (l : t<R.length) (k : j<R.width)
    (e : (List.range R.length).all (fun i => R.seen i j (A i))=true) :
    atCut (O R.origin t) j (A t) :=
  identify h l k (List.all_eq_true.mp e _ (List.mem_range.mpr l))

end Run

end DecimalSeam.Bytes
