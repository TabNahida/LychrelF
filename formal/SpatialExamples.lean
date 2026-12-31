import SpatialWhole

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

open Guard.Budget (ten)
open DecimalRead (O W each extract)

def test (x p : Nat) :=
  0<p && each (width hb x-p) (fun i => pair hb x (i+p) == pair hb x i)

theorem unpack (a : test hb x p = true) : Period hb x p := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at a
  refine ⟨a.1,?_⟩
  intro i hi
  have s := extract a.2 (show i<width hb x-p by omega)
  exact eq_of_beq s

theorem sharp :
    Period ten 1598 3 ∧ Period ten (next 10 1598) 2 ∧
    width ten (next 10 1598)=3+2 ∧ ¬Period ten (next 10 1598) 3 := by
  refine ⟨unpack ten (by decide +kernel),unpack ten (by decide +kernel),by decide +kernel,?_⟩
  intro h
  exact (by decide +kernel : pair ten (next 10 1598) (0+3) ≠ pair ten (next 10 1598) 0)
    (h.2 _ (by decide +kernel))

theorem binary_exception :
    let two : 1<2 := by decide
    Period two 4924 5 ∧ Period two (next 2 4924) 6 ∧
      5+6<width two (next 2 4924) ∧ ¬Period two (next 2 4924) 5 := by
  let two : 1<2 := by decide
  refine ⟨unpack two (by decide +kernel),unpack two (by decide +kernel),by decide +kernel,?_⟩
  intro h
  exact (by decide +kernel : pair two (next 2 4924) (0+5) ≠ pair two (next 2 4924) 0)
    (h.2 _ (by decide +kernel))

def sharesAt (x y : Nat) :=
  each (W x) (fun j => pair ten y j == pair ten x j)

theorem for_three : Follows ten 1 11 3 ∧ ¬Shares ten (O 1 4) (O 11 4) := by
  have u : each 4 (fun i => sharesAt (O 1 i) (O 11 i)) = true := by decide +kernel
  constructor
  · intro i hi j hj
    have v := extract u (show i<4 by omega)
    unfold sharesAt at v
    have t := extract v (show j<W (O 1 i) from hj)
    exact eq_of_beq t
  intro bad
  exact (by decide +kernel : pair ten (O 11 4) 1 ≠ pair ten (O 1 4) 1) (bad _ (by decide +kernel))

theorem overlap : Follows ten 9009 9009009 3 ∧
    W (O 9009 3)=6 ∧ ¬Shares ten (O 9009 4) (O 9009009 4) := by
  have u : each 4 (fun i => sharesAt (O 9009 i) (O 9009009 i)) = true := by decide +kernel
  refine ⟨?_,by decide +kernel,?_⟩
  · intro i hi j hj
    have v := extract u (show i<4 by omega)
    unfold sharesAt at v
    have t := extract v (show j<W (O 9009 i) from hj)
    exact eq_of_beq t
  intro bad
  exact (by decide +kernel : pair ten (O 9009009 4) 5 ≠ pair ten (O 9009 4) 5)
    (bad _ (by decide +kernel))

end Spatial
