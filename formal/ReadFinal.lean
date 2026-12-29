import ReadWitness
import ReadCases

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

theorem total (a : q≤18) : beginAt q=true := by
  by_cases h0 : q=0
  · rw [h0];exact impossible0
  by_cases h1 : q=1
  · rw [h1];exact impossible1
  by_cases h2 : q=2
  · rw [h2];exact impossible2
  by_cases h3 : q=3
  · rw [h3];exact impossible3
  by_cases h4 : q=4
  · rw [h4];exact impossible4
  by_cases h5 : q=5
  · rw [h5];exact impossible5
  by_cases h6 : q=6
  · rw [h6];exact impossible6
  by_cases h7 : q=7
  · rw [h7];exact impossible7
  by_cases h8 : q=8
  · rw [h8];exact impossible8
  by_cases h9 : q=9
  · rw [h9];exact impossible9
  by_cases h10 : q=10
  · rw [h10];exact impossible10
  by_cases h11 : q=11
  · rw [h11];exact impossible11
  by_cases h12 : q=12
  · rw [h12];exact impossible12
  by_cases h13 : q=13
  · rw [h13];exact impossible13
  by_cases h14 : q=14
  · rw [h14];exact impossible14
  by_cases h15 : q=15
  · rw [h15];exact impossible15
  by_cases h16 : q=16
  · rw [h16];exact impossible16
  by_cases h17 : q=17
  · rw [h17];exact impossible17
  rw [show q=18 by omega]
  exact impossible18

/-- Seventeen observations suffice at any two cuts. There is no input width bound.
    The last observed sum is required to be different from nine at both cuts. -/
theorem seventeen_all (p : 0<x) (u : 0<y)
    (e : Agree x j y k 17) (f : Q (O x 16) j≠9) (g : Q (O y 16) k≠9) :
    Q x j=Q y k := by
  rcases Nat.lt_trichotomy (Q x j) (Q y k) with a|a|a
  · exact (leading_test_all p u e a f g (total (pair_bound _ _))).elim
  · exact a
  exact (leading_test_all u p e.symm a g f (total (pair_bound _ _))).elim

theorem seventeen (p : 0<x) (u : 0<y) (_w : j+2≤W x) (_v : k+2≤W y)
    (e : Agree x j y k 17) (f : Q (O x 16) j≠9) (g : Q (O y 16) k≠9) :
    Q x j=Q y k :=
  seventeen_all p u e f g

end DecimalSeventeen
