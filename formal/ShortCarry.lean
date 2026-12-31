import PulseWord
import LookTriple
import GaugeOrbit

namespace DecimalRead.ShortPeriod
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalDelay (seen block add out locked)

/-- The complementary obstruction to DecimalDelay.noReturn.
A resulting carry of zero would force nines at every deeper pair. -/
theorem mustReturn (hx : 0 < x) (d : G x = 1)
    (a : upper ten x j = 0) (b : lower ten x j = 1)
    (h : high ten (T x) j = 9) : upper ten (T x) j = 1 := by
  apply Classical.byContradiction
  intro bad
  have chain (k : Nat) :
      upper ten x (j+k) = 0 ∧ lower ten x (j+k) = 1 ∧
      high ten (T x) (j+k) = 9 ∧ upper ten (T x) (j+k) = 0 := by
    induction k with
    | zero =>
      have u := hiBound (T x) j
      exact ⟨a,b,h,show upper ten (T x) j = 0 by omega⟩
    | succ k ih =>
      have y := highEq x (j+k) hx
      have z := highEq (T x) (j+k) (pos hx)
      have l := lowEq x (j+k)
      have u := hiBound x (j+k+1)
      have v := hiBound (T x) (j+k+1)
      unfold G at d
      unfold pair at z
      rw [d,ih.1] at y
      rw [ih.2.1] at l
      rw [ih.2.2.1,ih.2.2.2] at z
      rw [Nat.add_succ,Nat.succ_eq_add_one]
      have lo : low ten (T x) (j+k) = 0 := by omega
      unfold T at lo
      have q : pair ten x (j+k) = 9 := by omega
      rw [q] at y l
      have a1 : upper ten x (j+k+1)=0 := by omega
      have a2 : upper ten (T x) (j+k+1)=0 := by omega
      rw [a1] at y
      exact ⟨a1, l.1, y.2, a2⟩
  have u := chain (W (T x))
  have v := Guard.Budget.zeros (T x) (j+W (T x)) (Nat.le_add_left _ _)
  omega

def forced (q : List Nat) (bit : Nat) : Bool :=
  let r := add q 0 bit
  r.top == 1 && bit == 0 && r.bottom == 1 && r.full.getLast? == some 9

theorem soundForced (hx : 0<x) (k : Nat)
    (h : forced (seen x k) (upper ten x k) = true) :
    upper ten (T x) k = 1 := by
  have c := DecimalDelay.columns hx 0 k
  rw [Nat.zero_add, show lower ten x 0 = 0 from rfl] at c
  simp only [forced, Bool.and_eq_true, beq_iff_eq, DecimalDelay.full hx] at h
  simp only [seen,c] at h
  obtain ⟨⟨⟨a,b⟩,d⟩,z⟩ := h
  apply mustReturn hx a b d
  rw [a,DecimalDelay.extend,List.getLast?_concat,Nat.zero_add] at z
  exact Option.some.inj z

end DecimalRead.ShortPeriod
