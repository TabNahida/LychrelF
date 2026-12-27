import BinaryMass
import BinaryStrands

/-! Sharp binary two-width bounds, attained inside the strict Lychrel set. -/
namespace BinaryPeak
open Coded Ordinary RunCertificate PalEntrance PowerBases RadixShift TwoWidths ImagePairs BinaryOverlap
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem firstOdd : both hb 17 8 16 0b10100111010001001 := by
  have hit : route 2 5 ((a 2).num 2 9) [17,18,19,20,20,21,21,22,22,23,23,24,24]
       0b10100111010001001 = true := by decide +kernel
  have w : sized 2 5 17 0b10100111010001001 = true := by decide +kernel
  exact oddCount 2 _ (sized_ok hb w).2.1 (by decide +kernel)
    (route_ok hb hit (family (r:=0) rfl 9)).2

def entry : Row := ⟨2,1,17,5,3,0,35105,1,1⟩
def after : List Row :=
  [⟨2,1,18,5,2,1,234052,0,0⟩,⟨2,1,18,5,3,0,7019,1,1⟩,
   ⟨2,1,19,5,2,1,489164,0,0⟩]

theorem fromProfile {d n y : Nat} (m : Word 2) (q : List Nat)
    (test : m.length ≤ 1 ∧ 0 < count 2 q 1 ∧ oddSum q = true ∧
      span m q = d ∧ count 2 q 1 = n ∧ image m q = y)
    (safe : Lychrel hb y) : fiberAt hb d n y := by
  obtain ⟨small,p,o,rfl,rfl,rfl⟩ := test
  exact fiber hb small q p o safe

theorem firstEven : both hb 18 8 16 0b101010000110001001 := by
  have link : chain 2 1 entry entry after = true := by decide +kernel
  have loop : Lychrel hb 0b110100010010010000101 := RunCertificate.checked hb link 0
  have path : route 2 5 0b110100010010010000101 [18,19,20,21]
      0b101010000110001001 = true := by decide +kernel
  have safe := (route_ok hb path loop).2
  have w : sized 2 5 18 0b101010000110001001 = true := by decide +kernel
  apply cover (sized_ok hb w).2.1 safe
  · exact fromProfile [] [1,0,0,1,2,1,1,2,0] (by decide +kernel) safe
  · exact fromProfile [⟨0, by decide⟩] [1,2,1,2,1,1,1,2] (by decide +kernel) safe

theorem peakOdd (k : Nat) (ok : 3 ≤ k) :
    ∃ y, both hb (11+2*k) (2^k) (2^(k+1)) y := by
  by_cases h : k = 3
  · subst k
    exact ⟨_,firstOdd⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
  rw [show 11+2*(j+4) = 13+2*(j+3) by omega]
  exact ⟨_,oddCount (j+3) _ (oddForm j).1 (oddForm j).2 (oddSafe j)⟩

theorem peakEven (k : Nat) (ok : 3 ≤ k) :
    ∃ y, both hb (12+2*k) (2^k) (2^(k+1)) y := by
  by_cases h : k = 3
  · subst k
    exact ⟨_,firstEven⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
  rw [show 12+2*(j+4) = 14+2*(j+3) by omega]
  exact ⟨_,evenCount (j+3) _ (evenForm j).1 (evenForm j).2 (evenSafe j)⟩

theorem attained {d : Nat} (wide : 17 ≤ d) :
    ∃ y, both hb d (2^((d-11)/2)) (2^((d-11)/2+1)) y := by
  generalize h : (d-11)/2 = k
  have a : 3 ≤ k := by omega
  rcases (show d = 11+2*k ∨ d = 12+2*k by omega) with rfl|rfl
  · exact peakOdd k a
  · exact peakEven k a

theorem optimal {d : Nat} (wide : 17 ≤ d) :
    ∃ y A B, both hb d A B y ∧
      ∀ x a b, manyAt d x a → manyAt (d-1) x b →
        a*b ≤ A*B ∧ min a b ≤ min A B := by
  obtain ⟨y,h⟩ := attained wide
  refine ⟨_,_,_,h,?_⟩
  intro x a b u v
  have bound := combined wide u v
  rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)),← Nat.pow_add,
    show (d-11)/2+((d-11)/2+1) = 2*((d-11)/2)+1 by omega]
  exact bound

#print axioms combined
#print axioms attained
#print axioms optimal
end BinaryPeak
