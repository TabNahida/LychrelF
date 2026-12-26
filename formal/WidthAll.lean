import WidthPowers
import WidthBase2
import WidthBase3
import WidthBase4
import WidthBase6
import WidthBase8
import WidthBase9
import WidthBase11
import SetBase13

/-!
A single lower bound, valid at each width from 153 on, independent
of the power-of-two exponent and of the choice of starting convention.
-/
namespace Intersection
variable {b : Nat} {hb : 1 < b}

theorem AtWidth.weaken {d m k : Nat} (ok : AtWidth hb d m) (le : k ≤ m) :
    AtWidth hb d k := by
  obtain ⟨l,r,h,n,e,c,t,x,y⟩ := ok
  exact ⟨l,r,h,n,e,c,t,Nat.le_trans le x,y⟩

theorem powerWidths {j : Nat} (pow : b = 2^(j+1)) (d : Nat) (hd : 73 ≤ d) :
    AtWidth hb d ((d-73)/32) := by
  cases j with
  | zero =>
    subst b
    exact (WidthBase2.widths d (by omega)).weaken (by omega)
  | succ j =>
    cases j with
    | zero =>
      subst b
      exact (WidthBase4.widths d (by omega)).weaken (by omega)
    | succ j =>
      cases j with
      | zero =>
        subst b
        exact (WidthBase8.widths d (by omega)).weaken (by omega)
      | succ j =>
        have e : b = 16 * 2^j := by rw [pow,Nat.pow_add _ j 4,Nat.mul_comm]
        clear pow
        subst b
        exact (WidthPowers.widths (j:=j) hb rfl d hd).weaken (by omega)

def Supported (b : Nat) :=
  (∃ j : Nat, b = 2^(j+1)) ∨ b = 3 ∨ b = 6 ∨ b = 9 ∨ b = 11 ∨ b = 13

theorem allWidths (hb : 1 < b) (ok : Supported b) (d : Nat) (hd : 153 ≤ d) :
    AtWidth hb d ((d-153)/32) := by
  rcases ok with ⟨j,p⟩ | rfl | rfl | rfl | rfl | rfl
  · exact (powerWidths (hb:=hb) p d (by omega)).weaken (by omega)
  · exact (WidthBase3.widths d (by omega)).weaken (by omega)
  · exact (WidthBase6.widths d (by omega)).weaken (by omega)
  · exact (WidthBase9.widths d (by omega)).weaken (by omega)
  · exact (WidthBase11.widths d (by omega)).weaken (by omega)
  · obtain ⟨l,r,m,e,c,t,x,y⟩ := SetBase13.widths d (by omega)
    exact ⟨l,r,6,m,e,c,t,by omega,y⟩

theorem allStates (hb : 1 < b) (ok : Supported b) (d : Nat) (hd : 153 ≤ d)
    {P : Nat → Prop} (which : P = Coded.Lychrel hb ∨ P = VanLandingham.Lychrel b)
    {n : Nat} (a : Machine b n) (correct : a.correctAt P d) : 2^((d-153)/32) ≤ n :=
  (allWidths hb ok d hd).states which a correct

#print axioms Intersection.powerWidths
#print axioms Intersection.allWidths
#print axioms Intersection.allStates
end Intersection
