import IntersectionDifference

/-!
A width-by-width version of the intersection restriction. The left
half always has floor(d/2) digits. The two cuts can use different
sets of words, with the same lengths and the same number of bits.
-/
namespace Intersection
open Coded
variable {b : Nat} {hb : 1 < b}

def AtWidth (hb : 1 < b) (d lower : Nat) : Prop :=
  ∃ l r h m : Nat, l + r + 2*h*m = d ∧ l ≤ r ∧ r ≤ l+1 ∧ lower ≤ m ∧
    Restriction hb l r h ∧ Diagonal hb l r h

theorem AtWidth.states {d lower : Nat} (w : AtWidth hb d lower)
    {P : Nat → Prop} (which : P = Lychrel hb ∨ P = VanLandingham.Lychrel b)
    {n : Nat} (a : Machine b n) (ok : a.correctAt P d) : 2^lower ≤ n := by
  obtain ⟨l,r,h,m,eq,_,_,le,restriction,_⟩ := w
  subst d
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) le)
    (Intersection.states (m:=m) restriction which a ok)

def WidePlan (hb : 1 < b) (p : Plan b) (n k h : Nat) : Prop :=
  Sound hb p ∧ Independent p.input n (n+k) h ∧
    p.input.core.length = k ∧ p.first.core.length = k

instance (p : Plan b) (n k h : Nat) : Decidable (WidePlan hb p n k h) := by
  unfold WidePlan
  infer_instance

theorem WidePlan.width {j n k h d m lower : Nat} (power : b = 2^(j+1)) {p : Plan b}
    (ok : WidePlan hb p n k h) (eq : 2*n+k+2*h*m = d) (le : lower ≤ m) :
    AtWidth hb d lower := by
  obtain ⟨check,indep,u,v⟩ := ok
  refine ⟨n+k/2,n+k-k/2,h,m,?_,?_,?_,le,?_,?_⟩
  · omega
  · omega
  · omega
  · exact restrict hb power check indep (k/2) (by omega)
  · exact diagonal hb power check indep (k/2) (by omega) (by omega)

#print axioms Intersection.AtWidth.states
#print axioms Intersection.WidePlan.width
end Intersection
