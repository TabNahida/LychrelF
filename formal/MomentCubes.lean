import MomentArrivals

/-! All estimates use natural numbers. A cubic Young inequality avoids any division by the size of an empty class. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

theorem young (a b : Nat) : 3*a^2*b≤2*a^3+b^3 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 2*a^3+(a+d)^3=3*a^2*(a+d)+d^2*(3*a+d) := by grind
    rw [e];exact Nat.le_add_right _ _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : 2*(b+d)^3+b^3=3*(b+d)^2*b+d^2*(3*b+2*d) := by grind
  rw [e];exact Nat.le_add_right _ _

theorem two (a b : Nat) : (a+b)^3≤4*(a^3+b^3) := by
  have k := Nat.add_le_add (young a b) (young b a)
  have e : (a+b)^3=3*a^2*b+3*b^2*a+a^3+b^3 := by grind
  rw [e]
  omega

theorem joint (q n : Nat) :
    add (profiles n) (fun qs => bill qs * estimate q qs^3) ≤ charge^n * 404 := by
  let f := paths flat
  let g := paths slide
  let i := code (headFlat q)
  let j := index (headSlide q)
  have step (l : List Nat) : bill l * estimate q l^3 ≤
      4*(bill l * f l i^3 + bill l * g l j^3) := by
    refine Nat.le_trans (Nat.mul_le_mul_left (bill l) (two (f l i) (g l j))) ?_
    rw [Nat.mul_left_comm,Nat.mul_add (bill l)]
    exact Nat.le_refl _
  refine Nat.le_trans (add_le (fun l _ => step l)) ?_
  rw [left,add_sum]
  have h := Nat.add_le_add (bound_flat (headFlat q) n) (bound_slide (headSlide q) n)
  change add _ (fun qs => bill qs * f qs i^3) + add _ (fun qs => bill qs * g qs j^3) ≤ _ at h
  omega

def linear (D S E V : Nat) :=
  ∀ A B : Nat, D*(3*A^2*B)*E ≤ D*(2*A^3)*S+B^3*V

theorem tangent {D S E V : Nat} (h : D*E^3 ≤ S^2*V) (small : E≤S) : linear D S E V := by
  intro A B
  by_cases z : S=0
  · rw [show E=0 by omega,Nat.mul_zero];exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<S by omega) (n:=2))
  have a := Nat.mul_le_mul_left D (young (A*S) (B*E))
  have b := Nat.mul_le_mul_left (B^3) h
  have t := Nat.le_trans a (show D*(2*(A*S)^3+(B*E)^3)≤
      D*(2*(A*S)^3)+B^3*(S^2*V) by
    rw [Nat.mul_add,Nat.mul_pow B E,Nat.mul_left_comm D (B^3)]
    exact Nat.add_le_add_left b _)
  have e : S^2 * (D*(3*A^2*B)*E)=D*(3*(A*S)^2*(B*E)) := by grind
  have f : S^2 * (D*(2*A^3)*S+B^3*V)=D*(2*(A*S)^3)+B^3*(S^2*V) := by grind
  rw [e,f]
  exact t

theorem recover {D S E V : Nat} (h : linear D S E V) (small : E≤S) :
    D*E^3 ≤ S^2*V := by
  by_cases z : S=0
  · rw [show E=0 by omega];simp
  have k := h E S
  have e : D*(3*E^2*S)*E = D*(2*E^3)*S+S*(D*E^3) := by grind
  have f : S^3*V=S*(S^2*V) := by grind
  rw [e,f] at k
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left k) (by omega)


theorem total {α : Type} (ls : List α) (D : Nat) (s e v : α → Nat)
    (h : ∀ i∈ls, linear D (s i) (e i) (v i)) :
    linear D (add ls s) (add ls e) (add ls v) := by
  intro A B
  rw [←left,←left ls s,←left ls v,←add_sum]
  exact add_le fun i a => h i a A B

theorem increase {D S E V U : Nat} (h : linear D S E V) (l : V≤U) : linear D S E U :=
  fun A B => Nat.le_trans (h A B) (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ l))

#print axioms joint
#print axioms tangent
#print axioms recover
end DecimalMoment
