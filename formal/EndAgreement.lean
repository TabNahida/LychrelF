import RunCertificate

/-! End-agreement certificates at arbitrary radix and a chosen bound on digit count. -/
namespace EndAgreement
open Coded RunCertificate
variable {b : Nat}

def Agree (hb : 1 < b) (w x y : Nat) : Prop :=
  ∃ a c m n : Word b, w ≤ a.length ∧ a.length = c.length ∧
    (digits hb x).reverse = a ++ m ++ c ∧ (digits hb y).reverse = a ++ n ++ c

def march (b d x : Nat) : List Nat → Option Nat
  | [] => some x
  | n::ns =>
    if 0 < n ∧ n ≤ 2^d ∧ b^(n-1) ≤ x ∧ x < b^n then
      march b d (x+fixedReverse b d n x) ns
    else none

theorem sound (hb : 1 < b) {d x y : Nat} {ns : List Nat} (e : march b d x ns = some y) :
    Ordinary.orbit b x ns.length = y := by
  rw [Ordinary.orbit_eq hb]
  induction ns generalizing x with
  | nil => simpa [march,iterate] using e
  | cons n ns ih =>
    rw [march] at e
    split at e
    · rename_i h
      obtain ⟨z,l,v⟩ := EndpointGrowth.fixed_width hb n x h.2.2.2
      have lead := leading hb z (by omega) (by rw [l,v]; exact h.2.2.1)
      have eq := (correct hb _ lead).2
      have rev := fixed_correct hb h.2.1 z l
      rw [v] at eq rev
      rw [List.length_cons,iterate,add,eq,← rev]
      exact ih e
    · contradiction

theorem common (hb : 1 < b) {x y a c u v w m n : Nat}
    (wa : 0 < w ∧ b^(w-1) ≤ a ∧ a < b^w ∧ c < b^w)
    (inside : u < b^m ∧ v < b^n)
    (initial : (a*b^m+u)*b^w+c = x)
    (final : (a*b^n+v)*b^w+c = y) :
    Agree hb w x y := by
  obtain ⟨A,lA,vA⟩ := EndpointGrowth.fixed_width hb w a wa.2.2.1
  obtain ⟨B,lB,vB⟩ := EndpointGrowth.fixed_width hb w c wa.2.2.2
  obtain ⟨U,lU,vU⟩ := EndpointGrowth.fixed_width hb m u inside.1
  obtain ⟨V,lV,vV⟩ := EndpointGrowth.fixed_width hb n v inside.2
  have lead := leading hb A (by rw [lA]; exact wa.1) (by rw [lA,vA]; exact wa.2.1)
  have i := (correct hb _ (lead_append _ B (lead_append _ U lead))).2
  have j := (correct hb _ (lead_append _ B (lead_append _ V lead))).2
  rw [value_append,value_append,lB,vB,lU,vU,vA,initial] at i
  rw [value_append,value_append,lB,vB,lV,vV,vA,final] at j
  exact ⟨A,B,U,V,by omega,by omega,by rw [i,List.reverse_reverse],by rw [j,List.reverse_reverse]⟩

end EndAgreement
