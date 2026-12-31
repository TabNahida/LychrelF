import SpatialMove

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

theorem at_multiple (h : Period hb x p)
    (eq : width hb x=k*p) (g : upper hb x 0=1) :
    lower hb x p=1 := by
  by_cases q : lower hb x p=1
  · exact q
  have u (i : Nat) (hi : i*p≤width hb x) : lower hb x (i*p)=0 := by
    induction i with
    | zero => rw [Nat.zero_mul];rfl
    | succ j ih =>
      rw [Nat.succ_mul] at hi ⊢
      rcases carries hb h hi with a|a
      · exact a.trans (ih (by omega))
      exact False.elim (q a.1)
  have e : upper hb x 0=lower hb x (width hb x) := by simp [upper,lower]
  have f := u k (by omega)
  rw [←eq] at f
  omega

/-- A whole number of copies cannot keep its sum period on growing
by one digit. This lemma only needs base two. -/
theorem no_cross (h : Period hb x p) (k : Period hb (next b x) p)
    (div : p ∣ width hb x) (fit : p<width hb x) : upper hb x 0=0 := by
  have pos := Middle.positive hb (n:=x) (by omega)
  rcases Middle.bit hb (n:=x) (j:=0) with z|g
  · exact z
  obtain ⟨u,eq⟩ := div
  rw [Nat.mul_comm] at eq
  have c := at_multiple hb h eq g
  have l := (Middle.grows hb x pos).1
  have a := h.2 0 (by omega)
  have w := k.2 0 (by omega)
  rw [Nat.zero_add] at a w
  have p0 := h.1
  have r : pair hb x (p-1)=pair hb x 0 := by
    have first := mirror hb x (i:=0) (by omega)
    rw [Nat.sub_zero] at first
    have t : 0<u := by by_cases j : u=0; simp [j] at eq; omega; omega
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    rw [Nat.succ_mul] at eq
    rw [←Period.multiple hb h v (i:=p-1) (by omega),
        show p-1+v*p=width hb x-1 by omega]
    exact first
  have f := Middle.high_column hb x 0 (by omega)
  have u0 := bitH hb x (0+1)
  rw [g,Nat.mul_one] at f
  by_cases s : pair hb x 0=b-1
  · have ex : high hb (next b x) p < b := Middle.small hb _ _
    rw [first hb s g,pair,second_digit hb h fit c s] at w
    omega
  have big : b ≤ pair hb x 0 := by omega
  have near := Guard.explode hb (n:=x) fit (by omega)
  have left := Guard.explode hb (n:=x) (j:=p-1) (by omega) (by omega)
  have d := Middle.high_column hb x (p-1) (by omega)
  rw [g,Nat.sub_add_cancel p0,r,near,left,Nat.mul_one] at d
  have q := Middle.low_column hb x p
  have bq : low hb (next b x) p < b := Middle.small hb _ _
  have a0 := Middle.low_column hb x 0
  have z : lower hb x 0=0 := rfl
  have b0 : low hb (next b x) 0 < b := Middle.small hb _ _
  rw [a,c] at q
  rw [z] at a0
  rw [pair,pair,(Middle.grows hb x pos).2 g] at w
  rcases Middle.either hb (n:=x) (j:=p+1) with i|i <;>
    rcases Middle.either hb (n:=x) (j:=0+1) with j|j <;>
    rw [i] at q <;> rw [j] at a0 <;> simp only [Nat.mul_zero,Nat.mul_one] at q a0 <;> omega

end Spatial
