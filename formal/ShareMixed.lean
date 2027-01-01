import ShareMaximum

/-! With two possible widths, the larger family misses the
dyadic threshold strictly. The other family has at least eight
choices of the first pair and can only have equally long parents. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

theorem strict_convert (a b k : Nat) (h : 2^a*3^b<2^k) :
    2^b*fib (a+2)≤2*fib k := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    match b with
    | 0 =>
      simp at h ⊢
      have e : a<k := by
        apply Classical.byContradiction
        intro bad
        exact (Nat.not_le_of_lt h) (Nat.pow_le_pow_right (by decide) (by omega))
      have g := monotone (show a+1≤k by omega)
      have m := monotone (show a≤k by omega)
      rw [fibStep]
      omega
    | 1 =>
      have e : a+2≤k := by
        apply Classical.byContradiction
        intro bad
        have g := Nat.pow_le_pow_right (n:=2) (by decide) (show k≤a+1 by omega)
        rw [Nat.pow_succ] at g
        have p : 0<2^a := Nat.pow_pos (by decide)
        omega
      exact Nat.mul_le_mul_left 2 (monotone e)
    | b+2 =>
      have t : 2^(a+3)*3^b<2^k := by
        rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (2^3)]
        rw [Nat.pow_add] at h
        exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide : 2^3≤3^2))) h
      have d := ih b (by omega) (a+3) t
      rw [Nat.pow_add,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left (2^b) (four a)) d

theorem strict_size (v : W) (pos : 0<q) (g : legal (q::qs))
    (h : (family q qs v).length<2^k) :
    (nonroots q qs v).length≤2*fib k :=
  Nat.le_trans (exception_bound _ _ _ g)
    (strict_convert _ _ k (Nat.lt_of_le_of_lt (family_lower v pos g) h))

theorem eleven (v : W) (g : legal (11::qs)) (h : (family 11 qs v).length≤2^k) :
    3≤k ∧ (nonroots 11 qs v).length≤fib (k-1) := by
  have r : (firstPairs 11).length=8 := by decide +kernel
  have d := product_lower (split_valid g).2
  have small : 3^large qs≤DecimalMiddle.ways qs :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) d
  rw [family_size,r] at h
  have lo : 3≤k := by
    have wide : 0<3^large qs := Nat.pow_pos (by decide)
    by_cases a : k≤2
    · have u := Nat.pow_le_pow_right (n:=2) (by decide) a
      omega
    omega
  have div : 3^large qs≤2^(k-3) := by
    have e : 2^k=8*2^(k-3) := by
      calc
        _ = 2^(3+(k-3)) := by rw [Nat.add_sub_of_le lo]
        _ = _ := Nat.pow_add _ _ _
    rw [e] at h
    omega
  have cap := convert 0 (large qs) (k-3) (by simpa using div)
  rw [show fib (0+2)=1 from rfl,Nat.mul_one,show k-3+2=k-1 by omega] at cap
  have a : (nonroots 11 qs v).length ≤
      ((family 11 qs v).filter (same 11)).length+(short 11 qs v).length :=
    addition _ _ _
  have b : (short 11 qs v).length≤0 := short_bound 11 qs v
  have c : ((family 11 qs v).filter (same 11)).length≤2^large qs := simple 11 qs v g
  exact ⟨lo,by omega⟩

theorem two_sizes {other : List Nat} (a : legal (q::qs)) (b : legal (11::other))
    (positive : 0<q) (h : (family q qs v).length+(family 11 other w).length≤2^k) :
    (nonroots q qs v).length+(nonroots 11 other w).length≤fib (k+2) := by
  obtain ⟨lo,small⟩ := eleven (qs:=other) (k:=k) w b (by omega)
  have pos := family_lower w (by decide : 0<11) b
  have large : 0<2^twos 11 other*3^many 11 other :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have strict := strict_size (k:=k) v positive a (by omega)
  have e := fibStep (k-1)
  rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at e
  rw [fibStep]
  omega

#print axioms two_sizes
end DecimalShare
