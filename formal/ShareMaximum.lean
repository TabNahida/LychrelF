import ShareSharp

/-! A cardinality bound for every family with at most 2^k
distinct splits. Pairing larger choices removes the real logarithm. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

theorem four (k : Nat) : 4*fib (k+2)≤fib (k+2+3) := by
  have h := increasing k
  have e := fibStep k
  have i : fib (k+3)=fib (k+1)+fib (k+2) := fibStep _
  have j : fib (k+4)=fib (k+2)+fib (k+3) := fibStep _
  have l : fib (k+2+3)=fib (k+3)+fib (k+4) := fibStep _
  omega

theorem convert (a b k : Nat) (h : 2^a*3^b≤2^k) :
    2^b*fib (a+2)≤fib (k+2) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    match b with
    | 0 =>
      simp at h ⊢
      have e : a≤k := by
        apply Classical.byContradiction
        intro bad
        exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : k<a))) h
      exact monotone (by omega)
    | 1 =>
      have e : a+2≤k := by
        apply Classical.byContradiction
        intro bad
        have g := Nat.pow_le_pow_right (n:=2) (by decide) (show k≤a+1 by omega)
        rw [Nat.pow_succ] at g
        have p : 0<2^a := Nat.pow_pos (by decide)
        omega
      have m := monotone (show a+4≤k+2 by omega)
      have i := increasing (a+2)
      have z : fib (a+4)=fib (a+2)+fib (a+2+1) := fibStep _
      omega
    | b+2 =>
      have t : 2^(a+3)*3^b≤2^k := by
        rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (2^3)]
        rw [Nat.pow_add] at h
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide : 2^3≤3^2))) h
      have d := ih b (by omega) (a+3) t
      rw [Nat.pow_add,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left (2^b) (four a)) d

theorem size_bound (v : W) (pos : 0<q) (g : legal (q::qs))
    (h : (family q qs v).length≤2^k) :
    (nonroots q qs v).length≤fib (k+2) :=
  Nat.le_trans (exception_bound _ _ _ g)
    (convert _ _ k (Nat.le_trans (family_lower v pos g) h))

theorem maximum (k : Nat) :
    (∀ q qs v, 0<q → legal (q::qs) → (family q qs v).length≤2^k →
      (nonroots q qs v).length≤fib (k+2)) ∧
    (∃ q qs v, 0<q ∧ legal (q::qs) ∧ (family q qs v).length=2^k ∧
      (nonroots q qs v).length=fib (k+2)) := by
  refine ⟨fun _ _ v => size_bound v,1,onesAt k,[digit (k+1)],by decide,?_,sharp k⟩
  intro q h
  simp [onesAt,List.mem_replicate] at h
  omega

#print axioms maximum
end DecimalShare
