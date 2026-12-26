import GuardReference

/-!
A lower bound on the first positive palindrome for *arbitrary* numbers
with two all-maximal ends, including asymmetric interiors. In base ten,
s + 3g <= 4k suffices, with g computed on the all-nines reference.
-/
namespace Guard
open Middle (width low high upper next)
open Ordinary (orbit rev)
variable {b : Nat} (hb : 1 < b)

theorem enough {r k t : Nat} (rr : 0 < r)
    (h : t + r*gain hb k t ≤ r*k + gain hb k t) : gain hb k t ≤ k := by
  have d : gain hb k t ≤ t := by
    clear h
    induction t with
    | zero => simp [gain,initial]
    | succ t ih =>
      have : upper hb (ref b k t) 0 ≤ 1 := Middle.bit_bound hb _ _
      rw [advance]
      omega
  exact Nat.le_of_mul_le_mul_left (by omega : r*gain hb k t ≤ r*k) rr

theorem rounded {m r u : Nat} (h : r*u < r*m+r) : u ≤ m := by
  rw [←Nat.mul_succ] at h
  have := Nat.lt_of_mul_lt_mul_left h
  omega

theorem tracking {r k t n : Nat} (rr : 0 < r) (base : 2^(r-1) < b)
    (ends : Ends hb n k) (h : t + r*gain hb k t ≤ r*k + gain hb k t) :
    k ≤ width hb (orbit b n t) ∧
    ∃ m a, m ≤ k ∧ 0 < a ∧ a ≤ r ∧ (a < r → m < k) ∧
      r*m+r+t = r*k+gain hb k t+a ∧ Stage hb (orbit b n t) (ref b k t) r m a := by
  induction t with
  | zero =>
    have g : gain hb k 0 = 0 := by simp [gain,initial]
    refine ⟨ends.1,k,r,Nat.le_refl _,rr,Nat.le_refl _,by omega,by omega,?_,by omega⟩
    intro j hj
    have := ends.2 j hj
    have := full hb (k:=k) (t:=0) (by omega) j (by omega) (by omega)
    rw [orbit]
    omega
  | succ t ih =>
    have bits : upper hb (ref b k t) 0 ≤ 1 := Middle.bit_bound hb _ _
    have grow := advance hb k t
    have current := enough hb rr h
    have rhs : r*gain hb k (t+1) = r*gain hb k t + r*upper hb (ref b k t) 0 := by
      rw [grow,Nat.mul_add]
    have prev : t+r*gain hb k t ≤ r*k+gain hb k t := by omega
    obtain ⟨lenN,m,a,fit,pos,limit,extra,eq,s⟩ := ih prev
    have le : gain hb k (t+1) ≤ m := rounded (r:=r) (by omega)
    have spare (e : a = r) : gain hb k t < m := by
      have d : r*gain hb k t < r*m := by
        rcases Middle.bit hb (n:=ref b k t) (j:=0) with z|z <;>
          rw [z] at rhs <;> simp only [Nat.mul_one,Nat.mul_zero] at rhs <;> omega
      exact Nat.lt_of_mul_lt_mul_left d
    have fresh : Full hb (next b (ref b k t)) (gain hb k t + upper hb (ref b k t) 0) k :=
      grow ▸ full hb current
    obtain ⟨l,c,u,v,w,z,j,d⟩ := step hb (x:=ref b k t) (g:=gain hb k t) rr base lenN (by rw [len]; omega)
      fit pos limit (by omega) extra spare (by omega) (full hb (enough hb rr prev)) fresh s
    exact ⟨Nat.le_trans lenN (Middle.length_step hb _).1,l,c,u,v,w,z,by omega,d⟩

theorem protected_time {r k t n : Nat} (radix : 4 ≤ b) (rr : 0 < r) (base : 2^(r-1) < b)
    (ends : Ends hb n k) (p : 0 < t) (h : t+r*gain hb k t ≤ r*k+gain hb k t) :
    orbit b n t ≠ rev b (orbit b n t) := by
  obtain ⟨lenN,m,a,u,v,w,z,j,d⟩ := tracking hb rr base ends h
  have le : gain hb k t ≤ m := rounded (r:=r) (by omega)
  exact differs hb radix p (enough hb rr h) le (by omega) d.same

theorem any_base {k t n : Nat} (radix : 4 ≤ b)
    (ends : Ends hb n k) (p : 0 < t) (h : t ≤ k) :
    orbit b n t ≠ rev b (orbit b n t) := by
  apply protected_time hb radix (r:=1) (by decide) (by simpa using hb) ends p
  simp only [Nat.one_mul]
  omega

theorem fast {k t n : Nat} (radix : 5 ≤ b) (ends : Ends hb n k)
    (p : 0 < t) (h : 4*t+6 ≤ 6*k) :
    orbit b n t ≠ rev b (orbit b n t) := by
  have a := Maximum.growth hb radix (Maximum.positive hb (D:=k+1) (by omega)) t
  have u := (Maximum.seed_length hb (D:=k+1) (by omega)).1
  have v := Maximum.rate_max hb (Maximum.seed b (k+1))
  have w := len hb k t
  unfold ref Maximum.term at w
  apply protected_time hb (by omega) (r:=3) (by decide)
    (by change 4 < b; omega) ends p
  omega

theorem decimal {k t n : Nat} (ends : Ends (b:=10) (by decide) n k)
    (p : 0 < t) (h : 5*t+9 ≤ 8*k) :
    orbit 10 n t ≠ rev 10 (orbit 10 n t) := by
  have hb : 1 < 10 := by decide
  have a := Maximum.growth hb (by decide) (Maximum.positive hb (D:=k+1) (by omega)) t
  have u := (Maximum.seed_length hb (D:=k+1) (by omega)).1
  have v := Maximum.rate_max hb (Maximum.seed 10 (k+1))
  have w := len hb k t
  unfold ref Maximum.term at w
  apply protected_time hb (by decide) (r:=4) (by decide) (by decide) ends p
  omega

#print axioms Guard.protected_time
#print axioms Guard.any_base
#print axioms Guard.fast
#print axioms Guard.decimal
end Guard
