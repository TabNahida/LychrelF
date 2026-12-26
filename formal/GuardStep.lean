import GuardColumns

/-!
The boundary of the protected part. The integer a counts ordinary
(non-growing) steps since the last pair was first exposed. At a = r
we keep no extra information on the next pair.
-/
namespace Guard
open Coded
open Middle (width low high pair upper next)
variable {b : Nat} (hb : 1 < b)

def Full (x l k : Nat) :=
  ∀ j, l ≤ j → j ≤ k → low hb x j = b-1 ∧ high hb x j = b-1

structure Stage (n x r m a : Nat) : Prop where
  same : Same hb n x m
  partialPair : a < r → 2*b-1 ≤ pair hb n m + 2^a

variable {n x r m a k g : Nat}

theorem preserve (e : Same hb n x m) (u : m < width hb n)
    (v : m < width hb x) (start : 2*b-1 ≤ pair hb n m + 2^a) (cap : 2^a < b)
    (p : pair hb x m = 2*(b-1)) (z : low hb (next b x) m = b-1 ∧
        high hb (next b x) m = b-1) :
    Same hb (next b n) (next b x) m ∧
    (upper hb x 0 = 0 → 2*b-1 ≤ pair hb (next b n) m + 2^(a+1)) ∧
    (upper hb x 0 = 1 → 2*b-1 ≤ pair hb (next b n) m + 2^a) := by
  have q : b ≤ pair hb n m := by omega
  obtain ⟨growth,hi⟩ := high_transfer hb e u v q (by omega)
  obtain ⟨lo,w⟩ := damage hb e u q p z.1
  refine ⟨fun j h => ⟨low_transfer hb e h,hi j (by omega)⟩,?_,?_⟩
  · intro h
    have := w (growth.trans h)
    rw [Nat.pow_succ]
    unfold pair at *
    omega
  · intro h
    have := hi m (by omega)
    unfold pair at *
    omega

theorem start_growing (e : Same hb n x (m+1)) (u : m < width hb n)
    (v : m < width hb x) (p : pair hb x m = 2*(b-1)) (grows : upper hb x 0 = 1) :
    Same hb (next b n) (next b x) (m+1) := by
  have pre : Same hb n x m := fun j h => e j (by omega)
  have := Same.pairs hb e (j:=m) (by omega)
  have hi := (high_transfer hb pre u v (by omega) (by omega)).2
  exact fun j h => ⟨low_transfer hb e h,hi j (by omega)⟩

/-- A growth step costs no additional protected pair. Each r ordinary
steps use one. The hypotheses only refer to the given reference x. -/
theorem step (rr : 0 < r) (base : 2^(r-1) < b)
    (fit : k ≤ width hb n) (long : k < width hb x)
    (limit : m ≤ k) (pos : 0 < a) (bound : a ≤ r)
    (room : g ≤ m) (extra : a < r → m < k)
    (advance : a = r → g < m)
    (after : g + upper hb x 0 ≤ m)
    (old : Full hb x g k)
    (fresh : Full hb (next b x) (g + upper hb x 0) k)
    (s : Stage hb n x r m a) :
    ∃ l c, l ≤ k ∧ 0 < c ∧ c ≤ r ∧ (c < r → l < k) ∧
        r*l+a+1 = r*m+c+upper hb x 0 ∧
        Stage hb (next b n) (next b x) r l c := by
  have mx (i : Nat) (lo : g ≤ i) (hi : i ≤ k) : pair hb x i = 2*(b-1) := by
    have h := old i lo hi
    unfold pair
    omega
  have bits : upper hb x 0 ≤ 1 := Middle.bit_bound hb _ _
  by_cases top : a = r
  · obtain ⟨l,h⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by have := advance top; omega)
    subst m
    have le : g ≤ l := by have := advance top; omega
    by_cases grow : upper hb x 0 = 1
    · refine ⟨l.succ,r,limit,rr,by omega,by omega,by omega,?_,?_⟩
      · exact start_growing hb s.same (by omega) (by omega) (mx l le (by omega)) grow
      · omega
    have eq : upper hb x 0 = 0 := by omega
    have same : Same hb n x l := fun j hj => s.same j (by omega)
    have hit := Same.pairs hb s.same (j:=l) (by omega)
    have tgt := mx l le (by omega)
    have init : 2*b-1 ≤ pair hb n l + 2^0 := by omega
    obtain ⟨keep,d,_⟩ := preserve hb same (by omega) (by omega) init
      (by simpa using hb) tgt (fresh l (by omega) (by omega))
    exact ⟨l,1,by omega,by omega,by omega,by omega,
      by rw [Nat.mul_succ]; omega,keep,fun _ => d eq⟩
  have small : a < r := by omega
  have used := extra small
  have cap : 2^a < b := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (show a ≤ r-1 by omega)) base
  obtain ⟨keep,d,f⟩ := preserve hb s.same (by omega) (by omega)
      (s.partialPair small) cap (mx m room limit) (fresh m after limit)
  rcases Middle.bit hb (n:=x) (j:=0) with h|h
  · exact ⟨m,a+1,limit,by omega,by omega,by omega,by omega,keep,fun _ => d h⟩
  · exact ⟨m,a,limit,pos,bound,extra,by omega,keep,fun _ => f h⟩

end Guard
