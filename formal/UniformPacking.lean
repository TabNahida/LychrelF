import UniformGrid

/-! A phase orbit and its one-step image cannot both fit in a short
interval unless its new prime factors have large enough product. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3800000
open Arithmetic
variable {a g d q n p t j l : Nat} {m : Int}

namespace Grid
variable {z y : Nat → Int}

theorem width (G : Grid m n q z) (pq : 0<q) (pa : 1<a)
    (band : ∀ i j, i<q → j<q → ((a:Int)-1)*(z i-z j) ≤ m) :
    (q-1)*(a-1) ≤ n := by
  obtain ⟨i,j,hi,hj,e⟩ := G.wide pq
  have u := Int.mul_le_mul_of_nonneg_right e (show 0≤(a:Int)-1 by omega)
  have w := Int.mul_le_mul_of_nonneg_left (band _ _ hi hj) (show 0≤(n:Int) by omega)
  have h : (((q:Int)-1)*((a:Int)-1))*m ≤ (n:Int)*m := by
    rw [Int.mul_right_comm]
    apply Int.le_trans u
    rw [Int.mul_assoc, Int.mul_comm (z i-z j)]
    exact w
  have v := Int.le_of_mul_le_mul_right h G.modulus
  rw [←Int.natCast_one,←Int.natCast_sub (by omega),←Int.natCast_sub (by omega)] at v
  exact_mod_cast v

theorem jump (G : Grid m n q z) (H : Grid m n q y)
    (step : ∀ i j, Cong m (y i-y j) ((a:Int)*(z i-z j))) (i j : Nat) :
    Cong n (index m n y i-index m n y j)
      ((a:Int)*(index m n z i-index m n z j)) := by
  obtain ⟨w,e⟩ := step i j
  refine ⟨w,?_⟩
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt G.modulus)
  rw [Int.mul_sub,H.values,Int.mul_left_comm m (a:Int),G.values]
  grind

theorem packed (G : Grid m n q z) (H : Grid m n q y)
    (step : ∀ i j, Cong m (y i-y j) ((a:Int)*(z i-z j)))
    (B : ∀ i j, i<q → j<q → ((a:Int)-1)*(z i-z j) ≤ m)
    (C : ∀ i j, i<q → j<q → ((a:Int)-1)*(y i-y j) ≤ m)
    (pa : 1<a) (pq : 1<q) (size : n=p ∨ n=q*p ∧ 2<q) (big : q<p) : a-1 ≤ p := by
  have lower := G.width (by omega) pa B
  apply Nat.le_of_not_gt
  intro lt
  rcases size with e | ⟨e,e3⟩
  · have h := Nat.mul_le_mul_right (a-1) (show 1≤q-1 by omega)
    omega
  have far := Nat.mul_le_mul_right (a-1) (show 2≤q-1 by omega)
  have nn : n < q*(a-1) := by rw [e]; exact Nat.mul_lt_mul_of_pos_left lt (by omega)
  obtain ⟨i,j,hi,hj,w⟩ := neighbor _ pq G.inject (G.close pa B nn)
  have lo := H.close pa C nn j i hj hi
  have up := H.close pa C nn i j hi hj
  have h := (G.jump H step i j).flip
  rw [w,Int.mul_one] at h
  have le := Int.le_of_dvd (by omega) h
  omega

end Grid

namespace Split
variable {F : Flow a g d m} (s : Split F l j t q n)
include s

theorem classes (r : Nat) :
    Grid m n q (fun i => F.x (j+1) (r+t*i)) := by
  refine ⟨F.pos,by have := s.large; omega,?_,?_⟩
  · intro i
    simpa only [Nat.mul_zero,Nat.add_zero,Flow.delta] using s.grid r i
  · exact s.separated r

theorem step (r i v : Nat) :
    Cong m (F.x (j+1) (r+1+t*i) - F.x (j+1) (r+1+t*v))
      ((a:Int)*(F.x (j+1) (r+t*i)-F.x (j+1) (r+t*v))) := by
  have prior (k : Nat) : Cong m (F.x j (r+t*k)) (F.x j r) := by
    induction k with
    | zero => simp [Cong]
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (s.old j _ (by omega)).trans ih
  have eq := (prior i).trans (prior v).flip
  have dep : j < d := by have := s.active; have := s.depth; omega
  rw [Nat.add_right_comm r 1,Nat.add_right_comm r 1]
  apply ((F.step j _ dep).sub (F.step j _ dep)).trans
  have h := (((Cong.id m (F.x (j+1) (r+t*i))).add eq).sub
    (Cong.id m (F.x (j+1) (r+t*v)+F.x j (r+t*v)))).scale a
  exact h.adjust (by grind) (by grind)

theorem spacing (size : n=p ∨ n=q*p ∧ 2<q) (big : q<p)
    (band : ∀ r i v : Nat,
      ((a:Int)-1)*(F.x (j+1) (r+t*i)-F.x (j+1) (r+t*v)) ≤ m) :
    a-1 ≤ p :=
  Grid.packed (s.classes 0) (s.classes 1) (s.step 0)
    (fun i v _ _ => band 0 i v) (fun i v _ _ => band 1 i v) F.base s.prime.1 size big
end Split
end Cadence.Uniform
