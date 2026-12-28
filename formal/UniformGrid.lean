import UniformOrbit

/-! Count the classes in a short real interval after clearing denominators. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3000000
variable {m : Int} {a q n : Nat}

theorem minimum (z : Nat → Int) (pos : 0<q) :
    ∃ j, j<q ∧ ∀ i, i<q → z j ≤ z i := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases e : q=0
    · subst q
      exact ⟨0,by omega,fun i h => by rw [show i=0 by omega]; omega⟩
    obtain ⟨k,hk,h⟩ := ih (by omega)
    by_cases b : z k ≤ z q
    · refine ⟨k,by omega,?_⟩
      intro i hi
      by_cases t : i=q
      · exact t ▸ b
      · exact h i (by omega)
    · refine ⟨q,by omega,?_⟩
      intro i hi
      by_cases t : i=q
      · rw [t]; exact Int.le_refl _
      · exact Int.le_trans (by omega) (h i (by omega))

theorem maximum (z : Nat → Int) (pos : 0<q) :
    ∃ j, j<q ∧ ∀ i, i<q → z i ≤ z j := by
  obtain ⟨i,hi,h⟩ := minimum (fun k => -z k) pos
  exact ⟨i,hi,fun k hk => Int.le_of_neg_le_neg (h k hk)⟩

theorem range (z : Nat → Int) (pos : 0<q)
    (sep : ∀ i j, i<q → j<q → z i=z j → i=j) :
    ∃ i j, i<q ∧ j<q ∧ (q:Int)-1 ≤ z i-z j := by
  obtain ⟨i,hi,u⟩ := maximum z pos
  obtain ⟨j,hj,v⟩ := minimum z pos
  let b := (z i-z j).toNat+1
  have bound : q≤b := by
    apply card (fun l => (z (l%q)-z j).toNat)
    · intro l
      have := u _ (Nat.mod_lt l pos)
      unfold b
      omega
    · intro k l hk hl h
      rw [Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl] at h
      exact sep k l hk hl (by have := v _ hk; have := v _ hl; omega)
  have := v i hi
  unfold b at bound
  exact ⟨i,j,hi,hj,by omega⟩

theorem neighbor (z : Nat → Int) (pos : 1<q)
    (sep : ∀ i j, i<q → j<q → z i=z j → i=j)
    (close : ∀ i j, i<q → j<q → z i-z j < q) :
    ∃ i j, i<q ∧ j<q ∧ z i-z j = 1 := by
  apply Classical.byContradiction
  intro no
  have e (k l : Nat) (hk : k<q) (hl : l<q) : z k-z l ≠ 1 :=
    fun h => no ⟨k,l,hk,hl,h⟩
  obtain ⟨i,j,hi,hj,w⟩ := range (fun k => z k/2) (by omega : 0<q) (by
    intro k l hk hl h
    exact sep k l hk hl (by have := e k l hk hl; have := e l k hl hk; omega))
  have := close _ _ hi hj
  have := e _ _ hi hj
  omega

structure Grid (m : Int) (n q : Nat) (z : Nat → Int) : Prop where
  modulus : 0<m
  size : 0<n
  scaled : ∀ i, m ∣ (n:Int)*(z i-z 0)
  apart : ∀ i j, i<j → j<q → ¬ Cong m (z j) (z i)

namespace Grid
variable {z : Nat → Int} (G : Grid m n q z)

def index (m : Int) (n : Nat) (z : Nat → Int) (i : Nat) : Int :=
  (n:Int)*(z i-z 0)/m

include G
theorem values (i j : Nat) :
    m*(index m n z i-index m n z j)=(n:Int)*(z i-z j) := by
  unfold index
  rw [Int.mul_sub,Int.mul_ediv_cancel' (G.scaled i),Int.mul_ediv_cancel' (G.scaled j)]
  grind

theorem inject (i j : Nat) (hi : i<q) (hj : j<q)
    (e : index m n z i = index m n z j) : i=j := by
  have h := G.values i j
  rw [e,Int.sub_self,Int.mul_zero] at h
  have u : z i=z j := by
    have v := Int.eq_of_mul_eq_mul_left (show (n:Int)≠0 by have := G.size; omega)
      (show (n:Int)*(z i-z j) = n*0 by rw [← h,Int.mul_zero])
    omega
  by_cases b : i<j
  · exact False.elim (G.apart i j b hj (Cong.of_eq u.symm))
  by_cases c : j<i
  · exact False.elim (G.apart j i c hi (Cong.of_eq u))
  omega

theorem wide (pos : 0<q) :
    ∃ i j, i<q ∧ j<q ∧ ((q:Int)-1)*m ≤ (n:Int)*(z i-z j) := by
  obtain ⟨i,j,hi,hj,h⟩ := range _ pos G.inject
  refine ⟨i,j,hi,hj,?_⟩
  rw [← G.values,Int.mul_comm _ m]
  exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt G.modulus)

theorem close (pa : 1<a) (span : ∀ i j, i<q → j<q → ((a:Int)-1)*(z i-z j) ≤ m)
    (lt : n < q*(a-1)) (i j : Nat) (hi : i<q) (hj : j<q) :
    index m n z i - index m n z j < q := by
  have u : (n:Int) < q*((a:Int)-1) := by
    rw [← Int.natCast_one, ← Int.natCast_sub (by omega),← Int.natCast_mul]
    omega
  have h := Int.mul_le_mul_of_nonneg_left (span i j hi hj) (show 0≤(n:Int) by omega)
  have e := Int.mul_lt_mul_of_pos_left u G.modulus
  have d := G.values i j
  have t := Int.mul_pos G.modulus (show 0<(a:Int)-1 by omega)
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt t)
  calc
    _ = (n:Int)*(((a:Int)-1)*(z i-z j)) := by
      rw [Int.mul_right_comm m, d]
      ac_rfl
    _ ≤ (n:Int)*m := h
    _ = m*n := Int.mul_comm ..
    _ < m*(q*((a:Int)-1)) := e
    _ = _ := by ac_rfl

end Grid
end Cadence.Uniform
