import ThresholdMass

/-! The proportion estimate in one selected class. At most one palindrome may be omitted. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

open Classical

theorem many_splits (sel : stable P) (e : ∃ z, v=middle z) (g : legal (q::qs))
    (big : k≤rank qs) :
    6^k * group (hit P) q qs v ≤ 4*5^k * group P q qs v := by
  by_cases z : group P q qs v=0
  · have lo := hit_le P q qs v
    rw [show group (hit P) q qs v=0 by omega,Nat.mul_zero];exact Nat.zero_le _
  have nz : ((family q qs v).filter fun w => decide (P w))≠[] := by
    rw [group,selected] at z
    intro l
    exact z (by rw [l];rfl)
  obtain ⟨a,u⟩ := List.exists_mem_of_ne_nil _ nz
  obtain ⟨m,p⟩ := List.mem_filter.mp u
  have missing := one_missing sel e m (of_decide_eq_true p)
  have t : 0<q := by
    obtain ⟨i,j,w,_,h,rfl,_⟩ := family_member.mp m
    omega
  have size : (family q qs v).length≤2*group P q qs v := by
    have l (xs : List W) :
        xs.length=DecimalMoment.add xs (unit P)+(xs.filter (fun w => decide (¬P w))).length := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change xs.length+1=unit P x+DecimalMoment.add xs (unit P)+_
        by_cases b : P x <;> simp [unit,b,ih] <;> omega
    have f := l (family q qs v)
    unfold group at *
    omega
  have below : k ≤ twos q qs + many q qs := by unfold twos many rank at *;omega
  have incl : group (hit P) q qs v ≤ (nonroots q qs v).length := by
    have nd : ((family q qs v).filter fun w => decide (hit P w)).Nodup :=
      List.Pairwise.filter _ (family_distinct _ _ _)
    rw [group,selected]
    refine nd.length_le_of_subset ?_
    intro w i
    obtain ⟨a,b⟩ := List.mem_filter.mp i
    exact ((exact_nonroots _ _ _).2 w).mpr ⟨a,(of_decide_eq_true b).2⟩
  apply relax below
  have upper := Nat.le_trans incl (exception_bound _ _ _ g)
  have lower := Nat.le_trans (family_lower v t g) size
  refine Nat.le_trans (Nat.mul_le_mul_left _ upper)
    (Nat.le_trans (attenuation _ _) (Nat.le_trans (Nat.mul_le_mul_left _ lower) (Nat.le_of_eq ?_)))
  rw [Nat.mul_left_comm _ 2,←Nat.mul_assoc 2,←Nat.mul_assoc 2]

theorem few_splits (q : Nat) (P : W → Prop) (v : W) (s : 0<B) (l : rank qs≤k) :
    B^qs.length * group (hit P) q qs v ≤ (firstPairs q).length*B^k * load B qs := by
  have b : group (hit P) q qs v ≤ (firstPairs q).length*DecimalMiddle.ways qs := by
    rw [group,selected]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [family_size];exact Nat.le_refl _
  refine Nat.le_trans (Nat.mul_le_mul_left _ b) ?_
  rw [Nat.mul_left_comm, Nat.mul_assoc (firstPairs q).length]
  exact Nat.mul_le_mul_left _ (cost B s l)

#print axioms many_splits
#print axioms few_splits
end DecimalThreshold
