import PeakTimes

/-! To include the initial palindrome, feed its own digits to the
prefix checker as a virtual incoming edge with no carries. The
palindrome need not have any actual decimal predecessor. -/
namespace FourPhase.Prefix.Peaks
open Orbit Numeric

variable {n d : Nat} {root t : Tree} {f : Nat → Tree}

theorem aligned (n : Nat) (hp : hit n = 1) (t : Tree) (k j : Nat) :
    move k t (low (y n) j k) (Numeric.big (y n) j k) (10^k) true =
      advance (read t (seg (q n) j k)) true := by
  induction k generalizing t j with
  | zero => rw [move,seg,read]
  | succ k ih =>
    have a : y n j < 10 := small _ _
    have e := take_digit n j k
    rw [low,seg,read_go,move,Nat.pow_succ,Nat.mul_div_cancel _ (by decide),
        e.1,e.2,show (y n j+10*low (y n) (j+1) k)%10 = y n j by omega,
        show (y n j+10*low (y n) (j+1) k)/10 = low (y n) (j+1) k by omega,
        show q n j=y n j+y n j by unfold q; rw [match_digit _ _ hp],
        beq_self_eq_true]
    exact ih _ _

theorem virtual_leaf (n : Nat) (hp : hit n = 1) (t : Tree) (k : Nat) :
    target t k (low (y n) 0 k) (Numeric.big (y n) 0 k) =
      advance (read t (seg (q n) 0 k)) true := by
  unfold target
  dsimp only
  rw [ite_eq_left (Numeric.cap n 0 k)]
  exact aligned n hp t k 0

theorem low_digit (n j : Nat) : y n j ∈ List.range 19 := by
  have a : y n j < 10 := small _ _
  exact List.mem_range.mpr (by omega)

theorem leading_digit (pos : 0 < n) : y n 0 ∈ lead := by
  have a := List.mem_range.mp (low_digit n 0)
  have b := leading pos
  exact List.mem_map.mpr ⟨y n 0-1,List.mem_range.mpr (by omega),by omega⟩

theorem virtual_path (hp : hit n = 1) (j : Nat)
    (ok : scan root d t j (low (y n) 0 j) (Numeric.big (y n) 0 j) = true)
    (bound : Cheaper t.cap initial) (i : Nat) (hi : i < 12) :
    ∃ k, j ≤ k ∧ k ≤ j+d ∧
      cost (read root (seg (q n) 0 k)) i ≤ cost initial (i+1) + 1 := by
  induction d generalizing j t with
  | zero =>
    cases t with
    | leaf p =>
      rw [scan,virtual_leaf n hp] at ok
      have x := charged (Bool.and_eq_true_iff.mp ok).1
                          (by omega : 0 < i+1) (by omega)
      exact ⟨j,Nat.le_refl _,Nat.le_refl _,Nat.le_trans x (Nat.add_le_add_right (bound (i+1) hi) 1)⟩
    | fork => simp [scan] at ok
  | succ d ih =>
    cases t with
    | leaf p =>
      rw [scan,virtual_leaf n hp] at ok
      have x := charged (Bool.and_eq_true_iff.mp ok).1
                          (by omega : 0 < i+1) (by omega)
      exact ⟨j,Nat.le_refl _,by omega,Nat.le_trans x (Nat.add_le_add_right (bound (i+1) hi) 1)⟩
    | fork p g =>
      rw [scan] at ok
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (low_digit n j))
      have e := low_succ (y n) 0 j
      have r := big_succ (y n) 0 j
      rw [Nat.zero_add] at e r
      rw [←e,←r] at v
      obtain ⟨k,l,h,z⟩ := ih (j+1) v (fun b hb => Nat.le_trans (child u b hb) (bound b hb))
      exact ⟨k,by omega,by omega,z⟩

theorem virtual (ok : Valid d f) (pos : 0 < n) (hp : hit n = 1) (i : Nat) (hi : i < 12) :
    cost (fee f d n) i ≤ cost initial (i+1)+1 := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (leading_digit pos))
  have z : scan (.fork initial f) d (f (y n 0)) 1 (low (y n) 0 1)
      (Numeric.big (y n) 0 1) = true := by
    simp only [low,Numeric.big,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero]; exact v
  obtain ⟨l,a,b,c⟩ := virtual_path hp 1 z (child u) i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have e := refine (start ok pos).2 n 1 k (d-k)
  rw [show k+(d-k)=d by omega] at e
  rw [seg,read] at c
  exact Nat.le_trans (e i (by omega)) c

theorem strict_lower (ok : Valid d f) (pos : 0 < n) (t j : Nat) (hj : j ≤ 12)
    (att : j ≤ hit n + hits n t) : time j ≤ t+1 := by
  have v := (records j hj).2.2
  by_cases e : j=0
  · rw [e,time]; omega
  by_cases h : hit n=1
  · have z := virtual ok pos h (j-1) (by omega)
    rw [show j-1+1=j by omega] at z
    have m := clock ok pos t (j-1) (by omega) (by omega)
    omega
  · have a : hit n=0 := by
      by_cases r : n = Ordinary.rev 10 n
      · exact False.elim (h (ite_eq_left r))
      · exact ite_eq_right r
    have z := lower ok pos t j hj (by omega)
    omega

theorem strict_minimum (ok : Valid d f) (t j : Nat) (hj : j ≤ 12) :
    (∃ n, 0 < n ∧ j ≤ hit n + hits n t) ↔ time j ≤ t+1 := by
  constructor
  · rintro ⟨n,pos,h⟩
    exact strict_lower ok pos t j hj h
  · intro h
    obtain ⟨n,pos,x⟩ := (minimum ok _ j hj).mpr h
    rw [shift_hits] at x
    exact ⟨next n,by unfold next; omega,x⟩

#print axioms FourPhase.Prefix.Peaks.virtual_leaf
#print axioms FourPhase.Prefix.Peaks.virtual
#print axioms FourPhase.Prefix.Peaks.strict_minimum
end FourPhase.Prefix.Peaks
