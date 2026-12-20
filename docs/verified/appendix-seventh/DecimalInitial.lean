import DecimalEnvelope

/-! A virtual incoming edge at a palindrome. It is enough to feed
its digits to the checker. They need not be the opposing sums of
any actual predecessor. -/
namespace FourPhase.Prefix.Numeric
open Orbit

variable {n a b d m : Nat} {root t : Tree} {f : Nat → Tree}

theorem aligned (n : Nat) (hp : hit n = 1) (t : Tree) (b k j : Nat) :
    eval k t (low (y n) j k) (Numeric.big (y n) j k) (10^k) b =
      b + read t (seg (q n) j k) := by
  induction k generalizing t j with
  | zero => rw [eval,seg,read]
  | succ k ih =>
    have a : y n j < 10 := small _ _
    have e := take_digit n j k
    rw [low,seg,read_go,eval,Nat.pow_succ,Nat.mul_div_cancel _ (by decide),
        e.1,e.2,show (y n j+10*low (y n) (j+1) k)%10 = y n j by omega,
        show (y n j+10*low (y n) (j+1) k)/10 = low (y n) (j+1) k by omega,
        show q n j=y n j+y n j by unfold q; rw [match_digit _ _ hp],
        beq_self_eq_true]
    exact ih _ _

theorem virtual_leaf (n b : Nat) (hp : hit n = 1) (t : Tree) (k : Nat) :
    chargeAt t b k (low (y n) 0 k) (Numeric.big (y n) 0 k) =
      b + read t (seg (q n) 0 k) := by
  unfold chargeAt
  dsimp only
  rw [ite_eq_left (Numeric.cap n 0 k)]
  exact aligned n hp t b k 0

theorem low_digit (n j : Nat) : y n j ∈ List.range 19 := by
  have a : y n j < 10 := small _ _
  exact List.mem_range.mpr (by omega)

theorem leading_digit (pos : 0 < n) : y n 0 ∈ lead := by
  have a := List.mem_range.mp (low_digit n 0)
  have b := leading pos
  exact List.mem_map.mpr ⟨y n 0-1,List.mem_range.mpr (by omega),by omega⟩

theorem walk_digits (hp : hit n = 1) (j : Nat)
    (ok : scan root a b d t j (low (y n) 0 j) (big (y n) 0 j) = true) :
    ∃ k, j ≤ k ∧ k ≤ j+d ∧
      b + read root (seg (q n) 0 k) ≤ a+t.cap := by
  induction d generalizing j t with
  | zero =>
    cases t with
    | leaf p =>
      rw [scan,virtual_leaf n b hp] at ok
      exact ⟨j,Nat.le_refl _,Nat.le_refl _,Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1⟩
    | fork => simp [scan] at ok
  | succ d ih =>
    cases t with
    | leaf p =>
      rw [scan,virtual_leaf n b hp] at ok
      exact ⟨j,Nat.le_refl _,by omega,Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1⟩
    | fork p g =>
      rw [scan] at ok
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (low_digit n j))
      have e := low_succ (y n) 0 j
      have r := big_succ (y n) 0 j
      rw [Nat.zero_add] at e r
      rw [←e,←r] at v
      obtain ⟨k,l,h,z⟩ := ih (j+1) v
      exact ⟨k,by omega,by omega,Nat.le_trans z (Nat.add_le_add_left (Nat.ble_eq.mp u) _)⟩

theorem initial (ok : Valid a b d m f) (pos : 0 < n) :
    b * hit n + price f d n ≤ a+m := by
  by_cases hp : hit n=1
  · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (leading_digit pos))
    have z : scan (.fork m f) a b d (f (y n 0)) 1 (low (y n) 0 1)
        (big (y n) 0 1) = true := by
      simp only [low,big,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero]; exact v
    obtain ⟨l,x,y₀,c⟩ := walk_digits hp 1 z
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    have e := refine (at_root ok pos).2 n 1 k (d-k)
    rw [show k+(d-k)=d by omega] at e
    rw [seg,read] at c
    rw [hp,Nat.mul_one]
    exact Nat.le_trans (Nat.add_le_add_left e b) (Nat.le_trans c (Nat.add_le_add_left (Nat.ble_eq.mp u) _))
  · have a : hit n=0 := by
      by_cases r : n = Ordinary.rev 10 n
      · exact False.elim (hp (ite_eq_left r))
      · exact ite_eq_right r
    rw [a,Nat.mul_zero,Nat.zero_add]
    exact Nat.le_trans (charge ok pos).1 (Nat.le_add_left _ _)

theorem inclusive (ok : Valid a b d m f) (pos : 0 < n) (s : Nat) :
    b * (hit n + hits n s) ≤ a*(s+1) + m := by
  have x := initial ok pos
  have y := telescope ok pos s
  rw [Nat.mul_add,Nat.mul_succ]
  omega

#print axioms FourPhase.Prefix.Numeric.virtual_leaf
#print axioms FourPhase.Prefix.Numeric.initial
#print axioms FourPhase.Prefix.Numeric.inclusive
end FourPhase.Prefix.Numeric
