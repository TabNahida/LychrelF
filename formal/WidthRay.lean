import MiddleDigits
import PositiveSteps

/-!
A positive orbit passes through every larger width. A block of k+1 additions
suffices to gain one digit if b ≤ 2^k. A strictly palindrome-free orbit
therefore supplies starting values at every larger width. For the convention
that permits a palindrome at time zero, one step brings us to the strict case.
-/
namespace WidthRay
open Middle
open Ordinary (orbit)
variable {b n d k : Nat} (hb : 1 < b)

theorem double {x : Nat} (pos : 0 < x)
    (same : width hb (next b x) = width hb x) :
    pair hb x 0 < b ∧ 2 * pair hb x 0 ≤ pair hb (next b x) 0 := by
  have len : 0 < width hb x := by
    have h := within hb x
    by_cases e : width hb x = 0
    · rw [e,Nat.pow_zero] at h
      omega
    omega
  have h := high_column hb x 0 len
  have g : upper hb x 0 = 0 := by
    have := (grows hb x pos).1
    omega
  simp only [g,Nat.zero_add,Nat.mul_zero] at h
  have lo : pair hb x 0 = b * lower hb x 1 + low hb (next b x) 0 := column hb x 0
  have hi : high hb (next b x) 0 < b := small hb _ _
  have bound : pair hb x 0 < b := by omega
  have z : lower hb x 1 = 0 := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_left b (Nat.one_le_iff_ne_zero.mpr bad)
    omega
  rw [z,Nat.mul_zero] at lo
  refine ⟨bound, ?_⟩
  change _ ≤ low hb (next b x) 0 + high hb (next b x) 0
  omega

theorem noGain (pos : 0 < n) (t : Nat)
    (same : width hb (orbit b n t) ≤ width hb n) :
    width hb (orbit b n t) = width hb n ∧
      2^t * pair hb n 0 ≤ pair hb (orbit b n t) 0 := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    have st := length_step hb (orbit b n t)
    change width hb (next b (orbit b n t)) ≤ _ at same
    obtain ⟨a,c⟩ := ih (by omega)
    have e : width hb (next b (orbit b n t)) = width hb (orbit b n t) := by omega
    have r := (double hb (Ordinary.increasing hb pos t).1 e).2
    refine ⟨e.trans a,?_⟩
    rw [Nat.pow_succ,Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right 2 c) (by rw [Nat.mul_comm]; exact r)

theorem gain (pos : 0 < n) (enough : b ≤ 2^k) :
    width hb n < width hb (orbit b n (k+1)) := by
  apply Classical.byContradiction
  intro bad
  have st := length_step hb (orbit b n k)
  change ¬ width hb n < width hb (next b (orbit b n k)) at bad
  obtain ⟨a,c⟩ := noGain hb pos k (by omega)
  have r := (double hb (Ordinary.increasing hb pos k).1 (by omega)).1
  have p : 1 ≤ pair hb n 0 := Nat.le_add_left_of_le (leading hb pos)
  have := Nat.mul_le_mul_left (2^k) p
  omega

theorem add (x t s : Nat) : orbit b x (t+s) = orbit b (orbit b x t) s := by
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg (fun u => next b u) ih

theorem block (pos : 0 < n) (enough : b ≤ 2^k) (r : Nat) :
    width hb n + r ≤ width hb (orbit b n ((k+1)*r)) := by
  induction r with
  | zero => simp [orbit]
  | succ r ih =>
    rw [Nat.mul_succ,add]
    have := gain hb (Ordinary.increasing hb pos ((k+1)*r)).1 enough
    omega

theorem crosses (n d t : Nat) (lo : width hb n ≤ d) (hi : d ≤ width hb (orbit b n t)) :
    ∃ s ≤ t, width hb (orbit b n s) = d := by
  induction t with
  | zero => exact ⟨0,by decide,Nat.le_antisymm lo hi⟩
  | succ t ih =>
    by_cases past : d ≤ width hb (orbit b n t)
    · obtain ⟨s,le,e⟩ := ih past
      exact ⟨s,by omega,e⟩
    have st := length_step hb (orbit b n t)
    refine ⟨t+1,Nat.le_refl _,Nat.le_antisymm ?_ hi⟩
    exact Nat.le_trans st.2 (by omega)

theorem reach (pos : 0 < n) (enough : b ≤ 2^k) (lo : width hb n ≤ d) :
    ∃ t ≤ (k+1)*(d-width hb n), width hb (orbit b n t) = d := by
  apply crosses hb _ _ _ lo
  have := block hb pos enough (d-width hb n)
  omega

theorem tail (safe : Coded.Lychrel hb n) (t : Nat) : Coded.Lychrel hb (orbit b n t) := by
  rw [Ordinary.equivalence hb] at safe ⊢
  refine ⟨(Ordinary.increasing hb safe.1 t).1,fun s => ?_⟩
  rw [← add]
  exact safe.2 _

theorem strict (safe : Coded.Lychrel hb n) (enough : b ≤ 2^k) (lo : width hb n ≤ d) :
    ∃ t ≤ (k+1)*(d-width hb n), width hb (orbit b n t) = d ∧
      Coded.Lychrel hb (orbit b n t) := by
  obtain ⟨t,le,e⟩ := reach hb safe.1 enough lo
  exact ⟨t,le,e,tail hb safe t⟩

theorem gap (safe : VanLandingham.Lychrel b n) :
    ∃ x, Coded.Lychrel hb x ∧ width hb n ≤ width hb x ∧ width hb x ≤ width hb n + 1 :=
  ⟨next b n,(VanLandingham.next_iff hb safe.1).mp safe,length_step hb n⟩

theorem positive (safe : VanLandingham.Lychrel b n) (enough : b ≤ 2^k)
    (lo : width hb n < d) :
    ∃ t ≤ (k+1)*(d-width hb n), width hb (orbit b n t) = d ∧
      Coded.Lychrel hb (orbit b n t) := by
  obtain ⟨t,le,e⟩ := reach hb safe.1 enough (Nat.le_of_lt lo)
  refine ⟨t,le,e,?_⟩
  cases t with
  | zero => exact False.elim ((Nat.ne_of_lt lo) e)
  | succ t =>
    rw [VanLandingham.shift]
    exact tail hb ((VanLandingham.next_iff hb safe.1).mp safe) t

end WidthRay
