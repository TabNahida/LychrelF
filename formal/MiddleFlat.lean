import MiddleDigits

/-!
The central pair for an even width, or the central triple for an odd
width. The two sets of positions before and after a step always have
two consecutive columns in common when measured from the low end.
-/
namespace Middle
open Ordinary (orbit)

variable {b : Nat} (hb : 1 < b)

def digit (n : Nat) := low hb n (width hb n / 2)

def Flat (n : Nat) : Prop :=
  2 ≤ width hb n ∧ ∀ j, 2*j ≤ width hb n+1 → width hb n ≤ 2*j+3 →
    low hb n j = digit hb n

def span (n N : Nat) : Prop := ∀ t, t ≤ N → Flat hb (orbit b n t)

theorem inside {n j : Nat} (h : Flat hb n)
    (lo : 2*j ≤ width hb n+1) (hi : width hb n ≤ 2*j+3) :
    pair hb n j = 2*digit hb n := by
  have := h.1
  have x := h.2 j lo hi
  have y := h.2 (width hb n-1-j) (by omega) (by omega)
  have a : high hb n j = low hb n (width hb n-1-j) :=
    reflected _ (show j < width hb n by omega)
  unfold pair
  omega

theorem either {n j : Nat} :
    lower hb n j = 0 ∨ lower hb n j = 1 := by
  have : lower hb n j ≤ 1 := bit_bound hb _ _
  omega

theorem bit {n j : Nat} :
    upper hb n j = 0 ∨ upper hb n j = 1 := by
  have : upper hb n j ≤ 1 := bit_bound hb _ _
  omega

theorem low_column (n j : Nat) :
    pair hb n j + lower hb n j = b*lower hb n (j+1) + low hb (next b n) j :=
  column hb _ _

theorem step {n : Nat} (u : Flat hb n) (v : Flat hb (next b n)) :
    digit hb (next b n) = 2*digit hb n ∨
    digit hb (next b n) + (b-1) = 2*digit hb n := by
  let j := (width hb (next b n)-2)/2
  have h := length_step hb n
  have := u.1
  have a := low_column hb n j
  have d := low_column hb n (j+1)
  rw [inside hb u (by unfold j; omega) (by unfold j; omega),
      v.2 _ (by unfold j; omega) (by unfold j; omega)] at a
  rw [inside hb u (by unfold j; omega) (by unfold j; omega),
      v.2 _ (by unfold j; omega) (by unfold j; omega)] at d
  rcases either hb (n:=n) (j:=j+1) with h|h <;>
    rw [h] at a d <;>
    rcases either hb (n:=n) (j:=j+1+1) with z|z <;>
    rw [z] at d <;>
    have : lower hb n j ≤ 1 := bit_bound hb _ _
  all_goals simp only [Nat.mul_zero,Nat.mul_one] at a d <;> omega

theorem persists {n e : Nat} (ext : e = 0 ∨ e = b-1)
    (u : Flat hb n) (v : Flat hb (next b n)) (d : digit hb n = e) :
    digit hb (next b n) = e := by
  have := step hb u v
  have : digit hb (next b n) < b := small hb _ _
  omega

theorem shift (b n s t : Nat) : orbit b n (s+t) = orbit b (orbit b n s) t := by
  induction t with
  | zero => simp [orbit]
  | succ t ih => rw [← Nat.add_assoc,orbit,ih]; rfl

theorem subspan {n N s t : Nat} (all : span hb n N) (len : s+t ≤ N) :
    span hb (orbit b n s) t := by
  intro i hi
  rw [← shift]
  exact all _ (by omega)

theorem extreme {n N r : Nat} (all : span hb n N) (len : r ≤ N)
    (div : b-1 ∣ 2^r * digit hb n) :
    digit hb (orbit b n r) = 0 ∨ digit hb (orbit b n r) = b-1 := by
  have relation (t : Nat) (ht : t ≤ N) :
      ∃ k, 2^t * digit hb n = digit hb (orbit b n t) + k*(b-1) := by
    induction t with
    | zero => exact ⟨0,by simp [orbit]⟩
    | succ t ih =>
      obtain ⟨k,a⟩ := ih (by omega)
      have v : Flat hb (next b (orbit b n t)) := all (t+1) ht
      have h := step hb (all t (by omega)) v
      rw [Nat.pow_succ,Nat.mul_comm (2^t),Nat.mul_assoc,a,Nat.mul_add]
      change ∃ k, _ = digit hb (next b (orbit b n t)) + k*(b-1)
      rcases h with h|h
      · exact ⟨2*k,by rw [Nat.mul_assoc,h]⟩
      · refine ⟨2*k+1,?_⟩
        rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
        omega
  obtain ⟨k,e⟩ := relation r len
  rw [e] at div
  have dv : b-1 ∣ digit hb (orbit b n r) := by
    have := Nat.dvd_sub div (Nat.dvd_mul_left (b-1) k)
    rwa [Nat.add_sub_cancel] at this
  have : digit hb (orbit b n r) < b := small hb _ _
  by_cases h : digit hb (orbit b n r) < b-1
  · exact Or.inl (Nat.eq_zero_of_dvd_of_lt dv h)
  omega

end Middle
