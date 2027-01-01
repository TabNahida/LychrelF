import SampleCover

/-! The untagged startup is used through the first increase. Everything
after that can use the ordinary credit bound. This is an integer bound
on the cost of a partition, separate from its probabilistic use. -/
namespace DecimalSample

/-- Upper costs in units of 1/(2*1000^length), including the gap. -/
def first : Bits → Nat
  | [] => 6
  | [0] => 10 * 1000
  | [1] => 8 * 1000
  | [0,0] => 16 * 1000^2
  | [0,1] => 14 * 1000^2
  | [0,0,0] => 19 * 1000^3
  | [0,0,1] => 20 * 1000^3
  | [0,0,0,0] => 19 * 1000^3 * price [0]
  | [0,0,0,1] => 19 * 1000^3 * price [1]
  | [0,0,0,0,1] => 19 * 1000^3 * price [0] * price [1]
  | _ => 0

def initialTree : Nat → Nat → Bits → Bool
  | 0, _, _ => false
  | n+1, s, w =>
    let p := first w
    let lim := 8^4*scale^w.length
    decide (0 < p) &&
      if 1 ∈ w then decide (p^4*credit s ≤ 4*lim)
      else decide (p^4 ≤ lim) &&
        (initialTree n (head s 0) (w++[rise s 0]) &&
         initialTree n (head s 1) (w++[rise s 1]))

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem started (s : Nat) (p : 0 < s) (q : s ≤ 18) :
    initialTree 6 s [] = true := by
  have rel : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 := by omega
  rcases rel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- The remainder can be empty even if there has been no growth. -/
def Schedule (w : Bits) :=
  ∃ u v q, w = u++v ∧ 0 < first u ∧ (1 ∈ u ∨ v = []) ∧
    Plan v q ∧ (first u*q)^4 ≤ 8^4*scale^w.length

variable {a n s : Nat} {w z : Bits}

theorem startup (ok : initialTree n s w = true) (p : 0 < s) (r : s ≤ 18)
    (walk : Walk s z) : Schedule (w++z) := by
  induction n generalizing s w z with
  | zero => simp [initialTree] at ok
  | succ n ih =>
    rw [initialTree] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨valid,rest⟩ := ok
    by_cases m : 1 ∈ w
    · simp only [m,ite_true,decide_eq_true_eq] at rest
      obtain ⟨q,plan,c⟩ := whole_path p r walk
      refine ⟨w,z,q,rfl,valid,.inl m,plan,?_⟩
      rw [Nat.mul_pow,List.length_append,Nat.pow_add]
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) (certified s p r).2)
      calc
        _ = (first w^4*credit s)*(4*q^4) := by ac_rfl
        _ ≤ (4*(8^4*scale^w.length))*(credit s*scale^z.length) :=
          Nat.mul_le_mul rest c
        _ = _ := by ac_rfl
    · simp only [m,ite_false,Bool.and_eq_true,decide_eq_true_eq] at rest
      cases z with
      | nil =>
        exact ⟨w,[],1,rfl,valid,.inr rfl,.empty,by simpa using rest.1⟩
      | cons b z =>
        obtain ⟨h,rng,rfl,v⟩ := walk
        have j := head_ok p r rng
        have good : initialTree n (head s h) (w++[rise s h]) = true := by
          rcases show h = 0 ∨ h = 1 by omega with rfl|rfl
          · exact rest.2.1
          · exact rest.2.2
        rw [show w++(rise s h::z) = (w++[rise s h])++z by simp]
        exact ih good j.1 j.2 v

theorem schedule (p : 0 < s) (q : s ≤ 18) (walk : Walk s w) : Schedule w :=
  startup (started s p q) p q walk

theorem actual_schedule (p : 0 < a) (t : Nat) : Schedule (history a t) :=
  schedule (first_pair a p).1 (first_pair a p).2 (honest_path a t p)

end DecimalSample
