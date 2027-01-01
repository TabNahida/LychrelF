import SampleTree

/-! A width path is allowed to choose the next incoming top carry anew
at each step. This includes every genuine path starting at a positive
decimal integer. -/
namespace DecimalSample

open Middle (pair upper next low high)

def Walk : Nat → Bits → Prop
  | _, [] => True
  | s, b::w => ∃ h, h ≤ 1 ∧ b = rise s h ∧ Walk (head s h) w

def history (a : Nat) : Nat → Bits
  | 0 => []
  | t+1 => upper ten a 0 :: history (next 10 a) t

theorem first_pair (a : Nat) (pos : 0 < a) :
    0 < pair ten a 0 ∧ pair ten a 0 ≤ 18 := by
  have := Middle.leading ten pos
  have : low ten a 0 < 10 := Middle.small ten _ _
  have : high ten a 0 < 10 := Middle.small ten _ _
  unfold pair
  omega

theorem head_step (a : Nat) (pos : 0 < a) :
    upper ten a 0 = rise (pair ten a 0) (upper ten a 1) ∧
    pair ten (next 10 a) 0 = head (pair ten a 0) (upper ten a 1) := by
  have w : 0 < Middle.width ten a := by
    have d := Middle.within ten a
    apply Classical.byContradiction
    intro r
    rw [show Middle.width ten a = 0 by omega,Nat.pow_zero] at d
    omega
  have lo := Middle.low_column ten a 0
  rw [show Middle.lower ten a 0 = 0 from rfl] at lo
  have hi := Middle.high_column ten a 0 w
  simp only [Nat.zero_add] at hi
  have : low ten (next 10 a) 0 < 10 := Middle.small ten _ _
  have : high ten (next 10 a) (upper ten a 0) < 10 := Middle.small ten _ _
  have r : upper ten a 0 = rise (pair ten a 0) (upper ten a 1) := by
    unfold rise
    omega
  refine ⟨r,?_⟩
  unfold head
  rw [← r]
  change low ten (next 10 a) 0 + high ten (next 10 a) 0 = _
  rcases Middle.bit ten (n:=a) (j:=0) with f|f
  · simp only [f,ite_true] at *
    omega
  · have := (Middle.grows ten a pos).2 f
    rw [ite_eq_right (by omega)]
    omega

theorem honest_path (a t : Nat) (pos : 0 < a) :
    Walk (pair ten a 0) (history a t) := by
  induction t generalizing a with
  | zero => trivial
  | succ t ih =>
    rw [history,Walk]
    have k := head_step a pos
    refine ⟨upper ten a 1,Middle.bit_bound ten _ _,k.1,?_⟩
    rw [← k.2]
    exact ih _ (by unfold next; omega)

theorem head_ok {s h : Nat} (p : 0 < s) (q : s ≤ 18) (r : h ≤ 1) :
    0 < head s h ∧ head s h ≤ 18 := by
  unfold head rise
  split <;> omega

/-- The numerator is normalized by 1000 raised to the number of bits. -/
inductive Plan : Bits → Nat → Prop
  | empty : Plan [] 1
  | block {w : Bits} : 0 < price w → Plan w (price w*1000^(w.length-1))
  | append {x y : Bits} {a b : Nat} : Plan x a → Plan y b → Plan (x++y) (a*b)

theorem offered (n : Nat) (w : Bits) (p : 0 < offer n w) : Plan w (offer n w) := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact Plan.empty
    | cons x xs => simp [offer] at p
  | succ n ih =>
    cases w with
    | nil => exact Plan.empty
    | cons x xs =>
      let z := x::xs
      rw [offer] at p ⊢
      have ht := (Nat.pos_of_mul_pos_left p)
      have h := Plan.append (Plan.block (Nat.pos_of_mul_pos_right
        (Nat.pos_of_mul_pos_right p))) (ih (z.drop (pick z)) ht)
      rw [List.take_append_drop] at h
      exact h

end DecimalSample
