import SampleTrace

/-! After the first increase in width, the alternating sum on *every*
interior interval is fixed modulo eleven by the values at its two cuts. -/
namespace DecimalSample

def advance (x : Row) (a : Tape) (e i : Nat) : Nat :=
  (if e = 0 then 2*a i + x.c i + x.h i
    else x.q (i-1) + x.c i + x.h (i-1)) % 11

def label (x : Strip) (g : Tape) : Nat → Tape
  | 0 => fun _ => 0
  | t+1 => advance (x t) (label x g t) (g t)

def Fits (x : Row) (a : Tape) (i : Nat) := (a i + a (i+1)) % 11 = x.q i % 11

variable {x y : Row} {n t l r p q i e : Nat}

theorem flat_fit {a : Tape} (v : Step x y n 0)
    (f : i < n) (h : Fits x a i) : Fits y (advance x a 0) i := by
  have := v.low i f
  have := v.high i f
  have eq := v.join i f
  rw [Nat.add_zero] at eq
  unfold Fits at *
  simp only [advance,ite_true]
  omega

theorem new_fit (v : Step x y n 1) (a : Tape) (f : i < n) (s : 0 < i) :
    Fits y (advance x a 1) i := by
  have := v.low i f
  have hi := v.high (i-1) (by omega)
  rw [Nat.sub_add_cancel s] at hi
  have g := v.join (i-1) (by omega)
  rw [Nat.sub_add_cancel s] at g
  unfold Fits
  simp only [advance,ite_eq_right (show (1:Nat) ≠ 0 by decide),Nat.add_sub_cancel]
  omega

theorem tag_local {x' y' : Row} {a b : Tape}
    (v : Step x x' n e) (u : Step y y' n e)
    (h : Solid x y n l r) (prev : ∀ j, l ≤ j → j ≤ r+1 → a j = b j)
    (start : l < i) (stop : i ≤ r+e) :
    advance x a e i = advance y b e i := by
  have bit := v.bit
  have c := (low_match v.toValid u.toValid h.same h.inRange h.lhs
    (i:=i-1) (by omega) (by omega)).1
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at c
  unfold advance
  by_cases eq : e = 0
  · have d := (high_match v.toValid u.toValid h.same h.inRange h.rhs
      (i:=i) (by omega) (by omega)).1
    rw [ite_eq_left eq,ite_eq_left eq,prev i (by omega) (by omega),c,d]
  · have d := (high_match v.toValid u.toValid h.same h.inRange h.rhs
      (i:=i-1) (by omega) (by omega)).1
    simp only [ite_eq_right eq,c,d,h.same (i-1) (by omega) (by omega)]

variable {s z : Strip} {g a b : Tape}

theorem Gate.tags (A : Gate s n g t a b) (v : Runs s n g t) (u : Runs z n g t)
    (p : Agree (s 0) (z 0) (a 0) (b 0)) (d : i ≤ t)
    (left : a i ≤ l) (right : l ≤ b i+1) : label s g i l = label z g i l := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    rw [label,label]
    have k := A.shrink i d
    exact tag_local (v _ d) (u _ d) (A.confirm v u p (by omega))
      (fun j x y => ih (by omega) x y) (Nat.lt_of_lt_of_le k.lo left)
      (Nat.le_trans right k.hi)

theorem label_fit (v : Runs s n g t) (f : i < n) (pos : 0 < i)
    (past : ∃ k, k < t ∧ g k = 1) : Fits (s t) (label s g t) i := by
  induction t with
  | zero => obtain ⟨_,f,_⟩ := past;omega
  | succ t ih =>
    have step := v t (Nat.lt_succ_self _)
    rw [label]
    by_cases h : g t = 0
    · rw [h] at step ⊢
      apply flat_fit step f
      apply ih v.drop
      obtain ⟨k,o,e⟩ := past
      have : k ≠ t := by intro r;subst k;omega
      exact ⟨k,by omega,e⟩
    · have := step.bit
      have a : g t = 1 := by omega
      rw [a] at step ⊢
      exact new_fit step _ f pos

/-- Store the residue shifted by six. The involution on the stored
values is then i ↦ 10 - i. -/
theorem encoded (u v q : Nat) (h : (u+v)%11 = q%11) :
    ((u+6)%11 + (v+6)%11)%11 = (q+1)%11 := by omega

end DecimalSample
