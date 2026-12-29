import StripStep

/-! Two matching boundary histories, with one or more gains.
The equations between successive gains force all intervening pairs. -/
namespace DecimalStrip
set_option maxHeartbeats 1400000
variable {s m r t : Gate} {u v w z : Pair} {d n : Nat}

def Track (D : Nat → Nat) (X Y : Nat → Pair) (j : Nat) : Prop :=
  (D j = 1 ∨ D j = 10) ∧ Together (D j) (X j) (X (j+1)) (Y j) (Y (j+1))

theorem maintain {D : Nat → Nat} {X Y : Nat → Pair} {j : Nat}
    (step : Track D X Y j)
    (a : Compatible (X j) (Y j)) :
    Compatible (X (j+1)) (Y (j+1)) ∧ Separate (X (j+1)) (Y (j+1)) := by
  obtain ⟨b,h⟩ := step
  rcases b with e|e <;> rw [e] at h
  · exact ordinary_output h a
  · exact gain_output h

theorem forced {D : Nat → Nat} {X Y : Nat → Pair} (j n : Nat)
    (steps : ∀ i, j ≤ i → i ≤ j+n → Track D X Y i)
    (g : D (j+n)=10) (a : Compatible (X j) (Y j)) (b : Separate (X j) (Y j)) :
    X j=Y j := by
  induction n generalizing j with
  | zero =>
    have t := (steps j (by omega) (by omega)).2
    rw [Nat.add_zero] at g
    rw [g] at t
    exact gain_input t a b
  | succ n ih =>
    have t := steps j (by omega) (by omega)
    have h := t.2
    rcases t.1 with e|e <;> rw [e] at h
    · obtain ⟨c,d⟩ := maintain t a
      exact ordinary_input h (ih (j+1) (fun i l r => steps i (by omega) (by omega))
        (by rw [show j+1+n=j+(n+1) by omega,g]) c d)
    · exact gain_input h a b

theorem between {D : Nat → Nat} {X Y : Nat → Pair} {j n : Nat}
    (steps : ∀ i, j ≤ i → i ≤ j+1+n → Track D X Y i)
    (first : D j = 10) (last : D (j+1+n) = 10) :
    X (j+1)=Y (j+1) := by
  have h := (steps j (by omega) (by omega)).2
  rw [first] at h
  obtain ⟨c,d⟩ := gain_output h
  exact forced (j+1) n (fun i l r => steps i (by omega) r) last c d

/-- Finite periods only. No path outside the stated interval is needed. -/
theorem closed {D : Nat → Nat} {X Y : Nat → Pair} {p j : Nat}
    (steps : ∀ i, i<p → Track D X Y i)
    (px : X p = X 0) (py : Y p = Y 0)
    (early : j<p) (g : D j=10) :
    ∀ i, i≤p → X i=Y i := by
  have endkey (i : Nat) (lo : j<i) (hi : i≤p) :
      Compatible (X i) (Y i) ∧ Separate (X i) (Y i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      obtain h|h : j=i ∨ j<i := by omega
      · subst i
        have e := (steps j early).2
        rw [g] at e
        exact gain_output e
      · exact maintain (steps i (by omega)) (ih h (by omega)).1
  have key := endkey p early (by omega)
  rw [px,py] at key
  have zero := forced (D:=D) (X:=X) (Y:=Y) 0 j
    (fun i _ hi => steps i (by omega)) (by rw [Nat.zero_add,g]) key.1 key.2
  intro i hi
  induction i with
  | zero => exact zero
  | succ i ih =>
    obtain ⟨b,s,m,r,t,a,c⟩ := steps i (by omega)
    rw [←ih (by omega)] at c
    exact (deterministic b a c).2

theorem middle {D : Nat → Nat} {X Y : Nat → Pair} {p j : Nat}
    (steps : ∀ i, i<p → Track D X Y i)
    (px : X p = X 0) (py : Y p = Y 0) (early : j<p) (g : D j=10)
    {i : Nat} (hi : i<p)
    (a : Move (D i) s m t (X i) (X (i+1))) (c : Move (D i) s r t (Y i) (Y (i+1))) :
    m=r := by
  rw [←closed steps px py early g i (by omega)] at c
  exact (deterministic (steps i hi).1 a c).1

end DecimalStrip
