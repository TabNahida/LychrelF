import SignalParity

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}

def back (n : Nat) (p : Nat → Nat) (j : Nat) := p (j+53*n)

theorem bits_halves (a : Tape (2*n) p) :
    Bits (rounds n) p ∧ Tape n (back n p) := by
  constructor
  · intro j t; rw [len] at t;exact a j (by omega)
  intro j t;exact a _ (by omega)

theorem code_range (a : Tape (2*n) p) : code (rounds n) p < 2^(32*n) := by
  rw [←capacity]
  exact range (bits_halves a).1

theorem parity (p : 0<n) (a₁ : Tape (2*n) q₁) (a₂ : Tape (2*n) q₂)
    (f : passes (2*n) 8 q₁ q₂) (c : code (rounds n) q₁=code (rounds n) q₂) :
    Matches n q₁ q₂ := by
  obtain ⟨a,f⟩ := f
  rw [doubled] at f
  obtain ⟨b,i,j⟩ := f.split
  have y {x : Nat → Int} {a b : Int} (t : Flow 8 (rounds n) x a b) : 2∣a := by
    cases n with
    | zero => omega
    | succ n => exact even_start (w:=(rounds (n+1)).tail) t
  have k := scan (bits_halves a₁).1 (bits_halves a₂).1 (limited n) i
    (by rw [initial]; exact y i) (y j) c
  intro m h; exact k m (by rw [len];exact h)

theorem old (p : 0<n) (a₁ : Tape (2*n) q₁) (a₂ : Tape (2*n) q₂)
    (f : passes (2*n) (N n) q₁ q₂) (c : Matches n q₁ q₂) :
    Matches n (back n q₁) (back n q₂) := by
  obtain ⟨a,f⟩ := f
  rw [doubled] at f
  obtain ⟨b,i,j⟩ := f.split
  obtain ⟨r,e⟩ := i.transfer
  obtain ⟨s,g⟩ := j.transfer
  have y : Silent (rounds n) (forcing q₁ q₂) := by
    intro k h; rw [len] at h; simp [forcing,diff,c k h]
  rw [zero_score y] at e
  rw [len] at g
  change _ - score (rounds n) (forcing (back n q₁) (back n q₂))=_ at g
  rw [charge] at g
  have z := det n
  apply (exact_test p (bits_halves a₁).2 (bits_halves a₂).2).mp
  apply (primitive p).cancel
  exact ⟨-(r+s+C^n*(a+b)),by grind⟩

theorem passes.weaker (f : passes n m q₁ q₂) (e : k ∣ m) :
    passes n k q₁ q₂ := by
  obtain ⟨s,t⟩ := f
  exact ⟨s,t.weaken e⟩

/-- Inside one old congruence class, just 32n bits of the first
53n-bit half already identify the entire 106n-bit word. -/
theorem upper (p : 0<n) (a₁ : Tape (2*n) q₁) (a₂ : Tape (2*n) q₂)
    (f : passes (2*n) (8*N n) q₁ q₂) (c : code (rounds n) q₁=code (rounds n) q₂) :
    Matches (2*n) q₁ q₂ := by
  have i := parity p a₁ a₂ (f.weaker (Int.dvd_mul_right _ _)) c
  have j := old p a₁ a₂ (f.weaker (Int.dvd_mul_left _ _)) i
  intro k h
  by_cases m : k<53*n
  · exact i k m
  have y := j (k-53*n) (by omega)
  simpa only [back,show k-53*n+53*n=k by omega] using y

end DecimalSignal
