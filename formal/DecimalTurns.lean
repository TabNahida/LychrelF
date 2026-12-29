import SignalStencil

namespace DecimalSignal
set_option maxHeartbeats 5000000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}
variable {s₀ s₁ : Int} {u₀ u₁ : Nat → Nat}

def word (n : Nat) (p : Nat → Nat → Bool) := fold n (woven p)

theorem blocks (h : i<53*n) : (rounds n)[i]?=block[i%53]? := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [rounds]
    by_cases l : i<53
    · rw [List.getElem?_append_left (show i<block.length from l),show i%53=i by omega]
    rw [List.getElem?_append_right (show block.length≤i from Nat.le_of_not_lt l),
      show block.length=53 from rfl,ih (by omega),show (i-53)%53=i%53 by omega]

theorem woven_turn (p : Nat → Nat → Bool) (i : Nat) (g : block[i%53]?=some 10) :
    i%53+1<53 ∧ woven p (i+1)+woven p i=1 := by
  obtain ⟨m,k⟩ := pattern_turn (p (i/53)) (by omega) g
  unfold woven
  rw [show (i+1)/53=i/53 by omega, show (i+1)%53=i%53+1 by omega]
  exact ⟨m,k⟩

theorem word_turn (n : Nat) (p : Nat → Nat → Bool) : Turns (2*n) (word n p) := by
  intro i h g
  have k : block[i%53]?=some 10 := by
    unfold mode at g
    rw [blocks (by omega),List.getElem?_eq_getElem (by
      change i%53<53;omega)] at g
    rw [List.getElem?_eq_getElem]
    · simp only [Option.getD_some] at g
      exact congrArg some (by omega)
    change i%53<53; omega
  obtain ⟨m,r⟩ := woven_turn p i k
  by_cases l : i<53*n
  · have f : i+1<53*n := by omega
    simp [word,fold,l,f,r]
  have j : block[(i-53*n)%53]?=some 10 := by
    rwa [show (i-53*n)%53=i%53 by omega]
  have v := (woven_turn p (i-53*n) j).2
  simp only [word,fold,l,show ¬ i+1<53*n by omega,↓reduceIte,
    show i+1-53*n=i-53*n+1 by omega]
  omega

theorem projected (n : Nat) (p : Nat → Nat → Bool) (a : j<n) (b : i∈positions) :
    word n p (53*j+i)=(p j i).toNat := by
  have y : i<53 := by simp [positions] at b;omega
  simp [word,fold,woven,show 53*j+i<53*n by omega,show (53*j+i)/53=j by omega,
    show (53*j+i)%53=i by omega,picked _ b]

/-- All eleven chosen bits in every block can vary independently under
the necessary turn rule. The construction concerns local histories. -/
theorem full_eleven (n : Nat) (p q : Nat → Nat → Bool) :
    Tape (2*n) (word n p) ∧ Turns (2*n) (word n p) ∧
    (∀ j, j<n → ∀ i∈positions, word n p (53*j+i)=(p j i).toNat) ∧
    ∀ m, Bez m (K n) → passes (2*n) m (word n p) (word n q) :=
  ⟨fold_valid (woven_tape n p),word_turn n p,fun _ a _ b => projected n p a b,
    fun _ e => folded_split (woven_tape n p) (woven_tape n q) (woven_split p q n) e⟩

/-- For real inputs equality at eleven positions per first-half block is
enough, provided that the closed congruence test also succeeds. -/
theorem actual_eleven {x y j k : Nat} (p : 0<n) (p₁ : 0<x) (p₂ : 0<y)
    (r₁ : j<DecimalStrip.W x) (r₂ : k<DecimalStrip.W y)
    (a₁ : Tape (2*n) q₁) (a₂ : Tape (2*n) q₂)
    (s₁ : Observes (2*n) x j q₁ q₁) (s₂ : Observes (2*n) y k q₂ q₂)
    (f : passes (2*n) (8*N n) q₁ q₂) :
    (∃ q, Stripe (2*n) q₁ q₂ q) ↔ Fields n q₁ q₂ := by
  constructor
  · rintro ⟨q,t⟩
    intro r a i b
    have h : i<53 := by simp [positions] at b;omega
    exact (identical (by omega) t).1 _ (by omega)
  intro h
  have v := eleven p a₁ a₂ (real_turns p₁ (by omega) s₁) (real_turns p₂ (by omega) s₂) f h
  exact ⟨_,realize a₁ v⟩

theorem sample_gap :
    Observes 2 first 79 left left ∧ Observes 2 second 79 right right ∧
    passes 2 (8*N 1) left right ∧
    (∀ i∈positions, left i ≠ right i ↔ i=51) ∧ ¬ ∃ q, Stripe 2 left right q := by
  refine ⟨first_reading,second_reading,separates.mpr (disjoint (by decide)),?_,rejects⟩
  intro i h
  have l : i<53 := by simp [positions] at h;omega
  rw [mismatch i (by omega)]
  omega

end DecimalSignal
