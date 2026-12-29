import SignalOrbit

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}

/-- Two columns extending inwards from a neutral cut. -/
def Step (d b q r x y : Nat) : Prop :=
  ∃ a e : Gate, a.good d ∧ e.good d ∧
    ∃ h l m n, Cell d (neutral d b) a q h l ∧
      Cell d a e r m n ∧ x=h+l ∧ y=m+n

theorem f0 (s : Step 1 0 q r x y) (a : x≠9) :
    10≤q ∧ 2*q≤x+20 ∧ x+19≤2*q := by
  obtain ⟨o,e,⟨_,_⟩,_,_,_,_,_,⟨_,_,_,h,l⟩,_,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem f1 (s : Step 1 1 q r x y) (a : x≠9) :
    q≤8 ∧ 2*q+1≤x ∧ x≤2*q+2 := by
  obtain ⟨o,e,⟨_,_⟩,_,_,_,_,_,⟨_,_,_,h,l⟩,_,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem g1 (s : Step 10 1 q r x y) (a : x≠9) :
    q≤8 ∧ x=q+10 := by
  obtain ⟨o,e,⟨_,_⟩,_,_,_,_,_,⟨_,_,_,h,l⟩,_,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem side (s : Step d 1 q r x y) (c : d=1 ∨ d=10) : q≤9 := by
  obtain ⟨o,e,⟨_,_⟩,_,_,_,_,_,⟨_,_,_,h,l⟩,_,_,_⟩ := s
  rcases c with rfl|rfl <;> simp only [neutral] at h l <;> omega

theorem firstColumn {a b c e f g h i x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Nat}
    (s₀ : Step 10 1 a x₁ b x₂) (s₁ : Step 1 0 b x₂ c x₃)
    (s₂ : Step 1 0 c x₃ e x₄) (s₃ : Step 1 1 e x₄ f x₅)
    (s₄ : Step 1 1 f x₅ g x₆) (s₅ : Step 10 1 g x₆ h x₇)
    (s₆ : Step 1 0 h x₇ i x₈) (hi : i<9) :
    a=5 ∧ b=15 ∧ c=10 ∧ e=0 ∧ f=1 ∧ 3≤g ∧ g≤4 ∧ h=g+10 := by
  have t₆ := f0 s₆ (by omega)
  have t₅ := g1 s₅ (by omega)
  have t₄ := f1 s₄ (by omega)
  have t₃ := f1 s₃ (by omega)
  have t₂ := f0 s₂ (by omega)
  have t₁ := f0 s₁ (by omega)
  have t₀ := g1 s₀ (by omega)
  omega

end DecimalReset
