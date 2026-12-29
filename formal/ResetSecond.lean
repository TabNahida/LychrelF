import ResetDigit

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}

theorem edge0 (s : Step 10 1 5 r 15 y) : 5≤y := by
  obtain ⟨o,e,⟨_,_⟩,⟨_,_⟩,_,_,_,_,⟨_,_,_,h,l⟩,⟨_,_,_,m,n⟩,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem edge1 (s : Step 1 0 15 r 10 y) (a : 5≤r) : 9≤y := by
  obtain ⟨o,e,⟨_,_⟩,⟨_,_⟩,_,_,_,_,⟨_,_,_,h,l⟩,⟨_,_,_,m,n⟩,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem edge2 (s : Step 1 0 10 r 0 y) (a : 9≤r) : y=9 := by
  obtain ⟨o,e,⟨_,_⟩,⟨_,_⟩,_,_,_,_,⟨_,_,_,h,l⟩,⟨_,_,_,m,n⟩,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem edge3 (s : Step 1 1 0 9 1 y) : y=18 := by
  obtain ⟨o,e,⟨_,_⟩,⟨_,_⟩,_,_,_,_,⟨_,_,_,h,l⟩,⟨_,_,_,m,n⟩,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem edge4 (s : Step 1 1 1 18 q y) : q=4 ∧ 16≤y := by
  obtain ⟨o,e,⟨_,_⟩,⟨_,_⟩,_,_,_,_,⟨_,_,_,h,l⟩,⟨_,_,_,m,n⟩,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem edge5 (s : Step 10 1 4 r 14 y) (a : 16≤r) : 11≤y := by
  obtain ⟨o,e,⟨_,_⟩,⟨_,_⟩,_,_,_,_,⟨_,_,_,h,l⟩,⟨_,_,_,m,n⟩,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem edge6 (s : Step 1 0 14 r q y) (a : 11≤r) : q=9 := by
  obtain ⟨o,e,⟨_,_⟩,⟨_,_⟩,_,_,_,_,⟨_,_,_,h,l⟩,⟨_,_,_,m,n⟩,_,_⟩ := s
  simp only [neutral] at h l
  omega

theorem locked {a b c e f g h i x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Nat}
    (s₀ : Step 10 1 a x₁ b x₂) (s₁ : Step 1 0 b x₂ c x₃)
    (s₂ : Step 1 0 c x₃ e x₄) (s₃ : Step 1 1 e x₄ f x₅)
    (s₄ : Step 1 1 f x₅ g x₆) (s₅ : Step 10 1 g x₆ h x₇)
    (s₆ : Step 1 0 h x₇ i x₈) (hi : i≤9) : i=9 := by
  by_cases w : i=9
  · exact w
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_,_,rfl⟩ :=
    firstColumn s₀ s₁ s₂ s₃ s₄ s₅ s₆ (by omega)
  have ha := edge0 s₀
  have hb := edge1 s₁ ha
  have hc := edge2 s₂ hb
  subst x₄
  have he := edge3 s₃
  subst x₅
  obtain ⟨rfl,hf⟩ := edge4 s₄
  have hg := edge5 s₅ hf
  exact edge6 s₆ hg

end DecimalReset
