import SignalAddress

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}

theorem Flow.weaken (p : Flow m w x a b) (e : k ∣ m) : Flow k w x a b := by
  induction w generalizing a x with
  | nil => exact p
  | cons d w ih =>
    obtain ⟨z,s,t⟩ := p
    exact ⟨z,Int.dvd_trans e s,ih t⟩

theorem even_start (p : Flow 8 (10::w) x a b) : 2∣a := by
  obtain ⟨z,h,_⟩ := p
  have := Int.emod_eq_zero_of_dvd h
  omega

theorem even_end (p : Flow 8 w x a b) (end' : 2∣b) (h : ¬flat w) (s : Light w) :
    2∣a ∧ 0<demand w := by
  cases w with
  | nil => unfold Flow at p; subst a; exact ⟨end',Nat.zero_lt_one⟩
  | cons d w =>
    obtain ⟨mode,_,_⟩ := s
    rcases mode with rfl|rfl
    · exact False.elim (h rfl)
    exact ⟨even_start p,by simp [demand]⟩

theorem carry_bits (p : d=1 ∨ d=10) (f : 8∣d*b-(d+1)*a-d*(11*k))
    (e : (2 : Int)^demand (d::w) ∣ a)
    (y : demand (d::w)≤3) (g : demand w≤3) :
    (2 : Int)^demand w ∣ b-11*k := by
  have t := Int.emod_eq_zero_of_dvd f
  rw [demand] at e y
  rcases p with rfl|rfl <;>
    rcases (show demand w=0 ∨ demand w=1 ∨ demand w=2 ∨ demand w=3 by omega)
      with l|l|l|l <;>
    simp only [l,↓reduceIte,show (1:Int)≠10 by decide] at e y ⊢ <;>
    simp [Int.pow_succ] at e y ⊢ <;> omega

theorem code_step (a : Bits (d::w) q₁) (b : Bits (d::w) q₂)
    (c : code (d::w) q₁=code (d::w) q₂) :
    code w (more q₁)=code w (more q₂) ∧ (flat w → q₁ 0=q₂ 0) := by
  have u := a.beginning
  have v := b.beginning
  rw [code,code] at c
  split at c
  · exact ⟨by omega,fun _ => by omega⟩
  exact ⟨c,by intro h; contradiction⟩

/-- When the free positions agree, each remaining bit is set by the
even entrance condition at the next gain. -/
theorem scan (a₁ : Bits w q₁) (a₂ : Bits w q₂) (l : Light w)
    (f : Flow 8 w (forcing q₁ q₂) a b)
    (start : (2 : Int)^demand w ∣ a) (finish : 2∣b)
    (e : code w q₁=code w q₂) :
    ∀ j, j<w.length → q₁ j=q₂ j := by
  induction w generalizing a q₁ q₂ with
  | nil => simp
  | cons d w ih =>
    obtain ⟨m,y,r⟩ := l
    obtain ⟨s,f,g⟩ := f
    obtain ⟨v,o⟩ := code_step a₁ a₂ e
    have bounds : demand w≤3 := by
      cases w with
      | nil => decide
      | cons => exact r.2.1
    have pay := carry_bits (w:=w) (k:=diff q₁ q₂ 0) m f start y bounds
    have h : q₁ 0=q₂ 0 := by
      by_cases p : flat w
      · exact o p
      obtain ⟨c,z⟩ := even_end g finish p r
      have k : (2 : Int) ∣ (2 : Int)^demand w := by
        rw [show demand w=demand w-1+1 by omega,Int.pow_succ]; simp
      have b := Int.dvd_trans k pay
      have t₁ := a₁.beginning
      have t₂ := a₂.beginning
      unfold diff at b
      omega
    have next : (2 : Int)^demand w ∣ s := by simpa [diff,h] using pay
    intro j bound
    cases j with
    | zero => exact h
    | succ j => exact ih a₁.rest a₂.rest r g next v j (by simpa using bound)

end DecimalSignal
