import SignalTracker

namespace DecimalSignal
set_option maxHeartbeats 5000000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}
variable {s₀ s₁ : Int} {u₀ u₁ : Nat → Nat}

def Pace (w : List Int) (u : Nat → Nat) :=
  ∀ i, i<w.length → w[i]?=some 10 → u (i+1)+u i=1

def Fields (n : Nat) (u v : Nat → Nat) :=
  ∀ j, j<n → ∀ i∈positions, u (53*j+i)=v (53*j+i)

def jump (p : Nat → Nat) (j : Nat) := p (j+53)

theorem Pace.front (f : Pace (block++w) p) : Pace block p := by
  intro i h e
  apply f i (by rw [List.length_append];omega)
  rwa [List.getElem?_append_left h]

theorem Pace.back (f : Pace (block++w) p) : Pace w (jump p) := by
  intro i h e
  have b : block.length=53 := rfl
  have u := f (i+53) (by rw [List.length_append,b];omega)
  rw [List.getElem?_append_right (by omega),b,show i+53-53=i by omega] at u
  unfold jump
  rw [show i+1+53=i+53+1 by omega]
  exact u e

theorem Bits.back (f : Bits (block++w) p) : Bits w (jump p) := by
  intro i h
  exact f (i+53) (by rw [List.length_append,show block.length=53 from rfl];omega)

theorem Bits.front (f : Bits (block++w) p) : Bits block p := by
  intro i h;exact f i (by rw [List.length_append];omega)

theorem Fields.after (g : Fields (n+1) q₁ q₂) : Fields n (jump q₁) (jump q₂) := by
  intro j h i r
  unfold jump
  rw [show 53*j+i+53=53*(j+1)+i by omega]
  exact g (j+1) (by omega) i r

theorem first_pace (g : Turns (2*n) p) : Pace (rounds n) p := by
  intro i b h
  have t := b
  rw [len] at b
  apply g i (by omega)
  unfold mode
  rw [doubled,List.getElem?_append_left t,h];rfl

theorem first_mem (e : 2∣a) : (a%8,2,false)∈start8 := by simp [start8];omega

theorem eleven_one (p₁ : Pace block q₁) (p₂ : Pace block q₂)
    (a₁ : Bits block q₁) (a₂ : Bits block q₂)
    (f : Flow 8 block (forcing q₁ q₂) a b) (z : 2∣b)
    (e : ∀ i ∈ positions, q₁ i=q₂ i) : ∀ i, i<53 → q₁ i=q₂ i := by
  have rule : TraceRules block 0 (diff q₁ q₂) := by
    intro j h
    have v := a₁ j h
    have u := a₂ j h
    unfold diff
    refine ⟨by omega,?_,?_⟩
    · intro g
      have := p₁ j h g; have := p₂ j h g
      omega
    intro k
    rw [Nat.zero_add] at k
    rw [e j k];omega
  have y := even_start (w:=block.tail) f
  have v := (certify block_safe.modes verified rule f (first_mem y) (.inl rfl) z).2
  intro i h
  have zero := v i h
  unfold diff at zero;omega

theorem eleven_all (p₁ : Pace (rounds n) q₁) (p₂ : Pace (rounds n) q₂)
    (a₁ : Bits (rounds n) q₁) (a₂ : Bits (rounds n) q₂)
    (f : Flow 8 (rounds n) (forcing q₁ q₂) a b) (z : 2∣b)
    (e : Fields n q₁ q₂) : Matches n q₁ q₂ := by
  induction n generalizing a q₁ q₂ with
  | zero => intro i h; omega
  | succ n ih =>
    rw [rounds] at p₁ p₂ a₁ a₂ f
    obtain ⟨c,m,t⟩ := f.split
    have v : 2∣c := by
      cases n with
      | zero => change c=b at t; rw [t];exact z
      | succ n => exact even_start (w:=(rounds (n+1)).tail) t
    have first := eleven_one p₁.front p₂.front a₁.front a₂.front m v
      (by simpa using e 0 (by omega))
    have more := ih p₁.back p₂.back a₁.back a₂.back t e.after
    intro i h
    by_cases y : i<53
    · exact first i y
    have u := more (i-53) (by omega)
    simpa only [jump,show i-53+53=i by omega] using u

theorem eleven (p : 0<n) (a₁ : Tape (2*n) q₁) (a₂ : Tape (2*n) q₂)
    (p₁ : Turns (2*n) q₁) (p₂ : Turns (2*n) q₂)
    (f : passes (2*n) (8*N n) q₁ q₂) (e : Fields n q₁ q₂) :
    Matches (2*n) q₁ q₂ := by
  obtain ⟨a,t⟩ := f.weaker (Int.dvd_mul_right _ _)
  rw [doubled] at t
  obtain ⟨b,v,i⟩ := t.split
  have z : 2∣b := by
    cases n with
    | zero => omega
    | succ n => exact even_start (w:=(rounds (n+1)).tail) i
  have y := eleven_all (first_pace p₁) (first_pace p₂)
    (bits_halves a₁).1 (bits_halves a₂).1 v z e
  apply upper p a₁ a₂ f
  exact code_congr (fun j h => y j (by rw [len] at h;exact h))

end DecimalSignal
