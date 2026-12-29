import DecimalSequence

namespace DecimalPanel
open DecimalStrip (Gate Cell ten W cut factor O)
set_option maxHeartbeats 1500000
variable {x y i j k n a b c f h l t u v : Nat}

/-- The two cuts of one column at one step. -/
structure Record where
  d : Nat
  left : Gate
  right : Gate

def Fits (r : Record) (a b : Nat) : Prop :=
  (r.d=1 ∨ r.d=10) ∧ r.left.good r.d ∧ r.right.good r.d ∧
  ∃ h l, Cell r.d r.left r.right a h l ∧ b=h+l

variable {r : Record} {T : Nat → Record} {p q : Nat → Nat}

theorem Fits.bounds (e : Fits r a b) : a≤18 ∧ b≤18 := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_⟩,_⟩ := e
  omega

def Close (m a b : Nat) := a≤b+m ∧ b≤a+m

theorem decrease (s : Fits r a b) (t : Fits r c f)
    (e : Close i b f) (h : i<2*(j+1)) (_g : i≤10 ∨ 10≤j) : Close j a c := by
  obtain ⟨p,_,_,_,_,⟨_,_,_,w₁,_⟩,_⟩ := s
  obtain ⟨_,_,_,_,_,⟨_,_,_,w₂,_⟩,_⟩ := t
  unfold Close at *
  rcases p with m|m <;> rw [m] at w₁ w₂ <;> omega

def Window (T : Nat → Record) (i n : Nat) (p : Nat → Nat) :=
  ∀ j, j<n → Fits (T (i+j)) (p j) (p (j+1))

theorem five (s : Window T i 5 p) (t : Window T i 5 q) : p 0=q 0 := by
  have h (j) (e : j<5) := And.intro (s j e) (t j e)
  obtain ⟨s₄,t₄⟩ := h 4 (by decide)
  have p₄ : Close 10 (p 4) (q 4) := decrease s₄ t₄
    (i:=18) (by have := s₄.bounds; have := t₄.bounds; unfold Close; omega) (by decide)
    (.inr (by decide))
  have p₃ : Close 5 (p 3) (q 3) := decrease (s 3 (by decide)) (t 3 (by decide)) p₄
    (by decide) (.inl (by decide))
  have p₂ : Close 2 (p 2) (q 2) := decrease (s 2 (by decide)) (t 2 (by decide)) p₃
    (by decide) (.inl (by decide))
  have p₁ : Close 1 (p 1) (q 1) := decrease (s 1 (by decide)) (t 1 (by decide)) p₂
    (by decide) (.inl (by decide))
  have p₀ : Close 0 (p 0) (q 0) := decrease (s 0 (by decide)) (t 0 (by decide)) p₁
    (by decide) (.inl (by decide))
  exact Nat.le_antisymm p₀.1 p₀.2

theorem Window.front (s : Window T i 6 p) : Window T i 5 p :=
  fun j h => s _ (by omega)

def dropOne (p : Nat → Nat) (j : Nat) := p (j+1)

theorem Window.tail (s : Window T i 6 p) : Window T (i+1) 5 (dropOne p) := by
  intro j h
  rw [show i+1+j=i+(j+1) by omega]
  exact s (j+1) (by omega)

theorem six (T : Nat → Record) :
    (∀ i, ∃ p, Window T i 6 p) ↔ ∃ p : Nat → Nat, ∀ i, Fits (T i) (p i) (p (i+1)) := by
  constructor
  · intro h
    let q i := Classical.choose (h i)
    have y i : Window T i 6 (q i) := Classical.choose_spec (h i)
    refine ⟨fun i => q i 0,fun i => ?_⟩
    have e : q i 1=q (i+1) 0 := five (y i).tail (y (i+1)).front
    change Fits (T i) (q i 0) (q (i+1) 0)
    rw [←e]
    exact y i 0 (by decide)
  rintro ⟨p,h⟩ i
  exact ⟨fun j => p (i+j),fun j _ => h _⟩

end DecimalPanel
