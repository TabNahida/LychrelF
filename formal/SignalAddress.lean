import DecimalSignal

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}

/-- The block starts with a gain, including across the temporal seam. -/
def flat (w : List Int) : Prop := w.headD 10=1
instance (w : List Int) : Decidable (flat w) := inferInstanceAs (Decidable (w.headD 10=1))

def slots : List Int → Nat
  | [] => 0
  | _::w => if flat w then 1+slots w else slots w

def more (p : Nat → Nat) (i : Nat) := p (i+1)

def code : List Int → (Nat → Nat) → Nat
  | [],_ => 0
  | _::w,p => if flat w then p 0+2*code w (more p) else code w (more p)

def Bits (w : List Int) (p : Nat → Nat) := ∀ i, i<w.length → p i≤1

theorem Bits.beginning (a : Bits (d::w) p) : p 0≤1 := a _ (by simp)
theorem Bits.rest (a : Bits (d::w) p) : Bits w (more p) := by
  intro i h; exact a (i+1) (by simpa using h)

theorem range (a : Bits w p) : code w p < 2^slots w := by
  induction w generalizing p with
  | nil => exact Nat.zero_lt_one
  | cons d w ih =>
    have t := a.beginning
    have y := ih a.rest
    rw [code,slots]
    split
    · rw [Nat.add_comm 1,Nat.pow_succ]; omega
    exact y

theorem code_congr (e : ∀ j, j<w.length → q₁ j=q₂ j) :
    code w q₁=code w q₂ := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons d w ih =>
    have g : code w (more q₁)=code w (more q₂) :=
      ih (fun i k => e (i+1) (by simpa using k))
    rw [code,code,g,e 0 (by simp)]

theorem seam (u : List Int) (n : Nat) :
    flat (u++rounds n) ↔ flat u := by
  cases u with
  | nil => cases n <;> simp [flat,rounds,block]
  | cons => rfl

theorem slots_append (u : List Int) (n : Nat) :
    slots (u++rounds n)=slots u+slots (rounds n) := by
  induction u with
  | nil => simp [slots]
  | cons d w ih =>
    simp only [List.cons_append,slots,ih,seam]
    split <;> omega

theorem capacity (n : Nat) : slots (rounds n)=32*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds,slots_append,ih,show slots block=32 by decide +kernel];omega

/-- The exponent required at the first step equals the maximum excess of
gains over flats in a prefix, allowing a final demand of one bit. -/
def demand : List Int → Nat
  | [] => 1
  | d::w => if d=10 then demand w+1 else demand w-1

def Light : List Int → Prop
  | [] => True
  | d::w => (d=1 ∨ d=10) ∧ demand (d::w)≤3 ∧ Light w

def light : List Int → Bool
  | [] => true
  | d::w => decide ((d=1 ∨ d=10) ∧ demand (d::w)≤3) && light w

theorem light_ok (e : light w=true) : Light w := by
  induction w with
  | nil => trivial
  | cons d w ih =>
    rw [light,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨e.1.1,e.1.2,ih e.2⟩

theorem demand_append (e : demand v=1) (u : List Int) :
    demand (u++v)=demand u := by
  induction u with
  | nil => exact e
  | cons d w ih => rw [List.cons_append,demand,demand,ih]

theorem Light.extend (a : Light u) (b : Light v) (e : demand v=1) :
    Light (u++v) := by
  induction u with
  | nil => exact b
  | cons d w ih =>
    obtain ⟨m,t,c⟩ := a
    have h := demand_append e (d::w)
    rw [List.cons_append] at h
    exact ⟨m,Nat.le_trans (Nat.le_of_eq h) t,ih c⟩

theorem initial (n : Nat) : demand (rounds n)=1 := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [rounds,demand_append h]
    decide +kernel

theorem limited (n : Nat) : Light (rounds n) := by
  induction n with
  | zero => trivial
  | succ n h => exact (light_ok (w:=block) (by decide +kernel)).extend h (initial n)

end DecimalSignal
