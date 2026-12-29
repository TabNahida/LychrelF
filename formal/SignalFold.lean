import SignalEncode
import SignalUpper

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}

theorem Flow.addScaled (h : Flow 0 w x a b) (p : Flow 0 w y t₁ t₂) (r s : Int) :
    Flow 0 w (fun i => r*x i+s*y i) (r*a+s*t₁) (r*b+s*t₂) := by
  induction w generalizing a t₁ x y with
  | nil => unfold Flow at h p ⊢; rw [h,p]
  | cons d w ih =>
    obtain ⟨g,⟨u,l⟩,e⟩ := h
    obtain ⟨f,⟨v,z⟩,t⟩ := p
    exact ⟨r*g+s*f,⟨0,by grind⟩,ih e t⟩

theorem Flow.byUnit (h : Flow 0 w (fun i => k*x i) a b) (e : Bez m k) (c : Int) :
    ∃ t, Flow m w (fun i => c*x i) (t*a) (t*b) := by
  obtain ⟨u,v,e⟩ := e
  refine ⟨c*v,?_⟩
  induction w generalizing a x with
  | nil => unfold Flow at h ⊢; rw [h]
  | cons d w ih =>
    obtain ⟨g,⟨_,l⟩,f⟩ := h
    exact ⟨c*v*g,⟨-(c*d*u*x 0),by grind⟩,ih (x:=rest x) f⟩

theorem Flow.negative (h : Flow m w x a b) :
    Flow m w (fun i => -x i) (-a) (-b) := by
  induction w generalizing a x with
  | nil => unfold Flow at h ⊢; rw [h]
  | cons d w ih =>
    obtain ⟨g,⟨k,l⟩,e⟩ := h
    exact ⟨-g,⟨-k,by grind⟩,ih e⟩

theorem beside_five (p : d=1 ∨ d=10) (n : Nat) : Bez (d+1) (B^n) := by
  have g : Bez (d+1) 5 := by
    rcases p with rfl|rfl
    · exact ⟨3,-1,by decide⟩
    exact ⟨1,-2,by decide⟩
  exact ((g.sym.pow 21).pow n).sym

/-- Divide out the odd denominator accumulated by the forward encoder.
Use the equations backwards, where 2 and 11 are units at 5. -/
theorem remove_scale (g : Alphabet w)
    (h : Flow 0 w (fun i => B^n*x i) a (B^n*b)) :
    ∃ r, a=B^n*r ∧ Flow 0 w x r b := by
  induction w generalizing a x with
  | nil => exact ⟨b,h,rfl⟩
  | cons d w ih =>
    obtain ⟨k,⟨u,l⟩,f⟩ := h
    obtain ⟨t,r,e⟩ := ih (x:=rest x) (fun i h => g i (List.mem_cons_of_mem _ h)) f
    have dvd : B^n ∣ (d+1)*a := ⟨d*t-d*x 0,by grind⟩
    obtain ⟨y,p⟩ := (beside_five (g d List.mem_cons_self) n).cancel dvd
    have nz : B^n ≠ 0 := by
      have v : 0<B^n := Int.pow_pos (by decide)
      omega
    refine ⟨y,p,t,⟨0,?_⟩,e⟩
    apply Int.eq_of_mul_eq_mul_left nz
    grind

theorem multiplier (n : Nat) :
    Quiet 0 (rounds n) (2*B^n) (2*A^n) := by
  induction n with
  | zero => rw [Int.pow_zero,Int.pow_zero];rfl
  | succ n ih =>
    have o : Quiet 0 block (2*B) (2*A) := quiet (by decide +kernel)
    have i := scale o 0 (B^n)
    have j := scale ih 0 A
    rw [Int.mul_right_comm 2 (B^n) A] at j
    rw [rounds,Int.pow_succ,Int.pow_succ,Int.mul_comm (B^n),←Int.mul_assoc,←Int.mul_assoc]
    exact i.append j

def Encoded (n : Nat) (p : Nat → Nat) :=
  ∃ z, Flow 0 (rounds n) (weight (B^n) p) 0 (2*z)

/-- A sign reversal after half a period places all differences in the new
part of the odd quotient. -/
def Split (n : Nat) (q₁ q₂ : Nat → Nat) :=
  ∃ s, Flow 0 (rounds n) (fun j => B^n*diff q₁ q₂ j) 0 (2*s)

theorem swing_split (a : Split n q₁ q₂) :
    ∃ t, Flow 0 (rounds n) (fun i => K n*diff q₁ q₂ i) t (-t) := by
  obtain ⟨s,h⟩ := a
  have step := h.addScaled (multiplier n) (K n) (-s)
  have whole : Flow 0 (rounds n) (fun i => B^n*(K n*diff q₁ q₂ i))
      (B^n*(-(2*s))) (B^n*(2*s)) := by
    rw [show B^n*(-(2*s))=K n*0+ -s*(2*B^n) by grind,
      show B^n*(2*s)=K n*(2*s)+ -s*(2*A^n) by unfold K;grind]
    apply step.change
    intro i _;grind
  obtain ⟨z,e,k⟩ := remove_scale (x:=fun i => K n*diff q₁ q₂ i) (safe n).modes whole
  have nz : B^n ≠ 0 := by
    have v : 0<B^n := Int.pow_pos (by decide); omega
  have y := Int.eq_of_mul_eq_mul_left nz e
  exact ⟨z,by rw [←y] at k ⊢;rw [Int.neg_neg];exact k⟩

theorem split_encoded (a : Encoded n q₁) (b : Encoded n q₂) : Split n q₁ q₂ := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,l⟩ := b
  have t := h.addScaled l 1 (-1)
  refine ⟨r-s,?_⟩
  rw [show 2*(r-s)=1*(2*r)+ -1*(2*s) by grind]
  apply t.change
  intro i _; unfold diff weight;grind

theorem swing (a : Encoded n q₁) (b : Encoded n q₂) :
    ∃ t, Flow 0 (rounds n) (fun i => K n*diff q₁ q₂ i) t (-t) :=
  swing_split (split_encoded a b)

end DecimalSignal
