import SignalPalette

namespace DecimalSignal
set_option maxHeartbeats 5000000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}
variable {s₀ s₁ : Int} {u₀ u₁ : Nat → Nat}

/-- The value only supplies a candidate. The audit also checks every
division, the complete equation and evenness at exit. -/
def finish : List Int → (Nat → Int) → Int → Int
  | [],_,a => a
  | d::w,x,a => finish w (rest x) (((d+1)*a+d*x 0)/d)

def multiple (x : Nat → Int) (i : Nat) := B*x i

def Ready (x : Nat → Int) := ∃ z, Flow 0 block (multiple x) 0 (2*z)

theorem generator (e : j∈positions) : Ready (stencil j) := by
  have c : positions.all (fun i =>
      let x := multiple (stencil i)
      audit block x 0 (2*(finish block x 0/2)))=true := by decide +kernel
  exact ⟨_,audit_ok (List.all_eq_true.mp c _ e)⟩

theorem combine (p q : Nat → Bool) {l : List Nat} (h : ∀ i∈l,i∈positions) :
    Ready (fun j => tally p q j l) := by
  induction l with
  | nil =>
    refine ⟨0,?_⟩
    rw [Int.mul_zero]
    apply zero_flow
    intro i _
    simp [multiple,tally]
  | cons d w ih =>
    obtain ⟨a,r⟩ := generator (h d List.mem_cons_self)
    obtain ⟨b,s⟩ := ih (fun i e => h i (List.mem_cons_of_mem _ e))
    have f := r.addScaled s (coeff p q d) 1
    refine ⟨coeff p q d*a+b,?_⟩
    rw [show 2*(coeff p q d*a+b)=coeff p q d*(2*a)+1*(2*b) by grind]
    rw [Int.mul_zero,Int.mul_zero,Int.add_zero] at f
    apply f.change
    intro i _
    simp only [multiple,tally];grind

theorem letters (p q : Nat → Bool) : Ready (diff (pattern p) (pattern q)) := by
  obtain ⟨a,h⟩ := combine p q (l:=positions) (fun _ e => e)
  exact ⟨a,h.change (fun _ e => by rw [multiple,multiple,expand p q e])⟩

def woven (p : Nat → Nat → Bool) (i : Nat) := pattern (p (i/53)) (i%53)

theorem woven_tape (n : Nat) (p : Nat → Nat → Bool) : Tape n (woven p) :=
  fun _ _ => pattern_bit _ _

theorem woven_split (p q : Nat → Nat → Bool) (n : Nat) :
    Split n (woven p) (woven q) := by
  induction n generalizing p q with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨a,k⟩ := letters (p 0) (q 0)
    obtain ⟨b,t⟩ := ih (fun i => p (i+1)) (fun i => q (i+1))
    have f := k.addScaled k (B^n) 0
    have g := (multiplier n).addScaled t a B
    refine ⟨a*A^n+B*b,?_⟩
    rw [rounds]
    apply Flow.append (b:=B^n*(2*a)+0*(2*a))
    · rw [Int.mul_zero,Int.mul_zero,Int.add_zero] at f
      apply f.change
      intro i h
      have m : i<53 := h
      simp only [multiple,diff,woven,show i/53=0 by omega,show i%53=i by omega,
        Int.pow_succ,Int.mul_assoc]
      grind
    rw [show B^n*(2*a)+0*(2*a)=a*(2*B^n)+B*0 by grind,
      show 2*(a*A^n+B*b)=a*(2*A^n)+B*(2*b) by grind]
    apply g.change
    intro i _
    simp only [skip,woven,diff,show block.length=53 from rfl,show (i+53)/53=i/53+1 by omega,
      show (i+53)%53=i%53 by omega,Int.pow_succ]
    grind

end DecimalSignal
