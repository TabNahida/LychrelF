import SignalUnits

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

/-- One modulus for the entire system. Zero denotes the integer equations.
The unknown at a vertex is the opposite sum minus nine. -/
def Flow (m : Int) : List Int → (Nat → Int) → Int → Int → Prop
  | [],_,p,q => p=q
  | d::w,x,p,q => ∃ z, m ∣ d*z-(d+1)*p-d*x 0 ∧ Flow m w (rest x) z q

theorem Flow.append (l : Flow m u x a b) (r : Flow m v (skip u.length x) b c) :
    Flow m (u++v) x a c := by
  induction u generalizing a x with
  | nil => unfold Flow at l; subst a; exact r
  | cons d u ih =>
    obtain ⟨t,h,f⟩ := l
    have e : skip u.length (rest x)=skip (d::u).length x := by
      funext j; simp [skip,rest,Nat.add_assoc]
    exact ⟨t,h,ih f (by rw [e]; exact r)⟩

theorem Flow.split (l : Flow m (u++v) x a c) :
    ∃ b, Flow m u x a b ∧ Flow m v (skip u.length x) b c := by
  induction u generalizing a x with
  | nil => exact ⟨a,rfl,l⟩
  | cons d u ih =>
    obtain ⟨t,h,f⟩ := l
    obtain ⟨b,i,j⟩ := ih f
    have e : skip u.length (rest x)=skip (d::u).length x := by
      funext j; simp [skip,rest,Nat.add_assoc]
    exact ⟨b,⟨t,h,i⟩,by rw [←e]; exact j⟩

theorem Flow.change (l : Flow m w x a b) (r : ∀ i, i<w.length → x i=y i) :
    Flow m w y a b := by
  induction w generalizing a x y with
  | nil => exact l
  | cons d w ih =>
    obtain ⟨t,h,f⟩ := l
    rw [r 0 (by simp)] at h
    exact ⟨t,h,ih f (fun i l => r (i+1) (by simpa using l))⟩

theorem Flow.transfer (l : Flow m w x a b) :
    m ∣ D w*b-H w*a-score w x := by
  induction w generalizing a x with
  | nil => unfold Flow at l; simp [D,H,score,l]
  | cons d w ih =>
    obtain ⟨t,⟨u,h⟩,f⟩ := l
    obtain ⟨v,z⟩ := ih f
    exact ⟨H w*u+d*v,by rw [D,H,score]; grind⟩

abbrev Quiet (m : Int) (w : List Int) (a b : Int) :=
  Flow m w (fun _ => 0) a b

theorem scale (p : Quiet 0 w a b) (m k : Int) : Quiet m w (a*k) (b*k) := by
  induction w generalizing a with
  | nil => change a=b at p; rw [p]; rfl
  | cons d w ih =>
    obtain ⟨t,l,h⟩ := p
    simp only [Int.zero_dvd,Int.mul_zero,Int.sub_zero] at l
    exact ⟨t*k,⟨0,by grind⟩,ih h⟩

def follows : List Int → Int → Int → Bool
  | [],a,b => decide (a=b)
  | d::w,a,b => decide (d ∣ (d+1)*a) && follows w ((d+1)*a/d) b

theorem quiet (p : follows w a b=true) : Quiet 0 w a b := by
  induction w generalizing a with
  | nil => exact of_decide_eq_true (p:=a=b) p
  | cons d w ih =>
    rw [follows,Bool.and_eq_true,decide_eq_true_eq] at p
    refine ⟨_,?_,ih p.2⟩
    rw [Int.mul_comm,Int.ediv_mul_cancel p.1]; simp

def F : Int := 10*2^11*11^20

theorem factor_F : 11*F=10*A := by decide +kernel

theorem unit_F (p : 0<n) : Bez F (K n) :=
  ((unit_two p).times ((unit_A p).times (unit_B p))).of_dvd (by decide +kernel)

theorem suffix : Quiet 0 block.tail B F :=
  quiet (by decide +kernel)

theorem one : Quiet 0 block (F*B) (F*A) := by
  have u := scale suffix 0 A
  refine ⟨B*A,⟨0,?_⟩,u⟩
  change 10*(B*A)-(10+1)*(F*B)-10*0=0*0
  decide +kernel

theorem quiet_rounds (n : Nat) : Quiet 0 (rounds n) (F*B^n) (F*A^n) := by
  induction n with
  | zero => rw [Int.pow_zero,Int.pow_zero]; rfl
  | succ n ih =>
    have i := scale one 0 (B^n)
    have j := scale ih 0 A
    rw [Int.mul_right_comm F (B^n) A] at j
    rw [rounds,Int.pow_succ,Int.pow_succ,Int.mul_comm (B^n),
      ← Int.mul_assoc,← Int.mul_assoc]
    exact i.append j

theorem tail_rounds (n : Nat) :
    Quiet 0 (rounds (n+1)).tail (B^(n+1)) (F*A^n) := by
  rw [Int.pow_succ,Int.mul_comm]
  exact (scale suffix 0 (B^n)).append (quiet_rounds n)

end DecimalSignal
