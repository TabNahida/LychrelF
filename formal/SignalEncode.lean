import SignalAddress

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}

def beta : List Int → Int
  | [] => 1
  | d::w => if d=10 then 5*beta w else beta w

theorem beta_append (u v : List Int) : beta (u++v)=beta u*beta v := by
  induction u with
  | nil => simp [beta]
  | cons d w ih =>
    rw [List.cons_append,beta,beta,ih]; split <;> simp [Int.mul_assoc]

theorem denominator (n : Nat) : beta (rounds n)=B^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds,beta_append,ih,Int.pow_succ,Int.mul_comm,show beta block=B by decide +kernel]

def prepend (v : Nat) (p : Nat → Nat) : Nat → Nat
  | 0 => v
  | i+1 => p i

theorem wrap_bit (e : i≤1) (p' : Bits w p) : Bits (d::w) (prepend i p) := by
  intro j t
  cases j with
  | zero => exact e
  | succ j => exact p' j (by simpa using t)

def weight (a : Int) (p : Nat → Nat) (j : Nat) : Int := a*p j

/-- The freely chosen bit is read exactly before a flat step. At all other
positions choose the bit which makes the next state even. -/
theorem choose_bit (b : i<2^slots (d::w)) (h : k%2=1) (z : Int) :
    ∃ j v : Nat, v≤1 ∧ j<2^slots w ∧
      (if flat w then v+2*j else j)=i ∧ (¬flat w → 2 ∣ z+k*v) := by
  rw [slots] at b
  by_cases t : flat w
  · rw [ite_eq_left t,Nat.add_comm 1,Nat.pow_succ] at b
    exact ⟨i/2,i%2,by omega,by omega,by rw [ite_eq_left t];omega,fun e => False.elim (e t)⟩
  rw [ite_eq_right t] at b
  by_cases f : z%2=0
  · exact ⟨i,0,by omega,b,by rw [ite_eq_right t],by intro;simpa using (show 2∣z by omega)⟩
  exact ⟨i,1,by omega,b,by rw [ite_eq_right t],by intro;simp;omega⟩

theorem next_state (t : d=1 ∨ d=10) (e : ¬flat (d::w) → 2∣a) (o : k%2=1) :
    ∃ z h : Int, h%2=1 ∧ k*beta (d::w)=h*beta w ∧
      d*z*beta w=(d+1)*(a*beta (d::w)) := by
  rcases t with rfl|rfl
  · exact ⟨2*a,k,o,rfl,by rw [beta];simp;grind⟩
  have y := e (by simp [flat])
  obtain ⟨g,l⟩ := y
  exact ⟨11*g,5*k,by omega,by rw [beta];simp;grind,by rw [beta];simp;grind⟩

theorem manufacture (l : Light w) (o : k%2=1) (e : ¬flat w → 2∣a) (b : i<2^slots w) :
    ∃ p z, Bits w p ∧ code w p=i ∧
      Flow 0 w (weight (k*beta w) p) (a*beta w) (2*z) := by
  induction w generalizing k a i with
  | nil =>
    obtain ⟨z,r⟩ := e (by decide)
    change i<1 at b
    exact ⟨fun _ => 0,z,fun _ _ => Nat.zero_le _,show 0=i by omega,by simp [Flow,beta,r]⟩
  | cons d w ih =>
    obtain ⟨m,_,l⟩ := l
    obtain ⟨z,h,o,g,r⟩ := next_state m e o
    obtain ⟨j,v,f,t,q,y⟩ := choose_bit b o z
    obtain ⟨p,u,a',b',c'⟩ := ih l o y t
    refine ⟨prepend v p,u,wrap_bit f a',?_,?_⟩
    · rw [code,show more (prepend v p)=p from rfl,b'];exact q
    rw [g]
    refine ⟨(z+h*v)*beta w,⟨0,?_⟩,c'⟩
    change d*((z+h*v)*beta w)-(d+1)*(a*beta (d::w))-d*(h*beta w*v)=0*0
    grind

theorem build (n : Nat) (b : i<2^(32*n)) :
    ∃ p z, Tape n p ∧ code (rounds n) p=i ∧ Flow 0 (rounds n) (weight (B^n) p) 0 (2*z) := by
  rw [←capacity] at b
  obtain ⟨p,z,q,r,s⟩ := manufacture (limited n) (k:=1) (a:=0)
    (by decide) (by intro;omega) b
  rw [denominator,Int.one_mul,Int.zero_mul] at s
  exact ⟨p,z,fun j h => q j (by rw [len];exact h),r,s⟩

end DecimalSignal
