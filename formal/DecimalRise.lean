import DecimalMaximum

/-!
A shorter predecessor starts the output with 1. After removing that 1,
the high digit of the next pair of the intermediate word is already
known. Record it alongside the two carry bits.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1500000

def Tail (s : Cut) (x : D) (y : W) :=
  ∃ v, y=x::v ∧ Arrives s v

def Step (s : Cut) (x : D) (q : Nat) (b : D) (t : Cut) (a : D) :=
  x.val+b.val=q ∧ ∃ u, Column s t u a.val b.val

theorem choice {s t v : Cut} {x a b c d : D} {q : Nat}
    (e : Step s x q b t a) (f : Step s x q d v c)
    (bit : t.hi = v.hi) : b=d ∧ t=v ∧ a=c := by
  obtain ⟨p,r,u⟩ := e
  obtain ⟨w,l,z⟩ := f
  have h := t.bits
  have j := v.bits
  unfold Column at *
  have same : t.lo=v.lo := by omega
  have a' : t=v := by cases t <;> cases v <;> simp [Cut.lo,Cut.hi] at bit same ⊢
  exact ⟨Fin.ext (by omega),a',Fin.ext (by omega)⟩

theorem parity {s t : Cut} {x a b : D} {q : Nat} (e : Step s x q b t a)
    (p : t.hi ≠ s.hi ∨ t.hi=t.lo) :
    a.val+t.lo+s.lo+x.val=q+t.hi+s.hi := by
  obtain ⟨d,r,c⟩ := e
  have := s.bits
  have := t.bits
  unfold Column at c
  omega

theorem peelOne {s : Cut} {z : Option D} {qs : List Nat} {q : Nat} {x : D} {y : W}
    (p : Profile z (q::qs) y) (r : Tail s x y) :
    ∃ (b : D) (w : W), y = wrap x w b ∧ x.val+b.val=q ∧
      Profile z qs w ∧ Arrives s (w++[b]) := by
  cases p with
  | shell a b m =>
    obtain ⟨u,e,c⟩ := r
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨_,_,rfl,rfl,m,c⟩

theorem peelMore {s : Cut} {z : Option D} {qs : List Nat} {q : Nat} {x : D} {y : W}
    (p : Profile z (q::qs) y) (r : Tail s x y)
    (nonempty : 0 < span (middle z) qs) :
    ∃ b t a w, y=wrap x w b ∧ Step s x q b t a ∧ Profile z qs w ∧ Tail t a w := by
  obtain ⟨b,w,rfl,sum,prof,arr⟩ := peelOne p r
  have h := profileWidth prof
  cases w with
  | nil => simp at h; omega
  | cons a u =>
    change Arrives s (wrap a u b) at arr
    obtain ⟨t,r,col,rest⟩ := peelStep arr
    exact ⟨b,t,a,_,rfl,⟨sum,r,col⟩,prof,u,rfl,rest⟩

theorem parityEnd {s : Cut} {x a : D} {q : Nat} {y : W}
    (p : Profile (some a) [q] y) (r : Tail s x y) :
    (a.val+s.lo+s.hi+x.val)%2=q%2 := by
  obtain ⟨b,t,c,w,_,e,prof,v⟩ := peelMore p r (by simp [span,middle])
  cases prof with
  | center =>
    obtain ⟨u,h,rest⟩ := v
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    have d : t.hi=t.lo := by
      simpa [accepts] using (fits t none).mp rest
    have := parity e (Or.inr d)
    omega

theorem uniqueLast {s : Cut} {z : Option D} {x : D} {q : Nat} {u v : W}
    (p : Profile z [q] u) (r : Tail s x u)
    (p' : Profile z [q] v) (r' : Tail s x v) : u=v := by
  obtain ⟨a,w,rfl,h,i,_⟩ := peelOne p r
  obtain ⟨b,y,rfl,k,j,_⟩ := peelOne p' r'
  cases i; cases j
  rw [show a=b from Fin.ext (by omega)]

theorem endTwo {s : Cut} {x : D} {p q : Nat} {y : W}
    (u : Profile none [p,q] y) (v : Tail s x y) :
    ∃ (b a d z : D) (t : Cut), y=wrap x [a,d] b ∧ Step s x p b t a ∧
      a.val+d.val=q ∧ 2*z.val+t.lo = 10*t.hi+d.val := by
  obtain ⟨b,t,a,w,rfl,e,pr,ta⟩ := peelMore u v (by simp [span,middle])
  obtain ⟨d,m,rfl,sum,r,arr⟩ := peelOne pr ta
  cases r
  change Arrives t [d] at arr
  obtain ⟨l,len,eq⟩ := arr
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [mirrorSum,List.reverse_singleton,one,List.length_singleton,Nat.pow_one] at eq
  exact ⟨b,a,d,c,t,rfl,e,sum,by omega⟩

theorem uniqueTwo {s : Cut} {x : D} {p q : Nat} {u v : W}
    (a : Profile none [p,q] u) (b : Tail s x u)
    (c : Profile none [p,q] v) (d : Tail s x v) : u=v := by
  obtain ⟨b₁,a₁,d₁,z₁,t₁,rfl,e₁,i₁,j₁⟩ := endTwo a b
  obtain ⟨b₂,a₂,d₂,z₂,t₂,rfl,e₂,i₂,j₂⟩ := endTwo c d
  have bits : t₁.hi=t₂.hi := by
    obtain ⟨h₁,w₁,C₁⟩ := e₁
    obtain ⟨h₂,w₂,C₂⟩ := e₂
    have diff : a₁.val+t₂.hi+10*t₂.lo = a₂.val+t₁.hi+10*t₁.lo := by
      unfold Column at *
      omega
    clear C₁ C₂ h₁ h₂
    cases t₁ <;> cases t₂ <;>
      simp only [Cut.hi,Cut.lo] at diff j₁ j₂ ⊢ <;> omega
  obtain ⟨rfl,_,rfl⟩ := choice e₁ e₂ bits
  rw [show d₁=d₂ from Fin.ext (by omega)]

#print axioms uniqueTwo
#print axioms parityEnd
end DecimalAncestor.Rise
