import DecimalEnvelope

/-! Uniform time windows with distinct families of roots. The starting
width plays no role. A finite palindrome-free interval transfers only
the remaining number of verified additions. -/
namespace DecimalWindows
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalEnvelope
open DecimalLifespan (knee R)
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 600
variable {x n t b l d i j k K m r z I : Nat}

def length (n b : Nat) := 8*n+4*b+9

def Windowed (x k l : Nat) :=
  ∀ s, ∃ t f, s≤t ∧ t<s+l ∧ Family (O x t) k f

def squareLength (k : Nat) := 8*DecimalRoots.span (k+2)+17

theorem by_width (p : 0<x) (enough : DecimalRoots.span (k+2)≤r)
    (room : 2*DecimalRoots.span (k+2)+2≤W x+r) : Windowed x k (4*r+13) := by
  intro s
  let a := DecimalRoots.span (k+2)
  let y := O x s
  have pos : 0<y := ow _ s p
  have width : W x ≤ W y := (width_between x s).1
  obtain ⟨u,f,_,hi,h⟩ := wave (k:=k) pos (show 2*a+2≤W y+r by omega)
    (show W y+a≤W y+r by omega)
  have clock' := Spatial.rate pos u
  have c := (Spatial.credit_le (DecimalRead.A y)).1
  change u+4*W y+_ ≤ 4*W (O y u)+_ at clock'
  have e : O x (s+u)=O y u := VanLandingham.append_at ten rfl _
  refine ⟨s+u,f,by omega,?_,e.symm ▸ h⟩
  omega

theorem square (p : 0<x) (k : Nat) : Windowed x k (squareLength k) := by
  have w : 0<W x := by
    have e : x < 10^W x := Middle.within ten _
    by_cases q : W x=0
    · rw [q,Nat.pow_zero] at e; omega
    omega
  rw [squareLength,show 8*DecimalRoots.span (k+2)+17 =
       4*(2*DecimalRoots.span (k+2)+1)+13 by omega]
  exact by_width p (by omega) (by omega)

theorem window (p : 0<x) (big : 15≤K) (small : K<n)
    (count : k+3≤K) (test : Fits n b K d) : Windowed x k (length n b) := by
  intro s
  have a := ow _ s p
  obtain ⟨u,lim,h⟩ := clock a (2*n+1)
  have w : 0<W (O x s) := by
    have e : O x s < 10^W (O x s) := Middle.within ten _
    by_cases q : W (O x s)=0
    · rw [q,Nat.pow_zero] at e; omega
    omega
  unfold gains at h
  have width : 2*n+2≤W (O x (s+u)) := by
    rw [show O x (s+u)=O (O x s) u from VanLandingham.append_at ten rfl _]
    omega
  obtain ⟨v,f,le,fam⟩ := roots (ow _ _ p) width big small count test
  have e : O x (s+u+v)=O (O x (s+u)) v := VanLandingham.append_at ten rfl _
  exact ⟨s+u+v,f,by omega,by unfold length; omega,e.symm ▸ fam⟩

theorem strict (p : 0<x) (lt : i<j) : O x i<O x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have g : O x j < O x (j+1) := (Ordinary.increasing ten p j).2
    by_cases h : i=j
    · rwa [h]
    exact Nat.lt_trans (ih (by omega)) g

theorem separate {f g : Fin (2^k) → Nat} (p : 0<x) (a : Family (O x i) k f)
    (c : Family (O x j) k g) (lt : i<j) (v w : Fin (2^k)) : f v ≠ g w := by
  intro e
  have q := strict p (show i+1<j+1 by omega)
  rw [succ,succ,← (a.2 v).2.1,← (c.2 w).2.1,e] at q
  exact (Nat.lt_irrefl _) q

def Collection (x k l : Nat) (u : Nat → Nat) (f : Nat → Fin (2^k) → Nat) : Prop :=
  (∀ i, i*l≤u i ∧ u i<(i+1)*l ∧ Family (O x (u i)) k (f i)) ∧
  ∀ i j a c, f i a=f j c → i=j ∧ a=c

theorem blocks (p : 0<x) (h : Windowed x k l) :
    ∃ u f, Collection x k l u f := by
  have a (i : Nat) := h (i*l)
  let u i := Classical.choose (a i)
  have b₀ (i : Nat) := Classical.choose_spec (a i)
  let f i := Classical.choose (b₀ i)
  have h (i : Nat) : i*l≤u i ∧ u i<(i+1)*l ∧ Family (O x (u i)) k (f i) := by
    rw [Nat.succ_mul]
    exact Classical.choose_spec (b₀ i)
  have order {i j : Nat} (lt : i<j) : u i<u j := by
    have k' := Nat.mul_le_mul_right l (show i+1≤j by omega)
    exact Nat.lt_of_lt_of_le (h i).2.1 (Nat.le_trans k' (h j).1)
  refine ⟨u,f,h,?_⟩
  intro i j v w eq
  by_cases l₁ : i<j
  · exact False.elim (separate p (h i).2.2 (h j).2.2 (order l₁) _ _ eq)
  by_cases l₂ : j<i
  · exact False.elim (separate p (h j).2.2 (h i).2.2 (order l₂) _ _ eq.symm)
  have : i=j := by omega
  subst j
  exact ⟨rfl,(h i).2.2.1 _ _ eq⟩

theorem conditional (p : VanLandingham.Lychrel 10 x) (h : Windowed x k l) :
    ∃ u f, Collection x k l u f ∧ ∀ i a, Coded.Lychrel ten (f i a) := by
  obtain ⟨u,f,h⟩ := blocks p.1 h
  refine ⟨u,f,h,?_⟩
  intro i a
  have r := (h.1 i).2.2.2 a
  exact transfer p r.2.2 r.2.1

def Clear (x z : Nat) := ∀ j, 0<j → j≤z → O x j ≠ Ordinary.rev 10 (O x j)

theorem transfer_through (clear : Clear x z) {f : Fin (2^k) → Nat}
    (family : Family (O x t) k f) (a : Fin (2^k)) (u : Nat) (room : t+u≤z) :
    O (f a) u ≠ Ordinary.rev 10 (O (f a) u) := by
  have h := family.2 a
  cases u with
  | zero => exact Ne.symm h.2.2.2.1
  | succ u =>
    have eq : O (f a) 1 = O x (t+1) := h.2.1
    have l : O (f a) (1+u)=O (O x (t+1)) u := VanLandingham.append_at ten eq _
    have r : O x (t+1+u)=O (O x (t+1)) u := VanLandingham.append_at ten rfl _
    rw [show u+1=1+u by omega,l,←r]
    exact clear _ (by omega) (by omega)

theorem finite (p : 0<x) (clear : Clear x z) (h : Windowed x k l) :
    ∃ u f, Collection x k l u f ∧
      ∀ i a r, u i+r≤z → O (f i a) r ≠ Ordinary.rev 10 (O (f i a) r) := by
  obtain ⟨u,f,h⟩ := blocks p h
  exact ⟨u,f,h,fun i => transfer_through clear (h.1 i).2.2⟩

theorem example196 : Windowed 196 350 996897 := by
  exact square (by decide) 350

theorem after_million (x : Nat) (p : 0<x) (w : 249004≤W x) :
    Windowed x 496 996021 :=
  by_width (k:=496) (r:=249002) p (by decide) (by
    have q : DecimalRoots.span (496+2)=249002 := by decide
    omega)

theorem move_clear (clear : Clear x z) (room : t+r≤z) :
    Clear (O x t) r := by
  intro i ip ir
  have eq : O x (t+i) = O (O x t) i := VanLandingham.append_at ten rfl _
  rw [← eq]
  exact clear _ (by omega) (by omega)

theorem families74 (p : 0<x) (clear : Clear x 150000000) :
    ∃ u f, Collection (O x 1000000) 496 996021 u f ∧
      ∀ i, i<74 → ∀ a r, r≤75294447 →
        O (f i a) r ≠ Ordinary.rev 10 (O (f i a) r) := by
  have w : 249004≤W (O x 1000000) := by
    have h := Spatial.rate p 1000000
    have c := (Spatial.credit_le (DecimalRead.A x)).1
    change 1000000+4*W x+_ ≤ 4*W (O x 1000000)+_ at h
    omega
  have q := ow x 1000000 p
  obtain ⟨u,f,h,c⟩ := finite q (move_clear clear (by decide : 1000000+149000000≤150000000))
    (after_million _ q w)
  refine ⟨u,f,h,?_⟩
  intro i il a r rl
  have lim := (h.1 i).2.1
  exact c i a r (by omega)

#print axioms families74
#print axioms after_million
#print axioms square
#print axioms example196
#print axioms finite
#print axioms window
#print axioms conditional
end DecimalWindows
