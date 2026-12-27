import VisitChain

/-! A nonpalindromic input cannot visit a palindrome at every
intermediate time before a shift. -/
namespace Visit
open Shift Middle PowerRoots
set_option maxHeartbeats 3200000
variable {b r x j t m k u v h l w f P : Nat} {hb : 1<b}

theorem zeroCarries (s : Schedule hb x r) (small : t<r)
    (pal : Ordinary.rev b (atTime b x (t+1))=atTime b x (t+1))
    (ok : j ≤ width hb x) : up hb x j t=0 ∧ down hb x j t=0 := by
  induction j with
  | zero => exact ⟨s.earlier t small,rfl⟩
  | succ j ih =>
    have hit : high hb (next b (atTime b x t)) j=low hb (next b (atTime b x t)) j := by
      unfold high low
      exact congrArg (fun a => atPos a j) ((Ordinary.palindrome hb _).mp pal.symm).symm
    obtain ⟨a,d⟩ := ih (by omega)
    have e := col hb (n:=atTime b x t) (j:=j) (by rw [s.widths _ (by omega)]; omega)
    simp only [s.earlier t small,Nat.add_zero,hit] at e
    unfold up at a ⊢
    unfold down at d ⊢
    unfold Col at e
    omega

def silent (hb : 1<b) (x r : Nat) :=
  ∀ j, j≤width hb x → code (up hb x j) r=0 ∧ code (down hb x j) r=0

theorem hush (s : Schedule hb x r) (pal : ∀ t, t<r →
    Ordinary.rev b (atTime b x (t+1))=atTime b x (t+1)) :
    silent hb x r := by
  intro j hj
  exact ⟨codeZero fun t lt => (zeroCarries s lt (pal t lt) hj).1,
         codeZero fun t lt => (zeroCarries s lt (pal t lt) hj).2⟩

theorem multiple (s : Schedule hb x r) (nil : silent hb x r) :
    b=2^r*(1+low hb x 0) := by
  have q := (firstPair s).1
  rw [(nil 1 (nonempty hb s.pos)).1,Nat.add_zero] at q
  exact q

theorem synchronized (size : 2 ≤ m) (baseeq : b=m*k)
    (step : Col b (m*w) u v h l j t) :
    u=l ∧ m*w+h=b*u+j ∧ m*w+v=b*u+t := by
  have gap : m*w+2≤b ∨ b≤m*w := by
    rcases Nat.lt_or_ge w k with q|q
    · have g := Nat.mul_le_mul_left m q
      rw [Nat.mul_succ] at g
      omega
    · exact Or.inr (by rw [baseeq];exact Nat.mul_le_mul_left m q)
  unfold Col at step
  have e : u=l := by omega
  rcases (show u=0 ∨ u=1 by omega) with y|y <;> rw [y] <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem aligned (s : Schedule hb x r) (nil : silent hb x r) (size : 2≤2^r)
    (ok : j<width hb x) :
    up hb x j r=down hb x (j+1) r ∧
    2^r*(high hb x j+low hb x j)+up hb x (j+1) r=b*up hb x j r+high hb x (j+1) ∧
    2^r*(high hb x j+low hb x j)+down hb x j r=b*up hb x j r+low hb (b*x) j := by
  have z := (history s ok (Nat.le_refl r)).total
  rw [(nil j (by omega)).1,(nil j (by omega)).2,(nil _ ok).1,(nil _ ok).2] at z
  simp only [Nat.add_zero,Nat.mul_zero] at z
  have q := lastColumn s ok
  rw [z] at q
  exact synchronized size (multiple s nil) q

def Agree (P h u : Nat) := ∃ a d, h+P*a = u+P*d

theorem together (g : Agree P h u) (z : Agree P l u) : Agree P (h+l) (2*u) := by
  obtain ⟨a,d,g⟩ := g
  obtain ⟨e,i,z⟩ := z
  refine ⟨a+e,d+i,?_⟩
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem refineDigit (g : Agree P w (2*u)) (e : Agree P k 2)
    (step : m*w+v=m*k*u+h) : Agree (m*P) h v := by
  obtain ⟨a,d,g⟩ := g
  obtain ⟨c,i,e⟩ := e
  have r := congrArg (m*·) g
  have s := congrArg (fun n => m*n*u) e
  refine ⟨a+i*u,d+c*u,?_⟩
  grind -verbose

def matching (hb : 1<b) (x r P : Nat) :=
  ∀ j, j≤width hb x →
    Agree P (high hb x j) (up hb x j r) ∧ Agree P (low hb (b*x) j) (down hb x j r)

theorem liftDigits (s : Schedule hb x r) (nil : silent hb x r) (size : 2≤2^r)
    (good : matching hb x r P) : matching hb x r (2^r*P) := by
  have sums (j : Nat) (lt : j<width hb x) :
      Agree P (high hb x j+low hb x j) (2*up hb x j r) := by
    have z := (good _ lt).2
    rw [lowMore hb s.pos,←(aligned s nil size lt).1] at z
    exact together (good j (by omega)).1 z
  have e := sums 0 (nonempty hb s.pos)
  rw [s.first,show up hb x 0 r=1 from s.last,Nat.mul_one] at e
  intro j hj
  constructor
  · cases j with
    | zero =>
      rw [s.first,show up hb x 0 r=1 from s.last]
      exact ⟨0,0,rfl⟩
    | succ j =>
      have z := (aligned s nil size hj).2.1
      conv at z => rhs; lhs; lhs; rw [multiple s nil]
      exact refineDigit (sums j hj) e z
  · by_cases lt : j<width hb x
    · have z := (aligned s nil size lt).2.2
      conv at z => rhs; lhs; lhs; rw [multiple s nil]
      exact refineDigit (sums j lt) e z
    rw [show j=width hb x by omega]
    have g : low hb (b*x) (width hb x)=1 := congrArg Cut.l (rightEnd s)
    have d : down hb x (width hb x) r=1 := congrArg Cut.v (rightEnd s)
    rw [g,d]
    exact ⟨0,0,rfl⟩

theorem tight (g : Agree P h u) (a : h<P) (d : u<P) : h=u := by
  obtain ⟨c,i,g⟩ := g
  have e := congrArg (·%P) g
  simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt d] using e

theorem powerOfTwo (s : Schedule hb x r) (nil : silent hb x r) (size : 2≤2^r) :
    b=2^(r+1) := by
  have bigEnough (k : Nat) : ∃ P, k<P ∧ matching hb x r P := by
    induction k with
    | zero =>
      refine ⟨1,by decide,?_⟩
      have g (a d : Nat) : Agree 1 a d := ⟨d,a,by omega⟩
      exact fun _ _ => ⟨g _ _,g _ _⟩
    | succ k ih =>
      obtain ⟨P,e,q⟩ := ih
      have f := Nat.mul_le_mul_right P size
      exact ⟨_,by omega,liftDigits s nil size q⟩
  obtain ⟨P,h,q⟩ := bigEnough b
  have g := (q 1 (nonempty hb s.pos)).2
  rw [lowMore hb s.pos 0,(nextBits s).2] at g
  have bound : low hb x 0 < b := small hb _ _
  have p := tight g (by omega) (by omega)
  rw [multiple s nil,p,Nat.pow_succ]

theorem every (hb : 1<b) (pos : 0<x) (delay : 0<r)
    (hit : Ordinary.orbit b x (r+1)=b*x) :
    (∀ t, t<r → Ordinary.rev b (atTime b x (t+1))=atTime b x (t+1)) ↔
    Ordinary.rev b x=x := by
  have s := schedule hb pos hit
  have eq := PalShift.criterion hb pos hit
  constructor
  · intro all
    have size : 2≤2^r := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤r from delay)
    exact eq.mpr (powerOfTwo s (hush s all) size)
  · intro pal t lt
    have q := eq.mp pal
    obtain ⟨_,bin⟩ := (PalShift.classification hb pos q).mp hit
    have le : 2^(t+1)<b := by
      rw [q,Nat.pow_succ]
      have g := Nat.pow_le_pow_right (show 0<2 by decide) (show t+1≤r by omega)
      have m := Nat.two_pow_pos r
      omega
    rw [atTime,PalShift.doubles pos pal bin (Nat.le_of_lt le)]
    exact PalShift.scale pos pal bin (Nat.two_pow_pos _) le

#print axioms every
end Visit
