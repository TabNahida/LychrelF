import MersenneAll

/-! The input of a shift is palindromic exactly when the radix itself
equals 2 raised to the delay. Every digit must then be zero or one. -/
namespace PalShift
open Shift Middle PowerRoots ColumnTape
set_option maxHeartbeats 2800000
variable {b r x j i : Nat} {hb : 1<b}

def clean (hb : 1<b) (x r i : Nat) :=
  code (up hb x i) r=0 ∧ code (down hb x i) r=0 ∧
  up hb x i r=high hb x i ∧ down hb x i r=low hb (b*x) i

theorem step (s : Schedule hb x r) (p : b=2^(r+1)) (hi : i<width hb x)
    (h : clean hb x r i) :
    clean hb x r (i+1) ∧ high hb x i=low hb x i ∧ low hb x i≤1 := by
  obtain ⟨a,f,u,v⟩ := h
  have c := history s hi (Nat.le_refl r)
  have g := c.bounds
  have t := c.total
  have z := (c.stuck a).1 f
  rw [a,z,f,Nat.add_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at t
  have k := lastColumn s hi
  rw [u,v] at k
  unfold Col at k
  rw [Nat.pow_succ'] at p
  have w : (high hb x i=0 ∧ pair hb (atTime b x r) i=0 ∧ down hb x (i+1) r=0) ∨
      (high hb x i=1 ∧ pair hb (atTime b x r) i=b ∧ down hb x (i+1) r=1) := by omega
  have m := Nat.two_pow_pos r
  unfold clean
  rw [lowMore hb s.pos]
  rcases w with ⟨j,l,_⟩|⟨j,l,_⟩
  · rw [j,l,Nat.zero_add] at t
    have n := Nat.mul_eq_zero.mp (by omega : 2^r*low hb x i=0)
    omega
  · rw [j,l,Nat.mul_add,Nat.mul_one] at t
    have l1 : low hb x i≤1 := by
      by_cases a : 2≤low hb x i
      · have := Nat.mul_le_mul_left (2^r) a;omega
      omega
    have n : low hb x i=1 := by
      by_cases e : low hb x i=0
      · rw [e,Nat.mul_zero] at t;omega
      omega
    rw [n,Nat.mul_one] at t
    omega

def binary (hb : 1<b) (x : Nat) := ∀ i, i<width hb x → low hb x i≤1

theorem bits (s : Schedule hb x r) (p : b=2^(r+1)) :
    Ordinary.rev b x=x ∧ binary hb x := by
  have h (i : Nat) (hi : i≤width hb x) : clean hb x r i := by
    induction i with
    | zero =>
      have l := leftEnd s
      unfold here A at l
      simp only [Cut.mk.injEq] at l
      unfold clean;omega
    | succ i ih =>
      exact (step s p (i:=i) (by omega) (ih (by omega))).1
  have e := fun i (hi : i<width hb x) => (step s p hi (h _ (by omega))).2
  refine ⟨?_,fun i hi => (e i hi).2⟩
  rw [←opposite hb]
  exact (equal (b:=b) (d:=width hb x) (u:=high hb x) (v:=low hb x)
    (fun i hi => (e i hi).1)).trans (represent hb x)

theorem power (s : Schedule hb x r) (pal : Ordinary.rev b x=x) : b=2^(r+1) := by
  have w := (Ordinary.palindrome hb x).mp pal.symm
  have l (i : Nat) : low hb x i=high hb x i := by
    unfold low high
    exact congrArg (fun t => atPos t i) w
  obtain ⟨size,bound,f,h⟩ := firstPair s
  rw [l 0,s.first,Nat.mul_comm (2^r)] at size
  have z : code (up hb x 1) r=0 := by
    by_cases len : 1<width hb x
    · have e := history s len (Nat.le_refl r)
      rw [l 1] at e
      rcases (show high hb x 1=0 ∨ high hb x 1=1 by omega) with g|g
      · exact (e.small (by omega) f (by omega)).1
      · exact (e.two f (by omega) (by omega)).1
    have d := nonempty hb s.pos
    have i := rightEnd s
    rw [show width hb x=1 by omega] at i
    exact congrArg Cut.a i
  rw [Nat.pow_succ']
  omega

theorem scale (pos : 0<x) (pal : Ordinary.rev b x=x) (bin : binary hb x) (small : 0<j)
    (fit : j<b) : Ordinary.rev b (j*x)=j*x := by
  let d := width hb x
  let u := fun i => j*low hb x i
  have w := (Ordinary.palindrome hb x).mp pal.symm
  have same (i : Nat) (hi : i<d) : u i=u (d-1-i) := by
    have l := reflected (Coded.digits hb x) (j:=i) hi
    rw [←w] at l
    exact congrArg (j*·) l
  have ok : Legal b d u := fun i hi => Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_left j (bin i hi)) (Nat.le_of_eq (Nat.mul_one j))) fit
  have t : 0<u (d-1) := by
    have h := leading hb pos
    unfold high at h
    rw [←w] at h
    rw [←show u 0=u (d-1) by simpa using same 0 (nonempty hb pos)]
    exact Nat.mul_pos small h
  have g : j*x=num b d u := by
    unfold d u
    rw [times,represent hb]
  rw [g,reverseNum hb ok t (nonempty hb pos)]
  exact equal (fun i hi => (same i hi).symm)

theorem doubles (pos : 0<x) (pal : Ordinary.rev b x=x) (bin : binary hb x) (fit : 2^j≤b) :
    Ordinary.orbit b x j=2^j*x := by
  induction j with
  | zero => simp [Ordinary.orbit]
  | succ j ih =>
    rw [Nat.pow_succ'] at fit ⊢
    have hi : 2^j<b := by have := Nat.two_pow_pos j;omega
    rw [Ordinary.orbit,ih (by omega),scale pos pal bin (Nat.two_pow_pos j) hi,Nat.mul_assoc]
    omega

theorem classification (hb : 1<b) (pos : 0<x) (p : b=2^j) :
    Ordinary.orbit b x j=b*x ↔ Ordinary.rev b x=x ∧ binary hb x := by
  constructor
  · intro hit
    cases j with
    | zero => simp at p;omega
    | succ j => exact bits (schedule hb pos hit) p
  · rintro ⟨pal,bin⟩
    exact (doubles pos pal bin (Nat.le_of_eq p.symm)).trans (by rw [p])

theorem criterion (hb : 1<b) (pos : 0<x) (hit : Ordinary.orbit b x j=b*x) :
    Ordinary.rev b x=x ↔ b=2^j := by
  constructor
  · cases j with
    | zero =>
      change x=b*x at hit
      have := Nat.mul_lt_mul_of_pos_right hb pos
      omega
    | succ j => exact power (schedule hb pos hit)
  · intro p
    exact ((classification hb pos p).mp hit).1

#print axioms criterion
#print axioms classification
end PalShift
