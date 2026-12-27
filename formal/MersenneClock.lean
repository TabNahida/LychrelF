import MersenneFlow
import OneDuration

/-! At maximum shift delay in a Mersenne base, every solution came
from a one-step shift, and the wide masks give precisely the solutions. -/
namespace MersenneClock
open Shift Coded Middle
set_option maxHeartbeats 2800000
variable {b y m j r : Nat} {hb : 1<b}

theorem params (hb : 2<b) (eq : 2^(r+1)=b+1) : Params b (2^r) := by
  rw [Nat.pow_succ'] at eq
  refine ⟨hb,eq.symm,?_⟩
  cases r with
  | zero => simp at eq;omega
  | succ r =>
    rw [Nat.pow_succ']
    have := Nat.two_pow_pos r
    omega

section
variable (p : Params b (2^r)) (s : Schedule hb y r)
include s

theorem link (hi : j<width hb y) : Link b (2^r) (here hb y r j) (here hb y r (j+1)) := by
  simp only [Link,here,lowMore hb s.pos]
  exact ⟨small hb _ _,small hb _ _,_,history s hi (Nat.le_refl r),lastColumn s hi⟩

theorem live (hi : j≤width hb y) : Live b (2^r) (here hb y r j) := by
  by_cases z : j=width hb y
  · rw [z,rightEnd s]
    exact Or.inl (Or.inl rfl)
  refine Or.inr ⟨_,link s (j:=j) (by omega),?_⟩
  by_cases v : j+1=width hb y
  · rw [v,rightEnd s]
    exact Or.inl (Or.inl rfl)
  exact Or.inr ⟨_,link s (j:=j+1) (by omega)⟩

include p

theorem suffix (n j x u : Nat) (len : j+n=width hb y)
    (k : Known b (2^r) (here hb y r j) x u) :
    low hb y j=x ∧
      fromLow ((digits hb y).drop (j+1)) + fromLow ((digits hb y).reverse.drop j) + u =
      fromLow ((digits hb y).drop j) := by
  induction n generalizing j x u with
  | zero =>
    have e : j=width hb y := len
    rw [e,rightEnd s] at k
    obtain ⟨rfl,rfl⟩ := p.close k
    have l : (digits hb y).length=j := e.symm
    simp [low,atPos,List.getElem?_eq_none (by omega : (digits hb y).length≤j),
      List.drop_eq_nil_of_le (by omega : (digits hb y).length≤j+1),
      List.drop_eq_nil_of_le (by omega : (digits hb y).length≤j),
      List.drop_eq_nil_of_le (by simp [l] : (digits hb y).reverse.length≤j),fromLow]
  | succ n ih =>
    have q := link s (j:=j) (by omega)
    obtain ⟨e,z,v,t,g⟩ := p.flow k q (live s (by omega))
    obtain ⟨a,f⟩ := ih (j+1) _ _ (by omega) t
    change low hb (b*y) (j+1)=x at e
    rw [lowMore hb s.pos] at e
    change z+high hb y j+u=x+b*v at g
    refine ⟨e,?_⟩
    rw [Middle.split _ (j+1),Middle.split _ j,Middle.split (digits hb y) j]
    have w := congrArg (b*·) f
    simp only [Nat.mul_add] at w
    unfold high low at *
    omega

theorem preceding : ∃ x, 0<x ∧ y=b*x ∧ Ordinary.orbit b x 1=b*x := by
  have k : Known b (2^r) (here hb y r 0) 0 0 := by
    rw [leftEnd s]
    exact Or.inl (Or.inl ⟨Or.inl rfl,rfl,rfl⟩)
  obtain ⟨a,f⟩ := suffix p s (width hb y) 0 0 0 (by omega) k
  let x := fromLow ((digits hb y).drop 1)
  have e : y=b*x := by
    have z := Middle.split (digits hb y) 0
    rw [List.drop_zero,(EndpointGrowth.standard_form hb y).1] at z
    change y=low hb y 0+b*x at z
    rw [a,Nat.zero_add] at z
    exact z
  have l := s.pos
  have r := p.radix
  simp only [Nat.zero_add,Nat.add_zero,List.drop_zero,(EndpointGrowth.standard_form hb y).1] at f
  change x+value (digits hb y)=y at f
  rw [←Ordinary.reversal hb,e,OneShift.revTimes r] at f
  exact ⟨x,Nat.pos_of_ne_zero (by intro h;rw [e,h,Nat.mul_zero] at l;omega),e,f⟩

end

theorem recover (hb : 2<b) (eq : 2^(r+1)=b+1) (pos : 0<y)
    (hit : Ordinary.orbit b y (r+1)=b*y) :
    ∃ x, 0<x ∧ y=b*x ∧ Ordinary.orbit b x 1=b*x :=
  preceding (params hb eq) (schedule (by omega : 1<b) pos hit)

theorem classification (hb : 2<b) (eq : 2^(r+1)=b+1) (pos : 0<y) :
    Ordinary.orbit b y (r+1)=b*y ↔
    ∃ d c, OneShift.Mask d c ∧ OneShift.Wide d c ∧ y=b*OneShift.seed b d c := by
  constructor
  · intro hit
    obtain ⟨x,l,rfl,p⟩ := recover hb eq pos hit
    obtain ⟨d,c,h,rfl⟩ := (OneShift.all hb l).mp p
    exact ⟨d,c,h,(OneShift.mersenne h hb eq).mp hit,rfl⟩
  · rintro ⟨d,c,h,k,rfl⟩
    exact (OneShift.mersenne h hb eq).mpr k

#print axioms recover
#print axioms classification
end MersenneClock
