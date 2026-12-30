import SyntheticSplit

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]
variable {x y z u a b c h s t : R} {f g : Nat → R} {w : List Int}

open DecimalSignal (Flow single_force raw forcing left right)

theorem cast_flow {x : Nat → Int} {a b : Int} (r : Flow 0 w x a b) :
    Lin w (fun j => -((w[j]?.getD 1:Int):R)*(x j:R)) (a:R) (b:R) := by
  induction w generalizing a x with
  | nil =>
    change a=b at r
    rw [r];rfl
  | cons d w ih =>
    obtain ⟨v,e,t⟩ := r
    rw [Int.zero_dvd] at e
    refine ⟨(v:R),?_,?_⟩
    · have y := congrArg (Int.cast : Int → R) e
      change ((d:R)+1)*(a:R)-(d:R)*(v:R)= -(d:R)*(x 0:R)
      grind
    apply (ih t).changed
    intro j _
    simp [tail,DecimalSignal.rest]

theorem cast_weight (w : List Int) (x : Nat → Int) :
    weight w (fun i => (x i:R)) = (raw w x:R) := by
  induction w generalizing x with
  | nil => rw [weight,raw,Ring.intCast_zero]
  | cons d w ih =>
    rw [weight,raw,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_mul,←ih]
    rfl

theorem linear (s t : R) (w : List Int) (f g : Nat → R) :
    weight w (fun i => s*f i+t*g i) = s*weight w f+t*weight w g := by
  induction w generalizing f g with
  | nil => rw [weight,weight,weight];grind
  | cons d w ih =>
    rw [weight,weight,weight]
    change (H w:R)*(s*f 0+t*g 0)+(d:R)*weight w (fun i => s*tail f i+t*tail g i)=_
    rw [ih]
    grind

theorem mul_weight (s : R) (w : List Int) (f : Nat → R) :
    weight w (fun i => s*f i) = s*weight w f := by
  simpa only [Semiring.zero_mul,Semiring.add_zero] using linear s 0 w f f

def pulse (R : Type) [CommRing R] (i : Nat) : R := (single_force i:R)

theorem pulse_primitive (z : R) : Primitive z (pulse R) := by
  have c := cast_flow (R:=R) DecimalSignal.constant_term
  have l := cast_flow (R:=R) DecimalSignal.linear_term
  have h := c.add l 1 z
  rw [Ring.intCast_zero,Semiring.one_mul,Semiring.mul_zero,Semiring.add_zero,
    Semiring.one_mul,show 0+z*((22*B:Int):R)=z*((22*B:Int):R) by grind] at h
  refine ⟨_,h.changed ?_⟩
  intro i _
  unfold pulse P
  by_cases e : i=51
  · subst i
    rw [show block[51]?.getD 1=1 from rfl]
    grind
  simp only [single_force,ite_eq_right e]
  grind

theorem pulse_value :
    weight block (pulse R)=((22:R)*(C:R))*(B:R) := by
  have h : raw block single_force = 22*C*B := by decide +kernel
  unfold pulse
  rw [cast_weight,h,Ring.intCast_mul,Ring.intCast_mul,Ring.intCast_ofNat]

theorem pulse_unit (inv : z*u=1) :
    Coprime (weight block (pulse R)) (P z) := by
  rw [pulse_value,←Ring.intCast_ofNat]
  exact (((units inv).1.of_factor (by decide : 22∣A)).times (split inv)).times (units inv).2

theorem primitive_mul (r : Primitive z f) (c : R) : Primitive z (fun i => c*f i) := by
  exact combine r r c 0 (fun i => by grind)

theorem primitive_sub (p : Primitive z f) (q : Primitive z g) :
    Primitive z (fun i => f i-g i) := by
  exact combine p q 1 (-1) (fun i => by grind)

theorem kernel (inv : z*u=1) (x : R) :
    Image z (fun i => x*pulse R i) ↔ Multiple (P z) x := by
  rw [classifier inv (primitive_mul (pulse_primitive z) x),mul_weight]
  constructor
  · rw [CommRing.mul_comm x]
    exact cancel (pulse_unit inv)
  rintro ⟨a,rfl⟩
  exact ⟨a*weight block (pulse R),by grind⟩

theorem generates (inv : z*u=1) (r : Primitive z f) :
    ∃ a : R, Image z (fun i => f i-a*pulse R i) := by
  obtain ⟨b,c,l⟩ := pulse_unit inv
  let y := b*weight block f
  refine ⟨y,(classifier inv (primitive_sub r (primitive_mul (pulse_primitive z) y))).mpr ?_⟩
  have v := linear 1 (-y) block f (pulse R)
  simp only [Semiring.one_mul,Ring.neg_mul,←Ring.sub_eq_add_neg] at v
  rw [v]
  exact ⟨c*weight block f,by unfold y;grind⟩

def difference (u : R) (i : Nat) : R :=
  (forcing left right i:R)+u*(forcing left right (i+53):R)

/-- The two blocks are the measured differences, not a periodic extension. -/
theorem observed (u : R) (i : Nat) (l : i<53) :
    difference u i=(u-1)*pulse R i := by
  obtain ⟨x,y⟩ := DecimalSignal.pair_diff i l
  rw [difference,x,y,pulse]
  grind

end DecimalSynthetic
