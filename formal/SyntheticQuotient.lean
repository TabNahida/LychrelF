import SyntheticDomain

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]
variable {x y z u a b c h s t : R} {f g : Nat → R} {w : List Int}

namespace Term
variable {m a b : Int} {q v p y : Rat}

theorem Local.int (a : Int) : Local a := (localization _).mpr ⟨num a,rfl⟩

theorem Local.mul (x : Local q) (y : Local v) : Local (q*v) := by
  obtain ⟨f,rfl⟩ := (localization _).mp x
  obtain ⟨g,rfl⟩ := (localization _).mp y
  exact (localization _).mpr ⟨f.mul g,rfl⟩

theorem Local.sub (x : Local q) (y : Local v) : Local (q-v) := by
  obtain ⟨f,rfl⟩ := (localization _).mp x
  obtain ⟨g,rfl⟩ := (localization _).mp y
  exact (localization _).mpr ⟨f.minus g,eval_sub _ _⟩

theorem Local.pow (x : Local q) (n : Nat) : Local (q^n) := by
  induction n with
  | zero => rw [Rat.pow_zero];exact (localization _).mpr ⟨num 1,Rat.intCast_one⟩
  | succ n h => rw [Rat.pow_succ];exact h.mul x

def ideal (p q : Rat) := ∃ a, Local a ∧ q=p*a

theorem ideal.sub (f : ideal p q) (g : ideal p v) : ideal p (q-v) := by
  obtain ⟨s,m,h⟩ := f
  obtain ⟨t,k,l⟩ := g
  exact ⟨s-t,m.sub k,by grind⟩

theorem ideal_equiv (t : Local q) (r : Local v) (e : q*v=1) :
    ideal p y ↔ ideal (p*q) y := by
  constructor
  · rintro ⟨a,l,g⟩
    exact ⟨a*v,l.mul r,by grind⟩
  rintro ⟨a,l,g⟩
  exact ⟨q*a,t.mul l,by grind⟩

theorem integral (u : Bez den m) (a : Int) :
    ideal m a ↔ m∣a := by
  constructor
  · rintro ⟨v,⟨n,b,r⟩,t⟩
    have f : den^n*a=m*b := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_mul,Rat.intCast_mul,t,←r]
      grind
    obtain ⟨l,g,h⟩ := u.pow n
    exact ⟨b*l+g*a,by grind⟩
  rintro ⟨b,rfl⟩
  exact ⟨b,Local.int _,Rat.intCast_mul _ _⟩

/-- A full set of additive residues with the standard cyclic law. -/
def Index (p : Rat) (m : Int) :=
  0<m ∧ (∀ q, Local q → ∃ r : Int, 0≤r ∧ r<m ∧ ideal p (q-r)) ∧
    ∀ a b : Int, ideal p ((a:Rat)-b) ↔ m∣a-b

theorem normal (u : Bez den m) (h : 0<m) : Index m m := by
  refine ⟨h,?_,fun a b => by rw [←Rat.intCast_sub,integral u]⟩
  intro q p
  obtain ⟨n,a,l⟩ := p
  obtain ⟨g,t,r⟩ := u.pow n
  have k : q-(↑(a*g:Int):Rat) = (m:Rat)*((t:Rat)*q) := by
    have e := congrArg (Int.cast : Int → Rat) r
    rw [Rat.intCast_mul,←l]
    grind
  have s : ideal m (q-(↑(a*g:Int):Rat)) := ⟨(t:Rat)*q,
    (Local.int t).mul ⟨n,a,l⟩,k⟩
  have e : m∣(a*g)%m-a*g := ⟨-((a*g)/m),by have := Int.emod_add_mul_ediv (a*g) m;grind⟩
  have r := (integral u _).mpr e
  rw [Rat.intCast_sub] at r
  refine ⟨(a*g)%m,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ h,?_⟩
  rw [show q-(↑((a*g)%m:Int):Rat) =
    q-(↑(a*g:Int):Rat)-((↑((a*g)%m:Int):Rat)-(↑(a*g:Int):Rat)) by grind]
  exact s.sub r

theorem Index.change (h : Index q m) (g : ∀ y, ideal p y ↔ ideal q y) : Index p m := by
  obtain ⟨x,y,z⟩ := h
  refine ⟨x,?_,fun a b => (g _).trans (z a b)⟩
  intro f l
  obtain ⟨r,t,u,e⟩ := y f l
  exact ⟨r,t,u,(g _).mpr e⟩

theorem Index.unique (h : Index q m) (r : 0≤a ∧ a<m) (s : 0≤b ∧ b<m)
    (f : ideal q (p-a)) (g : ideal q (p-b)) : a=b := by
  have l := g.sub f
  rw [show p-b-(p-a)=(a:Rat)-b by grind] at l
  have u := (h.2.2 a b).mp l
  obtain ⟨k,t⟩ := u
  by_cases l : k=0
  · rw [l,Int.mul_zero] at t;omega
  have j : 0<m := h.1
  by_cases lt : k<0
  · have := Int.mul_le_mul_of_nonneg_left (show k≤-1 by omega) (Int.le_of_lt j)
    rw [Int.mul_neg_one] at this;omega
  have := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (Int.le_of_lt j)
  rw [Int.mul_one] at this;omega

end Term

end DecimalSynthetic
