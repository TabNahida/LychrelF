import SyntheticLaurent

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]
variable {x y z u a b c h s t : R} {f g : Nat → R} {w : List Int}

namespace Term

def root : Rat := (A:Rat)/(B:Rat)
def dual : Rat := (B:Rat)/(A:Rat)
def val (v : Term) := eval root dual v

theorem inverse_root : root*dual=1 := by decide +kernel
theorem vanish : P root=0 := by decide +kernel
theorem distinct : dual-1≠0 := by decide +kernel

theorem reduce {v e : Term} {n : Nat} {a : Int} (c : Cleared v n a e) :
    ((den^n:Int):Rat)*val v=(a:Rat) := by
  have g := c root dual inverse_root
  rw [vanish] at g
  simpa [val,Rat.add_zero] using g

/-- The integral kernel, with an explicit Laurent quotient in the
definition of Divides. No factorization lemma is assumed. -/
theorem exact (v : Term) : Divides v ↔ val v=0 := by
  constructor
  · rintro ⟨e,r⟩
    rw [val,r _ _ inverse_root,vanish,Rat.zero_mul]
  intro h
  obtain ⟨n,a,e,c⟩ := clear v
  have t := reduce c
  rw [h,Rat.mul_zero] at t
  have a0 : a=0 := Rat.intCast_inj.mp (t.symm.trans (by decide : (0:Rat)=(↑(0:Int):Rat)))
  apply descend v e n
  intro R _ z u inv
  rw [c _ _ inv,a0,Ring.intCast_zero]
  grind

def Local (q : Rat) := ∃ n : Nat, ∃ a : Int, ((den^n:Int):Rat)*q=(a:Rat)

theorem localization (q : Rat) : Local q ↔ ∃ v : Term, val v=q := by
  constructor
  · rintro ⟨n,a,p⟩
    obtain ⟨i,e,c⟩ := inverse
    have k : (den:Rat)*val i=1 := by
      have y := c root dual inverse_root
      rw [vanish] at y
      simpa [val,Rat.add_zero] using y
    induction n generalizing q with
    | zero =>
      rw [Int.pow_zero,Rat.intCast_one,Rat.one_mul] at p
      exact ⟨num a,p.symm⟩
    | succ n ih =>
      rw [Int.pow_succ,Rat.intCast_mul,Rat.mul_assoc] at p
      obtain ⟨w,h⟩ := ih _ p
      exact ⟨mul w i,by change val w*val i=q;rw [h];grind⟩
  rintro ⟨v,rfl⟩
  obtain ⟨n,a,_,c⟩ := clear v
  exact ⟨n,a,reduce c⟩

def jump := minus back (num 1)

theorem eval_jump : eval z u jump=u-1 := by
  rw [jump,eval_sub,eval,eval,Ring.intCast_one]

theorem faithful (f g : Term) :
    Divides (mul jump (minus f g)) ↔ Divides (minus f g) := by
  rw [exact,exact,val,eval,eval_jump,Rat.mul_eq_zero]
  exact or_iff_right distinct

/-- A Laurent scalar kills the measured difference precisely when it
vanishes at A/B. This uses the measured signs at 51 and 104. -/
theorem difference_kernel (v : Term) :
    (∀ {R : Type} [CommRing R] (z u : R), z*u=1 →
      Image z (fun i => eval z u v*difference u i)) ↔ Divides v := by
  constructor
  · intro h
    obtain ⟨a,l⟩ := h root dual inverse_root
    have t : Image root (fun i => (val v*(dual-1))*pulse Rat i) := by
      refine ⟨a,l.changed ?_⟩
      intro i e
      rw [observed dual i e,val]
      grind
    obtain ⟨b,f⟩ := (kernel inverse_root _).mp t
    rw [vanish,Rat.zero_mul,Rat.mul_eq_zero,or_iff_left distinct] at f
    exact (exact v).mpr f
  rintro ⟨d,e⟩ R _ z u inv
  have t := (kernel inv (eval z u v*(u-1))).mpr
    ⟨eval z u d*(u-1),by rw [e _ _ inv];grind⟩
  obtain ⟨a,l⟩ := t
  refine ⟨a,l.changed ?_⟩
  intro i h
  rw [observed u i h]
  grind

end Term

end DecimalSynthetic
