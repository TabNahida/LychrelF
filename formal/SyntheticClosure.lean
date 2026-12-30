import SyntheticRecord

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]
variable {x y z u a b c h s t : R} {f g : Nat → R} {w : List Int}

namespace Term
open DecimalSignal (label Tape Matches compressed label_exact)
variable {n : Nat} {p q : Nat → Nat → Nat} {m a b : Int} {e v : Rat}

theorem ideal.mul (r : ideal e v) {x : Rat} (h : Local x) : ideal e (x*v) := by
  obtain ⟨s,t,u⟩ := r
  exact ⟨x*s,h.mul t,by grind⟩

theorem zero_ideal (e : Rat) : ideal e 0 := by
  exact ⟨(↑(0:Int):Rat),Local.int _,by grind⟩

theorem zero_word (s : Record n p) (t : Record n q) (l : Agree n p q) :
    val (minus (word p n) (word q n))=0 := by
  have r := multiply_word p n
  have k := multiply_word q n
  rw [(number_exact s t).mpr l] at r
  have j : (↑(B^n:Int):Rat)*(val (word p n)-val (word q n))=0 := by grind
  rw [Rat.mul_eq_zero] at j
  rcases j with h|h
  · rw [←Rat.intCast_zero] at h
    have : B^n=0 := Rat.intCast_inj.mp h
    have : 0<B^n := Int.pow_pos (by decide)
    omega
  exact (eval_sub _ _).trans h

theorem closed_word (s : Record n p) (t : Record n q)
    (r : Index e m) (u : Bez B m) (k : N n≤m) :
    ideal e (val (minus (word p n) (word q n))) ↔ Agree n p q := by
  constructor
  · intro h
    have d := h.mul (Local.int (B^n))
    have f : (↑(B^n:Int):Rat)*val (minus (word p n) (word q n))=
        (↑(B*number p n:Int):Rat)-(↑(B*number q n:Int):Rat) := by
      rw [←multiply_word,←multiply_word,val,eval_sub]
      unfold val
      grind
    rw [f] at d
    have c := (r.2.2 _ _).mp d
    rw [←Int.mul_sub] at c
    have l := take_factor u c
    have j := small_word s
    have v := small_word t
    have := r.1
    have := tiny l (by omega) (by omega)
    apply (number_exact s t).mp
    omega
  intro z
  rw [zero_word s t z]
  exact zero_ideal _

/-- Either boundary condition suffices, independently. -/
theorem both_signs (a : 0<n) (s : Record n p) (t : Record n q) :
    (ideal (root^n-1) (val (minus (word p n) (word q n))) ↔ Agree n p q) ∧
    (ideal (root^n+1) (val (minus (word p n) (word q n))) ↔ Agree n p q) := by
  have h := bracket a
  exact ⟨closed_word s t (periodic a) ((denN a).of_dvd (by unfold den;simp)) (by omega),
    closed_word s t (antiperiodic a) (DecimalSignal.unit_B a) (by omega)⟩

theorem distinguish (s : Record n p) (t : Record n q) :
    Divides (minus (word p n) (word q n)) ↔ Agree n p q := by
  rw [exact]
  refine ⟨?_,zero_word s t⟩
  intro h
  by_cases a : 0<n
  · apply (both_signs a s t).1.mp
    rw [h]
    exact zero_ideal _
  exact fun _ r => False.elim (by omega)

/-- The hypothesis about integer multiplication is supplied by the
external realization theorem when this endomorphism ring comes from SAC. -/
theorem record_iso {S : Type} [Ring S] {z u : S}
    (div : Divisible S) (inv : z*u=1) (rel : (B:S)*z=(A:S))
    (s : Record n p) (t : Record n q) (h : ¬Agree n p q) :
    UnitAt (eval z u (minus (word p n) (word q n))) :=
  iso div inv rel (fun d => h ((distinguish s t).mp d))

end Term

end DecimalSynthetic
