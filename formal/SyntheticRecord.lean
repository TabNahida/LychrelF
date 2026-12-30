import SyntheticAction
import SignalLabel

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

def Record (n : Nat) (x : Nat → Nat → Nat) := ∀ i, i<n → Tape 1 (x i)
def Agree (n : Nat) (x y : Nat → Nat → Nat) := ∀ i, i<n → Matches 1 (x i) (y i)

/-- A finite projected record, multiplied by z^(n-1) to put the last
letter at the origin. Only an invertible shift is involved. -/
def word (x : Nat → Nat → Nat) : Nat → Term
  | 0 => num 0
  | k+1 => add (mul forward (word x k)) (num (label (x k)))

def number (x : Nat → Nat → Nat) : Nat → Int
  | 0 => 0
  | k+1 => A*number x k+B^k*label (x k)

theorem multiply_word (p : Nat → Nat → Nat) (n : Nat) :
    (↑(B^n:Int):Rat)*val (word p n)=(↑(B*number p n:Int):Rat) := by
  induction n with
  | zero => simp [word,val,eval,number]
  | succ n ih =>
    have r := (by decide +kernel : root*(B:Rat)=(A:Rat))
    rw [word,number,val,eval,eval,eval,eval,Int.pow_succ]
    unfold val at ih
    rw [Rat.intCast_mul B, Rat.intCast_add,Rat.intCast_mul A,Rat.intCast_mul,
      Rat.intCast_mul]
    rw [Rat.intCast_mul] at ih
    grind

theorem small_word (s : Record n p) : 0≤number p n ∧ 2*number p n≤N n := by
  induction n with
  | zero => simp [number,N]
  | succ n ih =>
    obtain ⟨l,r⟩ := ih (fun i h => s i (by omega))
    obtain ⟨k,u⟩ := compressed (s n (by omega))
    have z : 0<B^n := Int.pow_pos (by decide)
    have h : 0<A := by decide
    have t := Int.mul_le_mul_of_nonneg_left r (Int.le_of_lt h)
    have b := Int.mul_lt_mul_of_pos_left u z
    rw [number]
    refine ⟨Int.add_nonneg (Int.mul_nonneg (by decide) l)
      (Int.mul_nonneg (Int.le_of_lt z) k),?_⟩
    rw [N,Int.pow_succ,Int.pow_succ,show A^n*A-B^n*B = A*N n+B^n*(A-B) by rw [N];grind]
    rw [show 2*(A*number p n+B^n*label (p n))=
      A*(2*number p n)+B^n*(2*label (p n)) by grind]
    omega

theorem take_factor (s : Bez a m) (p : m∣a*b) : m∣b := by
  obtain ⟨u,v,r⟩ := s
  obtain ⟨k,t⟩ := p
  exact ⟨u*k+v*b,by grind⟩

theorem tiny (p : m∣a) (h : -m<a) (k : a<m) : a=0 := by
  obtain ⟨t,s⟩ := p
  by_cases l : t=0
  · rw [l,Int.mul_zero] at s;omega
  by_cases lt : t<0
  · have := Int.mul_le_mul_of_nonneg_left (show t≤-1 by omega) (show 0≤m by omega)
    rw [Int.mul_neg_one] at this;omega
  have := Int.mul_le_mul_of_nonneg_left (show 1≤t by omega) (show 0≤m by omega)
  rw [Int.mul_one] at this;omega

theorem number_exact (s : Record n p) (t : Record n q) :
    number p n=number q n ↔ Agree n p q := by
  induction n with
  | zero => simp [number,Agree]
  | succ n ih =>
    have y := ih (fun i h => s i (by omega)) (fun i h => t i (by omega))
    have b := s n (by omega)
    have c := t n (by omega)
    rw [number,number]
    constructor
    · intro e
      have z : A∣B^n*(label (p n)-label (q n)) := ⟨number q n-number p n,by grind⟩
      have h := take_factor (DecimalSignal.base.sym.pow n) z
      have u := compressed b
      have v := compressed c
      have w : 0<B := by decide
      have r : label (p n)=label (q n) := by
        have := tiny h (by omega) (by omega)
        omega
      rw [r] at e
      have a := y.mp (Int.eq_of_mul_eq_mul_left (by decide : A≠0)
        (show A*number p n=A*number q n by omega))
      intro i l
      by_cases j : i=n
      · subst i;exact (label_exact b c).mp r
      exact a i (by omega)
    intro e
    rw [y.mpr (fun i l => e i (by omega)),(label_exact b c).mpr (e n (by omega))]

end Term

end DecimalSynthetic
