import UniformBorder
import CadenceColumns

/-! Unpacking the ordinary and growing carry bits. Equal weighted
records suffice even when the two digit calculations start separately. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3700000
variable {g d j s n : Nat} {H : Rhythm g} {u v : Sheet H} {b B : Int}

theorem splitDigits (x y : Nat → Int) (n : Nat) :
    digits (fun i => x i+y i) n = digits x n + digits y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digits,digits,digits,ih]; omega

theorem digitsBand {x : Nat → Int} (bits : ∀ t, t<n → bit (x t)) :
    0≤digits x n ∧ digits x n<2^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have v := ih (fun i h => bits i (by omega))
    have f := bits n (by omega)
    unfold bit at f
    rw [digits,Int.pow_succ]
    omega

theorem readBits {x y : Nat → Int} (bx : ∀ t, t<n → bit (x t))
    (by' : ∀ t, t<n → bit (y t)) (eq : digits x n=digits y n) :
    ∀ i, i<n → x i=y i := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    have u := bx n (by omega)
    have v := by' n (by omega)
    unfold bit at u v
    rw [digits,digits] at eq
    intro i h
    by_cases e : i=n
    · subst i; omega
    · exact ih (fun k p => bx k (by omega)) (fun k p => by' k (by omega))
        (by omega) i (by omega)

theorem quotient {x y k l a : Int} (eq : a*x+k=a*y+l)
    (bk : 0≤k ∧ k<a) (bl : 0≤l ∧ l<a) : x=y ∧ k=l := by
  have both (v w : Int) (h : a*v<a*w+a) : v≤w := by
    by_cases b : w<v
    · have := Int.mul_le_mul_of_nonneg_left (show w+1≤v by omega) (show 0≤a by omega)
      rw [Int.mul_add,Int.mul_one] at this
      omega
    · omega
  have u := both x y (by omega)
  have v := both y x (by omega)
  have e : x=y := by omega
  rw [e] at eq
  exact ⟨e,by omega⟩

def low (u : Sheet H) (j i : Nat) := digits (u.c j i) (H.s i)
def high (u : Sheet H) (j i : Nat) := digits (u.r j i) (H.s i)

theorem sumK (u : Sheet H) (j i : Nat) :
    u.record.K j i=H.a i*(u.e j i+u.f j i)+(low u j i+high u (j+1) i) := by
  simp only [Sheet.record,Sheet.K,low,high,splitDigits]

theorem sumL (p : Columns u B d) (j i : Nat) :
    u.record.L j i=H.a i*(u.e (j+1) i-u.f j i)+(low u (j+1) i+high u j i)+u.f j (i+1) := by
  have e : u.record.L j i=u.L j i := by
    simp only [Sheet.record]
    split
    · subst j; exact (p.first i).symm
    · rfl
  rw [e,Sheet.L,splitDigits]
  rfl

structure Same (u v : Sheet H) (d : Nat) : Prop where
  K : ∀ j i, j<d → u.record.K j i=v.record.K j i
  L : ∀ j i, j<d → u.record.L j i=v.record.L j i

structure Flags (u v : Sheet H) (j : Nat) : Prop where
  e : ∀ i, u.e j i=v.e j i
  c : ∀ i, low u j i=low v j i
  r : ∀ i, high u j i=high v j i

theorem root (p : Columns u b d) (i : Nat) : low u 0 i=0 ∧ high u 0 i=0 :=
  ⟨zeroDigits (fun t h => (p.ordinary i t h).1),zeroDigits (fun t h => (p.ordinary i t h).2)⟩

theorem lowBit (p : Columns u b d) (le : j≤d) (i t : Nat) (ht : t<H.s i) : bit (u.c j i t) := by
  cases j with
  | zero => rw [(p.ordinary i t ht).1]; unfold bit; decide
  | succ j => exact (p.plain j i t le ht).2.1

theorem highBit (p : Columns u b d) (le : j≤d) (i t : Nat) (ht : t<H.s i) : bit (u.r j i t) := by
  cases j with
  | zero => rw [(p.ordinary i t ht).2]; unfold bit; decide
  | succ j => exact (p.plain j i t le ht).2.2.1

theorem lowRange (p : Columns u b d) (le : j≤d) (i : Nat) :
    0≤low u j i ∧ low u j i<H.a i := digitsBand (lowBit p le i)
theorem highRange (p : Columns u b d) (le : j≤d) (i : Nat) :
    0≤high u j i ∧ high u j i<H.a i := digitsBand (highBit p le i)

namespace Same
variable (eq : Same u v d) (p : Columns u B d) (r : Columns v b d)
include eq p r

theorem next (dep : j<d) (prior : Flags u v j) (i : Nat) :
    u.f j i=v.f j i ∧ high u (j+1) i=high v (j+1) i := by
  have k := eq.K j i dep
  rw [sumK,sumK,prior.e i,prior.c i] at k
  have e := quotient (show H.a i*(v.e j i+u.f j i)+high u (j+1) i=
      H.a i*(v.e j i+v.f j i)+high v (j+1) i by omega)
    (highRange p dep i) (highRange r dep i)
  exact ⟨by omega,e.2⟩

theorem flags (dep : j≤d) : Flags u v j := by
  induction j with
  | zero =>
    exact ⟨fun i => (p.root i).2.1.trans (r.root i).2.1.symm,
      fun i => (root p i).1.trans (root r i).1.symm,
      fun i => (root p i).2.trans (root r i).2.symm⟩
  | succ j ih =>
    have prior := ih (by omega)
    have step := eq.next p r dep prior
    have h (i : Nat) : u.e (j+1) i=v.e (j+1) i ∧ low u (j+1) i=low v (j+1) i := by
      have l := eq.L j i dep
      rw [sumL p,sumL r,(step i).1,prior.r i,(step (i+1)).1] at l
      have e := quotient (show H.a i*(u.e (j+1) i-v.f j i)+low u (j+1) i=
          H.a i*(v.e (j+1) i-v.f j i)+low v (j+1) i by omega)
        (lowRange p dep i) (lowRange r dep i)
      exact ⟨by omega,e.2⟩
    exact ⟨fun i => (h i).1,fun i => (h i).2,fun i => (step i).2⟩

theorem f (dep : j<d) (i : Nat) : u.f j i=v.f j i :=
  (eq.next p r dep (eq.flags p r (by omega)) i).1

theorem c (le : j≤d) (i : Nat) : ∀ t, t<H.s i → u.c j i t=v.c j i t :=
  readBits (lowBit p le i) (lowBit r le i) ((eq.flags p r le).c i)

theorem highEq (le : j≤d) (i : Nat) : ∀ t, t<H.s i → u.r j i t=v.r j i t :=
  readBits (highBit p le i) (highBit r le i) ((eq.flags p r le).r i)
end Same
end Cadence.Uniform
