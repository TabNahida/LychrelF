import OneProduct

/-! Every shift by a single addition comes from a mask. -/
namespace OneShift
open Middle ColumnTape
set_option maxHeartbeats 2100000
variable {b d x i : Nat} {hb : 1<b}

namespace Product

def code (hb : 1<b) (x i : Nat) := if pad hb x i=0 then 0 else 1

variable (h : Product hb x d)
include h

theorem binary (i : Nat) : pad hb x i=0 ∨ pad hb x i=b-2 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : i≤2
    · left; unfold pad; rw [show i-2=0 by omega,mc]
    obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
    by_cases e : j<d
    · have z := h.recurrence e
      have p : (b-2)*light hb x j=0 ∨ (b-2)*light hb x j=b-2 := by
        have := lightBit hb x j
        rcases (show light hb x j=0 ∨ light hb x j=1 by omega) with q|q <;> simp [q]
      have m := bounded hb x (j+3-2)
      change pad hb x (j+3) ≤ b-2 at m
      have q := ih (j+1) (by omega)
      have r := ih (j+2) (by omega)
      omega
    left
    exact h.endZero (i:=j+3-2) (by omega)

theorem unpack (i : Nat) : pad hb x i=(b-2)*code hb x i := by
  have := h.radix
  unfold code
  rcases h.binary i with f|f
  · simp [f]
  · simp [f,show b-2≠0 by omega]

theorem flagEq (hi : i<d) :
    code hb x (i+1)+code hb x (i+3)=code hb x (i+2)+light hb x i := by
  have e := h.recurrence hi
  rw [h.unpack,h.unpack,h.unpack,←Nat.mul_add,←Nat.mul_add] at e
  have := h.radix
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<b-2) e

theorem recovered : Mask d (code hb x) := by
  obtain ⟨e,r⟩ := h.ends
  have b' := h.radix
  have t : code hb x 3=1 := by simp [code,e,show b-2≠0 by omega]
  have m (i : Nat) (hi : i≤d+3) : code hb x i=code hb x (d+3-i) := by
    unfold code
    rw [h.sym hi]
  refine ⟨r,fun i => ?_,rfl,rfl,rfl,t,m,?_⟩
  · unfold code; split <;> decide
  · intro j hj
    by_cases f : j=d+1
    · rw [f,m (d+1) (by omega),m (d+1+1) (by omega),m (d+1+2) (by omega),
        show d+3-(d+1)=2 by omega,show d+3-(d+1+1)=1 by omega,
        show d+3-(d+1+2)=0 by omega]
      exact (by unfold smooth; decide : smooth 0 0 0)
    cases j with
    | zero => exact (by unfold smooth; decide : smooth 0 0 0)
    | succ i =>
      have a := h.flagEq (i:=i) (by omega)
      have z := lightBit hb x i
      change smooth (code hb x (i+1)) (code hb x (i+2)) (code hb x (i+3))
      unfold smooth
      omega

theorem exactInput : seed b d (code hb x)=x := by
  have r := represent hb x
  rw [h.size] at r
  refine Eq.trans (equal ?_) r
  intro i hi
  have a := h.flagEq hi
  have t : flag (code hb x) (i+1)=light hb x i := by
    change code hb x (i+1)+code hb x (i+3)-code hb x (i+2)=light hb x i
    omega
  rw [h.read,h.unpack]
  change (b-2)*code hb x (i+3)+flag (code hb x) (i+1)=_
  rw [t]

end Product

theorem necessary (hb : 2<b) (pos : 0<x) (hit : Ordinary.orbit b x 1=b*x) :
    ∃ c, Mask (Ordinary.width b x) c ∧ seed b (Ordinary.width b x) c=x := by
  have h : 1<b := by omega
  have r : Product h x (Ordinary.width b x) := by
    refine ⟨hb,pos,(Ordinary.width_eq h _).symm,?_⟩
    have eq : (b-1)*x+x=b*x := by rw [←Nat.succ_mul,show (b-1).succ=b by omega]
    change x+Ordinary.rev b x=b*x at hit
    omega
  exact ⟨_,r.recovered,r.exactInput⟩

theorem all (hb : 2<b) (pos : 0<x) :
    Ordinary.orbit b x 1=b*x ↔ ∃ d c, Mask d c ∧ seed b d c=x := by
  constructor
  · intro hit
    exact ⟨_,necessary hb pos hit⟩
  · rintro ⟨d,c,h,rfl⟩
    exact h.realize hb

#print axioms all
end OneShift
