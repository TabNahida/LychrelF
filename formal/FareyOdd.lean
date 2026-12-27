import FareyCarry

/-! When both periods are odd the two parity classes can share one
long path of carries. This meets the finite obstruction exactly. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 4500000

variable {b u v w r s i m : Nat} {X : Word}

def slot (w i : Nat) := if i%2=0 then (i+w-1)/2 else i/2
def weave (w : Nat) (X : Word) : Word := fun i => 1+X (slot w i)

theorem parity (hu : ¬2 ∣ u) (hv : ¬2 ∣ v) : (u*v)%2=1 := by
  rw [Nat.mul_mod,show u%2=1 by omega,show v%2=1 by omega]

theorem slotStep (hw : w%2=1) (i : Nat) : slot w (i+2)=slot w i+1 := by
  unfold slot;repeat' split
  all_goals omega

theorem weaveExact (hu : ¬2 ∣ u) (hv : ¬2 ∣ v) (p : Primitive X u) :
    Primitive (weave (u*v) X) u := by
  constructor
  · have f := congrArg (u*·) (show v=v/2*2+1 by omega)
    have e : u*v=2*(u*(v/2))+u := by
      rw [f];grind
    intro i
    unfold weave
    by_cases a : i%2=0
    · have d : slot (u*v) i=slot (u*v) (i+u)+u*(v/2) := by
        unfold slot;repeat' split
        all_goals omega
      rw [d,Window.congruent p.1]
    have d : slot (u*v) (i+u)=slot (u*v) i+u*(v/2)+u := by
      unfold slot;repeat' split
      all_goals omega
    rw [d,p.1,Window.congruent p.1]
  intro t e
  apply p.2
  intro j
  have a := (e (2*j+1+t)).trans (e (2*j+1))
  unfold weave at a
  rw [show slot (u*v) (2*j+1+t+t)=j+t by unfold slot;split <;> omega,
      show slot (u*v) (2*j+1)=j by unfold slot;split <;> omega] at a
  exact Nat.add_left_cancel a

theorem widened (hb : 4≤b) (hu : ¬2 ∣ u) (hv : ¬2 ∣ v) (h : Pair u v r s)
    (hm : m<Window.threshold u v) :
    Segment b (weave (u*v) (jump u r r 1)) (weave (u*v) (jump v s (s-1) 1))
      (fun i => carry u v r s (slot (u*v) i))
      (fun i => carry u v r s (slot (u*v) (i+1))) m := by
  intro i hi
  have hw := parity hu hv
  simp only [Window.threshold,Window.span,ite_eq_right hu,ite_eq_right hv] at hm
  have t : slot (u*v) i+1+1<endAt u v := by unfold slot endAt;split <;> omega
  have e := changeStep h t
  have x := small h (slot (u*v) i)
  have y : b*(carry u v r s (slot (u*v) (i+1))).toNat≤b := by
    cases carry u v r s (slot (u*v) (i+1)) <;> simp
  have z : (carry u v r s (slot (u*v) i)).toNat≤1 := by
    cases carry u v r s (slot (u*v) i) <;> decide
  simp only [Column,weave,show i+1+1=i+2 by omega,slotStep hw]
  omega

theorem oddExact (hb : 4≤b) (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (a : ¬2 ∣ u) (d : ¬2 ∣ v) :
    Can b u v m ↔ m+3≤u*v+2*(u+v) := by
  have lim : Window.threshold u v+2=u*v+2*(u+v) := by
    simp only [Window.threshold,Window.span,ite_eq_right a,ite_eq_right d];omega
  constructor
  · intro f
    by_cases e : Window.threshold u v≤m
    · have := (Window.finite (by omega : 3≤b) (by omega : 2≤u)
        (by omega : 2≤v) e).mp f
      rw [Nat.coprime_iff_gcd_eq_one.mp cop] at this
      omega
    omega
  intro e
  obtain ⟨r,s,h⟩ := pair hu hv cop
  have l := weaveExact a d (least (by omega) h.cops.1 (by decide : 0<1) (by omega) r)
  have q := weaveExact d a (least (by omega) h.cops.2 (by decide : 0<1) (by omega) (s-1))
  rw [Nat.mul_comm v u] at q
  refine ⟨_,_,_,_,?_,?_,l,q,widened hb a d h (by omega)⟩
  · intro i;unfold weave;have := small h (slot (u*v) i);omega
  intro i;unfold weave;have := small h (slot (u*v) i);omega

#print axioms oddExact
end Ribbon.Farey
