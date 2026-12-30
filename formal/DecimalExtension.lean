import ExtensionEncoding
import MarkTail

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

open DecimalMark (Cycle Clear safe shift tail)
variable {U : Grid}

theorem phase_zero (t : Nat) : Cycle 0 t=radix t := by
  rw [Cycle,Nat.zero_add,DecimalSignal.mode,
    show DecimalSignal.rounds 1=DecimalSignal.block by rfl]
  rfl

theorem move (t : Nat) : radix (477+t)=radix t := rotate 9 t

/-- Dropping nine blocks at each end of a finite board suffices.
Clear 472 is the separate 53-phase computation, not a Lean axiom. -/
theorem interior (cert : Clear 472) (p : 0<x) (h : Board x (m+18) U) :
    W (O x 477)=W x+189 ∧ O x 477≠Ordinary.rev 10 (O x 477) ∧
    Test true (O x 477) m := by
  have d := (finite_pattern p).mp ⟨U,h⟩
  have free (t) (l : 472≤t) (r : t+472<53*(m+18)) : avoids x t :=
    safe cert p (a:=0) (k:=0) (n:=53*(m+18))
      (fun i _ k => by rw [d i k,phase_zero]) l r
  refine ⟨?_,free 476 (by decide) (by omega),test_iff.mpr ⟨DecimalStrip.pos p _,?_,?_⟩⟩
  · rw [d.width p (by omega : 477≤53*(m+18)),show count 477=189 from rounds 9]
  · intro i l
    rw [shift,d _ (by omega),move]
  intro _ i l
  have r := free (477+i) (by omega) (by omega)
  rw [avoids,shift,←Nat.add_assoc]
  exact r

theorem marked_of_plain (cert : Clear 472) (h : Durable false b) :
    Durable true (b+189) := by
  intro n
  obtain ⟨m,x,l,w,g⟩ := h (n+18)
  have t := reduce_test g (show n+18≤m from l)
  obtain ⟨p,U,v,_⟩ := t
  obtain ⟨r,_,d⟩ := interior cert p v
  exact ⟨n,O x 477,Nat.le_refl _,by omega,d⟩

/-- Unconditional equivalence for a marked family. The clocks may be
fixed, the individual gates and marks need not repeat. -/
theorem family : Durable true b ↔
    ∃ x U, W x≤b ∧ 0<x ∧ Checks x U ∧ ∀ i, ∃ j, ¬DecimalSignal.Aligned (radix i) (U i j) := by
  constructor
  · intro d
    obtain ⟨x,l,_,p,t⟩ := durable.mp d
    obtain ⟨h,U,r,w⟩ := projected.mp ⟨t rfl,p⟩
    exact ⟨x,U,l,h,r,w⟩
  rintro ⟨x,U,l,h,r,w⟩
  obtain ⟨a,d⟩ := projected.mpr ⟨h,U,r,w⟩
  exact durable.mpr ⟨x,l,h,d,fun _ => a⟩

theorem transfer (cert : Clear 472) (d : Durable false b) :
    ∃ x, W x≤b ∧ 0<x ∧ Forever x ∧ VanLandingham.Lychrel 10 (O x 472) ∧
      Coded.Lychrel ten (O x 473) := by
  obtain ⟨x,l,p,f,_⟩ := durable.mp d
  exact ⟨x,l,p,f,tail cert p (a:=0) (k:=0) (fun i _ => by rw [f i,phase_zero])⟩

/-- If a fixed bound admits no infinite sheet, it already fails at a
single finite horizon common to all smaller starts. -/
theorem missing (h : ¬Durable true b) :
    ∃ n, ∀ x, W x≤b → ¬Test true x n := by
  apply Classical.byContradiction
  intro d
  apply h
  intro n
  apply Classical.byContradiction
  intro s
  exact d ⟨n,fun x l f => s ⟨n,x,Nat.le_refl _,l,f⟩⟩

end DecimalExtension
