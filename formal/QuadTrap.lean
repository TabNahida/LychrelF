import QuadTag

/-! Nine full rounds force an outer layer, then the remaining tape runs the same process. -/
namespace Quaternary
open Coded
set_option maxHeartbeats 4000000
variable {x y z u v : Tape} {a f i j : Digit} {k m n t : Nat}

open Table
variable {w : Nat → Tape}

def Runs (w : Nat → Tape) := ∀ i, Step G (w i) (w (i+1))

theorem stuck (h : Runs w) (b : Bad (w 0)) : Bad (w 1) := by
  apply Classical.byContradiction
  intro e
  have m : Accept p5 (w 0) := (tag_iff _).mpr b
  have n : Accept p9 (w 1) := escape e
  have r5 := sound exit5 (h 5) (always _) (always _)
  have r4 := sound exit4 (h 4) (always _) r5
  have r3 := sound exit3 (h 3) (always _) r4
  have r2 := sound exit2 (h 2) (always _) r3
  have r1 := sound exit1 (h 1) n r2
  exact never _ (sound exit0 (h 0) m r1)

theorem Runs.later (h : Runs w) (i : Nat) : Runs (fun j => w (i+j)) := fun j => h (i+j)

theorem notBad (h : Runs w) : ¬ Bad (w 0) := by
  intro b
  have all (i : Nat) : Bad (w i) := by
    induction i with
    | zero => exact b
    | succ i ih => exact stuck (h.later i) ih
  apply finiteJ (x:=Strip 4 (w 0))
  refine ⟨fun i => Strip 4 (w i),rfl,?_⟩
  intro i
  obtain ⟨q,e,s⟩ := matching (all i) (all (i+1)) (h i)
  rw [show exits G [6,4,3,5]=[J] by decide,List.mem_singleton] at e
  cases e
  exact s

theorem hold (h : Runs w) (a : Head 3 (w k)) (v : k≤t) : Head 3 (w t) := by
  induction v with
  | refl => exact a
  | step v ih => exact (next3 (Or.inl rfl) ih (h _)).1

theorem nine (h : Runs w) : Head 3 (w 9) := by
  apply Classical.byContradiction
  intro e
  have g (i : Nat) (l : i≤9) : Accept p12 (w i) :=
    pass (fun m => e (hold h m l)) (notBad (h.later i))
  have r10 := sound delay10 (h 10) (always _) (always _)
  have r9 := sound delay9 (h 9) (g 9 (by decide)) r10
  have r8 := sound delay8 (h 8) (g 8 (by decide)) r9
  have r7 := sound delay7 (h 7) (g 7 (by decide)) r8
  have r6 := sound delay6 (h 6) (g 6 (by decide)) r7
  have r5 := sound delay5 (h 5) (g 5 (by decide)) r6
  have r4 := sound delay4 (h 4) (g 4 (by decide)) r5
  have r3 := sound delay3 (h 3) (g 3 (by decide)) r4
  have r2 := sound delay2 (h 2) (g 2 (by decide)) r3
  have r1 := sound delay1 (h 1) (g 1 (by decide)) r2
  have r0 := sound delay0 (h 0) (g 0 (by decide)) r1
  exact never _ r0

theorem padded (h : Step G x y) (d : Head 3 y) : y=pad (core y) := by
  obtain ⟨a,u,b,rfl,e⟩ := d
  obtain ⟨_,_,v,_,_,_,g⟩ := h
  change a::(u++[b])=3::v at g
  have r := (List.cons.inj g).1
  subst a
  have z : b=0 := by apply Fin.ext;change 3+b.val=3 at e;omega
  rw [corePair,z]

def inside (w : Nat → Tape) (i : Nat) := core (w (9+i))

theorem Runs.inner (h : Runs w) : Runs (inside w) :=
  fun i => (next3 (Or.inl rfl) (hold h (nine h) (Nat.le_add_right 9 i)) (h (9+i))).2

theorem Runs.outer (h : Runs w) (t : Nat) : w (9+t)=pad (inside w t) := by
  have a : Step G (w (8+t)) (w (9+t)) := by
    rw [show 9+t=8+t+1 by omega];exact h _
  exact padded a (hold h (nine h) (by omega))

theorem layers (h : Runs w) (k t : Nat) : ∃ x, w (9*k+t)=pads x k := by
  induction k generalizing w with
  | zero => exact ⟨w t,by simp [pads]⟩
  | succ k ih =>
    obtain ⟨x,v⟩ := ih h.inner
    refine ⟨x,?_⟩
    rw [show 9*(k+1)+t=9+(9*k+t) by omega,h.outer,v,pads]

#print axioms nine
#print axioms layers
end Quaternary
