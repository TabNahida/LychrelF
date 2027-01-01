import MomentSpec
import NineOdd
import NineEven
import SeparatedCheckpoint

/-! Verified from the stronger growth comparisons in the generated graph modules. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open Nine (reaches gap)
open PellLengths (avoids match196)
open Ordinary (orbit rev)
open Guard.Budget (ten)
open Separated (quiet guarded twin)
variable {L t h d r : Nat}

def widths (L : Nat) := 58≤L ∨ (45≤L ∧ L%2=1)

theorem wide (s : widths L) : 45≤L := by unfold widths at s;omega

theorem supply (s : widths L) : abundant L (reaches (gap L)) := by
  by_cases p : L%2=0
  · let n := (L-58)/2
    have e : L=58+2*n := by unfold widths at s;unfold n;omega
    rw [e]
    exact even Nine.NineEven.root Nine.NineEven.bound n
  let n := (L-45)/2
  have e : L=45+2*n := by unfold widths at s;unfold n;omega
  rw [e]
  exact odd Nine.NineOdd.root Nine.NineOdd.bound n

theorem merge (s : widths L) : majority L (reaches (gap L)) :=
  finite (stable_nine _) (fun _ m => m.1) (wide s) (supply s)

def same_times (d : Nat) (w : W) :=
  0<lead w ∧ ∀ i, (orbit 10 (value w) i=rev 10 (orbit 10 (value w) i) ↔
    orbit 10 (twin 10 196 d) i=rev 10 (orbit 10 (twin 10 196 d) i))

theorem schedule (s : widths L) : majority L (same_times (gap L+8)) := by
  have stable_all : stable (same_times (gap L+8)) := by
    intro w p u l _ m a
    refine ⟨l,?_⟩
    intro i
    cases i with
    | zero =>
      exact iff_of_false a (by
        have size : PellFront.W (orbit 10 196 9)=8 := by rw [Nine.nine.1];decide +kernel
        have f := Separated.twin_preserves ten (by decide : 0<196)
          (show PellFront.W (orbit 10 196 9)≤gap L+8 by omega) (show 0≤9 by decide)
        exact fun e => (by decide +kernel : 196≠rev 10 196) (f.2.2.mp e))
    | succ i =>
      rw [Nine.shift,shift p.1 l m,←Nine.shift]
      exact p.2 _
  exact finite stable_all (fun _ p => p.1) (wide s) (enlarge (supply s)
    (fun _ p => ⟨p.1,Nine.sync p⟩))

theorem matching (s : widths L) (room : PellFront.W (orbit 10 196 t)≤L-3-L%2) :
    majority L (match196 t) := by
  have k := wide s
  refine finite (stable_match t) (fun _ p => p.1) k (enlarge (supply s) ?_)
  intro w p
  exact Nine.compare p (by unfold gap;omega)

theorem checkpoint (s : widths L) (first : quiet 10 196 t)
    (room : PellFront.W (orbit 10 196 t)≤L-3-L%2)
    (known : h≤PellFront.W (orbit 10 196 t))
    (rest : guarded ten (orbit 10 196 t) h r) : majority L (avoids (t+r)) := by
  have k := wide s
  have e : PellFront.W (orbit 10 196 t)≤gap L+8 := by unfold gap;omega
  have shield := Separated.checkpoint ten (by decide : 0<196) first e known rest
  refine finite (stable_avoid _) (fun _ p => p.1) k (enlarge (supply s) ?_)
  intro w p
  exact ⟨p.1,fun i j a => shield i j ((Nine.sync p i).mp a)⟩

/-- Numerical checkpoint inputs are hypotheses. No long orbit is
evaluated by the kernel. The conclusion counts the whole surviving
population, not just the paths selected in the two graph proofs. -/
theorem at62 (first : quiet 10 196 62000000)
    (size : PellFront.W (orbit 10 196 62000000)=25662446)
    (rest : guarded ten (orbit 10 196 62000000) 25662446 r) :
    10^3382904*PellMiddle.tally 25662450 (hit (avoids (62000000+r)))≤
      PellMiddle.tally 25662450 (avoids (62000000+r)) ∧
    26*10^15794460≤10*PellMiddle.tally 25662450 (root (avoids (62000000+r))) := by
  have k := checkpoint (L:=25662450) (.inl (by decide)) first
    (by rw [size]; decide) (Nat.le_of_eq size.symm) rest
  unfold majority at k
  rw [show factor 25662450=26 by decide +kernel,show power 25662450=15794460 by decide +kernel,
    show rarity 25662450=3382904 by decide +kernel] at k
  exact k

/-- The 62M run checks disjoint ends on each protected integer. Its
reference may be shorter. At the next checkpoint we only need enough
matching sums for the second guard, even when the middle has changed. -/
def transfers (x h t y k : Nat) : Prop :=
  ∀ w, 0 < w → 2*h ≤ PellFront.W w →
    (∀ i, i < h → Middle.pair ten w i = Middle.pair ten x i) →
    2*k ≤ PellFront.W (orbit 10 w t) ∧
    ∀ i, i < k → Middle.pair ten (orbit 10 w t) i = Middle.pair ten y i

theorem compose_guards {x h t y k u : Nat}
    (first : guarded ten x h t) (join : transfers x h t y k)
    (last : guarded ten y k u) : guarded ten x h (t+u) := by
  intro w p fit same i pi hi
  by_cases early : i ≤ t
  · exact first w p fit same i pi early
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
  have r := join w p fit same
  rw [Middle.shift]
  exact last _ (Ordinary.increasing ten p t).1 r.1 r.2 j (by omega) (by omega)

private theorem extend_quiet {x h t u : Nat}
    (p : 0 < x) (first : quiet 10 x t) (room : 2*h ≤ PellFront.W (orbit 10 x t))
    (last : guarded ten (orbit 10 x t) h u) : quiet 10 x (t+u) := by
  intro i hi
  by_cases early : i ≤ t
  · exact first i early
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
  rw [Middle.shift]
  exact last _ (Ordinary.increasing ten p t).1 room (fun _ _ => rfl) j (by omega) (by omega)

/-- Apply the separately computed finite hypotheses. The first conclusion
uses the first 100M tests of 196, the width there and the last guard.
The root counts also use the 62M checkpoint and its transfer. -/
theorem at200
    (first : quiet 10 196 100000000)
    (size62 : PellFront.W (orbit 10 196 62000000) = 25662446)
    (size100 : PellFront.W (orbit 10 196 100000000) = 41388546)
    (bridge : guarded ten (orbit 10 196 62000000) 25662446 38000000)
    (join : transfers (orbit 10 196 62000000) 25662446 38000000
      (orbit 10 196 100000000) 18500000)
    (last : guarded ten (orbit 10 196 100000000) 18500000 100000000) :
    quiet 10 196 200000000 ∧
    10^3382904*PellMiddle.tally 25662450 (hit (avoids 200000000)) ≤
      PellMiddle.tally 25662450 (avoids 200000000) ∧
    26*10^15794460 ≤ 10*PellMiddle.tally 25662450 (root (avoids 200000000)) := by
  have before : quiet 10 196 62000000 := fun i hi => first i (by omega)
  have joined := compose_guards bridge join last
  rw [show 38000000+100000000=138000000 by decide] at joined
  have counts := at62 before size62 joined
  rw [show 62000000+138000000=200000000 by decide] at counts
  have fit : 2*18500000 ≤ PellFront.W (orbit 10 196 100000000) := by
    rw [size100]
    decide
  have result := extend_quiet (by decide : 0 < 196) first fit last
  rw [show 100000000+100000000=200000000 by decide] at result
  exact ⟨result,counts⟩

#print axioms compose_guards
#print axioms at200
#print axioms at62
#print axioms merge
#print axioms schedule
#print axioms matching
#print axioms checkpoint
end DecimalMoment
