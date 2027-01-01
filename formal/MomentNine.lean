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

#print axioms at62
#print axioms merge
#print axioms schedule
#print axioms matching
#print axioms checkpoint
end DecimalMoment
