import ThresholdData

/-! Each selected class has exactly one positive predecessor that itself admits a predecessor. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

def core (r : Nat) := middle (if r=0 then none else some 1)

theorem total_size (p : qs∈tray n k) (r : Nat) :
    (family 18 qs (core r)).length=4*3^k := by
  rw [family_size,show (firstPairs 18).length=1 by decide +kernel,Nat.one_mul,(walk p).2.1]

theorem single_hit (p : qs∈tray n k) (r : Nat) :
    (nonroots 18 qs (core r)).length=1 := by
  have f : family 18 qs (core r)=flank (18::qs) [core r] :=
    List.filter_eq_self.mpr (fun _ h => decide_eq_true (leading h))
  have e : nonroots 18 qs (core r) = (flank (18::qs) [core r]).filter (fun w => state w .a) := by
    rw [nonroots,f]
    apply List.filter_congr
    intro w h
    obtain ⟨v,_,rfl⟩ := nines h
    have u : lead (wrap 9 v 9)=9 := rfl
    simp [either,same,smaller,u]
  have a : run (18::qs) .a=[.b] := by
    rw [run,show edges 18 .a=[.a] by decide +kernel]
    simp [(walk p).2.2.1]
  rw [e,DecimalMiddle.fixed,a]
  unfold core
  split <;> decide +kernel

theorem length_ok (p : qs∈tray n k) (small : r≤1) (i : w∈family 18 qs (core r)) :
    w.length=2*n+6+r := by
  have h := profileWidth (profile.mp (List.mem_filter.mp i).1)
  unfold span at h
  rw [List.length_cons,(walk p).1] at h
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> simp [middle] at h <;> omega

theorem nonpal (p : qs∈tray n k) (i : w∈family 18 qs v) :
    value w≠Ordinary.rev 10 (value w) := by
  have s := mismatch (List.mem_filter.mp i).1 (List.mem_cons_of_mem _ (walk p).2.2.2)
  intro e
  have d := (Ordinary.palindrome (by decide : 1<10) _).mp e
  rw [(Coded.correct (by decide : 1<10) w (leading_of i)).2,List.reverse_reverse] at d
  exact s d.symm

#print axioms single_hit
#print axioms nonpal
end DecimalThreshold
