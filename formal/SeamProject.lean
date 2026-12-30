import SeamSamples

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open DecimalSignal (block legal passesBlock payload inputSum outputSum primitiveRow
  projection_test)

def leftSide (s i : Nat) := gate (left[s+i]?.getD 0)
def rightSide (s i : Nat) := gate (right[s+i]?.getD 0)
def sumAt (x d i : Nat) : Int := Middle.pair ten (O x i) d
def total := sumAt source 112

def compatible (s : Nat) :=
  (List.range 53).all fun i =>
    decide ((block[i]?.getD 1).toNat=radix (left[s+i]?.getD 0))

theorem column {s : Nat} (pos : 0<x) (tr : traces x d sample 153)
    (w : s+53≤153) (c : compatible s=true) :
    legal block (leftSide s) (rightSide s) (sumAt x d s) (sumAt x d (s+53)) := by
  apply DecimalExtension.walk.mpr
  refine ⟨fun i => sumAt x d (s+i),rfl,rfl,?_⟩
  intro i h
  rw [DecimalExtension.len] at h
  have g := of_decide_eq_true (List.all_eq_true.mp c i (List.mem_range.mpr h))
  have b := tr (s+i) (by omega)
  have q : atCut (O x (s+i)) d (left[s+i]?.getD 0) := b.1
  have r : atCut (O x (s+i)) (d+1) (right[s+i]?.getD 0) := b.2.1 _ rfl
  have t := DecimalStrip.full_cell (DecimalStrip.pos pos (s+i)) d
  rw [q.1,q.2,r.2,←g] at t
  refine ⟨_,_,_,t,rfl,?_⟩
  dsimp only [sumAt]
  rw [←Nat.add_assoc]
  change (↑(Middle.pair ten (next 10 (O x (s+i))) d) : Int)=_
  rw [Middle.pair,Nat.add_comm]

theorem project {s : Nat} (w : s+53≤153) (c : compatible s=true) :
    legal block (leftSide s) (rightSide s) (total s) (total (s+53)) :=
  column (by decide) reference w c

def observed (s : Nat) := payload block (leftSide s) (rightSide s)

theorem first :
    total 47=8 ∧ total 100=0 ∧ passesBlock (leftSide 47) (rightSide 47) := by
  have h := projection_test.mp (project (s:=47) (by decide) (by decide +kernel))
  exact ⟨h.1.trans (by decide +kernel),h.2.1.trans (by decide +kernel),h.2.2⟩

theorem second :
    total 100=0 ∧ total 153=3 ∧ passesBlock (leftSide 100) (rightSide 100) := by
  have h := projection_test.mp (project (s:=100) (by decide) (by decide +kernel))
  exact ⟨h.1.trans (by decide +kernel),h.2.1.trans (by decide +kernel),h.2.2⟩

theorem glued :
    legal block (leftSide 47) (rightSide 47) 8 0 ∧
    legal block (leftSide 100) (rightSide 100) 0 3 := by
  have p : legal block (leftSide 47) (rightSide 47) (total 47) (total 100) :=
    project (by decide) (by decide +kernel)
  have q : legal block (leftSide 100) (rightSide 100) (total 100) (total 153) :=
    project (by decide) (by decide +kernel)
  rwa [←first.1,←second.1,←second.2.1, and_iff_right p]

/-- Copy the first seam letter over the observed seventh letter.
The other 105 boundary readings are unchanged. -/
def reset (i : Nat) := if i=6 then gate (code 0) else leftSide 47 i
def loopSide (i : Nat) := gate (code (47+i))

def splice (l : Nat → Gate) := payload block l (rightSide 47)

theorem primitive :
    primitiveRow (observed 47)=121245695086725695098241024 ∧
    primitiveRow (observed 100)= -1430511474609375 ∧
    primitiveRow (splice reset)=128362389247995751393921024 ∧
    primitiveRow (splice loopSide)=124251944195753375968678524 := by
  decide +kernel

theorem failure {l : Nat → Gate} (h : 18<outputSum (splice l)) :
    ¬passesBlock l (rightSide 47) ∧
    ∀ a b, ¬legal block l (rightSide 47) a b := by
  have z : ¬passesBlock l (rightSide 47) := fun e => Int.not_lt.mpr e.2.1 h
  exact ⟨z,fun _ _ e => z (projection_test.mp e).2.2⟩

theorem no_reset :
    ¬passesBlock reset (rightSide 47) ∧
    ∀ a b, ¬legal block reset (rightSide 47) a b :=
  failure (by decide +kernel)

theorem no_loop :
    ¬passesBlock loopSide (rightSide 47) ∧
    ∀ a b, ¬legal block loopSide (rightSide 47) a b :=
  failure (by decide +kernel)

end DecimalSeam
