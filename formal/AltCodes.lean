import AltWalks

/-! The low pair and the first high letter distinguish all the
maximizers. The projected list repeats exactly after eight steps. -/
namespace Ribbon.Farey.Alt
open AltCount
set_option maxHeartbeats 80000000
set_option maxRecDepth 4096
variable {x z v : Nat}

def allStates : List State := [0,1,2,3]

def starts (v x z : Nat) :=
  allStates.flatMap fun p => allStates.flatMap fun q => allStates.flatMap fun h =>
    walks v (extra v) (2-x) (2-z) p q h q h

def sectionAt (v x z : Nat) : List Record :=
  (starts v x z).map (fun w => (x,z,w))

def ascendingList (v : Nat) :=
  sectionAt v 0 1 ++ sectionAt v 0 2 ++ sectionAt v 1 2

abbrev Label := Nat × Nat × Nat

def label (a : Record) : Label := (a.1,a.2.1,first a.2.2)

def labels (i : Nat) : List Label :=
  if i=1 then [(0,1,0),(1,2,2),(1,2,1)] else
  if i=7 then [(0,1,0)] else [(1,2,0)]

theorem sectionStep (lt : x<z) (u : z<3) (hv : 8≤v) :
    (sectionAt (v+8) x z).map label=(sectionAt v x z).map label := by
  have same : extra (v+8)=extra v := by unfold extra;rw [Nat.add_mod_right]
  have e : (starts (v+8) x z).map first=(starts v x z).map first := by
    unfold starts
    rw [same]
    simp only [List.map_flatMap]
    apply congrArg (List.flatMap · allStates);funext p
    apply congrArg (List.flatMap · allStates);funext q
    apply congrArg (List.flatMap · allStates);funext h
    exact sameFirst (by omega) (by omega) (by omega) (by unfold extra;split <;> omega)
  simpa only [sectionAt,List.map_map,Function.comp_def,label] using
    congrArg (List.map (fun y => (x,z,y))) e

theorem eightStep (hv : 8≤v) :
    (ascendingList (v+8)).map label=(ascendingList v).map label := by
  simp only [ascendingList,List.map_append,sectionStep (by decide : 0<1) (by decide) hv,
    sectionStep (by decide : 0<2) (by decide) hv,sectionStep (by decide : 1<2) (by decide) hv]

def Check (v : Nat) := (ascendingList v).map label=labels (v%8)
instance (v : Nat) : Decidable (Check v) := by unfold Check;infer_instance

theorem check3 : Check 3 := by decide +kernel
theorem check5 : Check 5 := by decide +kernel
theorem check7 : Check 7 := by decide +kernel
theorem check9 : Check 9 := by decide +kernel
theorem check11 : Check 11 := by decide +kernel
theorem check13 : Check 13 := by decide +kernel
theorem check15 : Check 15 := by decide +kernel

theorem quotient (hv : 3≤v) (odd : v%2=1) :
    (ascendingList v).map label=labels (v%8) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases l : 16≤v
    · have e := eightStep (v:=v-8) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [e,ih (v-8) (by omega) (by omega) (by omega),show (v-8)%8=v%8 by omega]
    rcases show v=3 ∨ v=5 ∨ v=7 ∨ v=9 ∨ v=11 ∨ v=13 ∨ v=15 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check3
    · exact check5
    · exact check7
    · exact check9
    · exact check11
    · exact check13
    exact check15

#print axioms quotient
end Ribbon.Farey.Alt
