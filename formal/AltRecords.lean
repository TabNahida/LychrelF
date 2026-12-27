import AltSpelling

/-! Relate the seven residue checks to arbitrary positive integer
additions by extracting and joining the carries of all three runs. -/
namespace Ribbon.Farey.Alt
open Overlap
set_option maxHeartbeats 7500000
variable {x z v a b : Nat} {w : List Nat} {Y : Word} {P : Path}

theorem everyState (p : State) : p ∈ allStates := by
  rcases states p with rfl|rfl|rfl|rfl <;> decide

theorem explicit (odd : v%2=1) (dy : Digits 3 Y) (py : Period Y v)
    (e : Film (2*v+extra v) a b Y P) :
    digitsAt v Y ∈ walks v (extra v) a b (P 0) (P v) (P (2*v)) (P v) (P (2*v)) := by
  have t : Fits v (extra v) a b Y P (fun i => P (i+v)) (fun i => P (i+2*v)) := by
    intro i f
    refine ⟨dy i,e i (by omega),?_,?_⟩
    · have k := e (i+v) (by omega)
      rw [py i,plus odd,show i+v+1=i+1+v by omega] at k
      exact k
    intro w
    have k := e (i+2*v) (by omega)
    rw [twice,show i+2*v=i+v+v by omega,py,py,
        show i+v+v+1=i+1+2*v by omega,show i+v+v=i+2*v by omega] at k
    exact k
  simpa only [Nat.zero_add,show v+v=2*v by omega] using encode t

theorem backToColumns (lt : x<z) (hz : z<3)
    (g : Film (2*v+extra v) (2-x) (2-z) Y P) :
    AltCount.Path 3 x z Y (2*v+extra v) := by
  have hx : x<3 := by omega
  have complement (i) : alt x z i=2-alt (2-x) (2-z) i := by unfold alt;split <;> omega
  refine ⟨fun i => decide (down (P i)=1),fun i => decide (Ribbon.up (P i)=0),?_⟩
  intro i u
  have r := g i u
  have y : alt (2-x) (2-z) i<3 := by unfold alt;split <;> omega
  rw [complement]
  refine ⟨r.to_column (by decide) y,?_⟩
  have eq (p : State) : (decide (down p=1)).toNat=down p := by
    rcases states p with rfl|rfl|rfl|rfl <;> decide
  have l : alt (2-x) (2-z) i+down (P i)≤3-1+3*down (P (i+1)) := r.2.1
  have m : 3*down (P (i+1))≤3-1+alt (2-x) (2-z) i+down (P i) := r.2.2
  simp only [eq];omega

theorem startsSpec (hv : 3≤v) (odd : v%2=1) (lt : x<z) (hz : z<3) :
    w ∈ starts v x z ↔ AltCount.Shows 3 v (2*v+extra v) (x,z,w) := by
  simp only [starts,List.mem_flatMap,everyState,true_and]
  constructor
  · rintro ⟨p,q,h,e⟩
    obtain ⟨Y,P,Q,T,d,l,k,o,s,t,rfl⟩ := recover e
    have g := joined odd (show extra v≤v by unfold extra;split <;> omega) d
      (s.trans k.symm) (t.trans o.symm)
    have dy : Digits 3 (repeatAt v Y) := fun i => (d _ (Nat.mod_lt i (by omega))).1
    have py : Period (repeatAt v Y) v := fun i => by unfold repeatAt;rw [Nat.add_mod_right]
    have high := bestPrimitive (by omega) (by omega) (by omega) odd dy py g
    refine ⟨by change x<3;omega,hz,Nat.ne_of_lt lt,digitsLen _ _,repeatAt v Y,?_,dy,high,
       backToColumns lt hz g⟩
    intro i u
    change i<(digitsAt v Y).length at u
    rw [digitsLen] at u
    unfold repeatAt
    rw [Nat.mod_eq_of_lt u];exact atIndex _ _ _ u
  rintro ⟨_,_,_,len,Y,g,dy,py,c,d,e⟩
  let P := fun i => state (c i) (d i)
  have h : Film (2*v+extra v) (2-x) (2-z) Y P := by
    intro i t
    have eq : alt (2-x) (2-z) i=2-alt x z i := by unfold alt;split <;> rfl
    rw [eq]
    have l : alt x z i<3 := by unfold alt;split <;> omega
    exact Line.of_column (by decide) l (e i t).1 (e i t).2
  rw [spellsAt (w:=w) g len]
  exact ⟨P 0,P v,P (2*v),explicit odd dy py.1 h⟩

#print axioms startsSpec
end Ribbon.Farey.Alt
