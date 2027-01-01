import PellLimb

/-! From an outer prefix to the exact condition on the middle. -/
namespace PellInverse
open Coded (value mirrorSum)
open PellMiddle (W Pass scale)
open PellCut (Section leading hi lo)
open PellFront (T target)
open DecimalDelay (block seen)
open Guard.Budget (ten)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {a h n x k : Nat} {w : W}

def Zero (u : W) := mirrorSum u = 0
def Nines (u : W) := mirrorSum u+1 = scale u
def Either (u : W) := mirrorSum u = 0 ∨ mirrorSum u+1 = scale u

def Read (a h : Nat) (P : W → Prop) (w : W) :=
  ∃ u : W, u.length=w.length ∧ mirrorSum w+a = h*scale w+value u ∧ P u

private theorem lift (w : W) (a h : Nat) (P : W → Prop) (goal : Prop)
    (cut : goal → h*scale w ≤ mirrorSum w+a ∧ mirrorSum w+a < h*scale w+scale w)
    (calcStep : ∀ u : W, u.length=w.length → mirrorSum w+a=h*scale w+value u →
      (goal ↔ P u)) : goal ↔ Read a h P w := by
  constructor
  · intro e
    obtain ⟨l,r⟩ := cut e
    obtain ⟨v,s,z⟩ := EndpointGrowth.fixed_width ten w.length
        (mirrorSum w+a-h*scale w) (show _ < scale w by omega)
    have eq : mirrorSum w+a = h*scale w+value v := by omega
    exact ⟨v,s,eq,(calcStep v s eq).mp e⟩
  · rintro ⟨v,s,z,u⟩
    exact (calcStep v s z).mpr u

private theorem edge3 (e : Section x 3 (n+1) w) (goal : T (T (T x)) = target n) :
    PellFront.W (T x) = 3+(w.length+3) ∧
    PellFront.short (seen x 3) (block (Middle.high ten (T x)) 0 3) := by
  obtain ⟨r,l,_⟩ := e
  have p : 0 < x := Middle.positive ten (show 0 < PellFront.W x by omega)
  obtain ⟨s,u⟩ := PellFront.front p goal
  refine ⟨by omega,?_⟩
  rcases u with u|u
  · omega
  · exact u.2

theorem case843 (e : Section x 3 (n+1) w) (q : seen x 3 = [7,13,12]) :
    T (T (T x)) = target n ↔ Read 1 1 Zero w := by
  have ⟨r,l,b⟩ := e
  rw [q] at b
  change T x = (842*scale w+mirrorSum w)*1000+1337 at b
  apply lift
  · intro goal
    obtain ⟨d,u⟩ := edge3 (w:=w) e goal
    rw [q] at u
    have z : block (Middle.high ten (T x)) 0 3 = [8,4,3] := by
      simpa [PellFront.short] using u
    have r := leading d z
    rw [Nat.pow_add,show hi [8,4,3] = 843 by rfl] at r
    unfold scale at *
    omega
  · intro u len eq
    have sc : scale u = scale w := by simp [scale,len]
    have t : T x = (843*scale u+value u)*1000+337 := by
      rw [b,sc]
      grind
    have goal : target n = 7436*(1000*scale u+1) := by
      rw [target,scale,len,l,show n+4=n+1+3 by omega,Nat.pow_add]
      grind
    rw [goal,t]
    exact PellFinish.stage843 u (by omega)

theorem case847 (e : Section x 3 (n+1) w) (q : seen x 3 = [7,13,17]) :
    T (T (T x)) = target n ↔ Read 1 0 Either w := by
  have ⟨r,l,b⟩ := e
  rw [q] at b
  change T x = (847*scale w+mirrorSum w)*1000+1837 at b
  apply lift
  · intro goal
    obtain ⟨d,u⟩ := edge3 (w:=w) e goal
    rw [q] at u
    have z : block (Middle.high ten (T x)) 0 3 = [8,4,7] := by
      simpa [PellFront.short] using u
    have r := leading d z
    rw [Nat.pow_add,show hi [8,4,7] = 847 by rfl] at r
    unfold scale at *
    omega
  · intro u len eq
    have sc : scale u = scale w := by simp [scale,len]
    have t : T x = (847*scale u+value u)*1000+837 := by
      rw [b,sc]
      grind
    have goal : target n = 7436*(1000*scale u+1) := by
      rw [target,scale,len,l,show n+4=n+1+3 by omega,Nat.pow_add]
      grind
    rw [goal,t]
    exact PellFinish.stage847 u (by omega)

theorem case883 (e : Section x 3 (n+1) w) (q : seen x 3 = [7,18,2]) :
    T (T (T x)) = target n ↔ Read 0 1 Zero w := by
  have ⟨r,l,b⟩ := e
  rw [q] at b
  change T x = (882*scale w+mirrorSum w)*1000+387 at b
  apply lift
  · intro goal
    obtain ⟨d,u⟩ := edge3 (w:=w) e goal
    rw [q] at u
    have z : block (Middle.high ten (T x)) 0 3 = [8,8,3] := by
      simpa [PellFront.short] using u
    have r := leading d z
    rw [Nat.pow_add,show hi [8,8,3] = 883 by rfl] at r
    unfold scale at *
    omega
  · intro u len eq
    have sc : scale u = scale w := by simp [scale,len]
    have t : T x = (883*scale u+value u)*1000+387 := by
      rw [b,sc]
      grind
    have goal : target n = 7436*(1000*scale u+1) := by
      rw [target,scale,len,l,show n+4=n+1+3 by omega,Nat.pow_add]
      grind
    rw [goal,t]
    exact PellFinish.stage883 u (by omega)

theorem case887 (e : Section x 3 (n+1) w) (q : seen x 3 = [7,18,7]) :
    T (T (T x)) = target n ↔ Read 0 0 Either w := by
  have ⟨r,l,b⟩ := e
  rw [q] at b
  change T x = (887*scale w+mirrorSum w)*1000+887 at b
  apply lift
  · intro goal
    obtain ⟨d,u⟩ := edge3 (w:=w) e goal
    rw [q] at u
    have z : block (Middle.high ten (T x)) 0 3 = [8,8,7] := by
      simpa [PellFront.short] using u
    have r := leading d z
    rw [Nat.pow_add,show hi [8,8,7] = 887 by rfl] at r
    unfold scale at *
    omega
  · intro u len eq
    have sc : scale u = scale w := by simp [scale,len]
    have t : T x = (887*scale u+value u)*1000+887 := by
      rw [b,sc]
      grind
    have goal : target n = 7436*(1000*scale u+1) := by
      rw [target,scale,len,l,show n+4=n+1+3 by omega,Nat.pow_add]
      grind
    rw [goal,t]
    exact PellFinish.stage887 u (by omega)

theorem case2386 (e : Section x 4 n w) (q : seen x 4 = [1,13,7,16]) :
    T (T (T x)) = target n ↔ Read 1 0 Nines w := by
  have ⟨r,l,b⟩ := e
  rw [q] at b
  change T x = (2386*scale w+mirrorSum w)*10000+16831 at b
  apply lift
  · intro goal
    have pos : 0 < x := Middle.positive ten (show 0 < PellFront.W x by omega)
    obtain ⟨s,u⟩ := PellFront.front pos goal
    have d : PellFront.W (T x) = 4+(w.length+4) := by omega
    have z : block (Middle.high ten (T x)) 0 4 = [2,3,8,6] := by
      rcases u with u|u
      · exact u.2.2
      · omega
    have r := leading d z
    rw [Nat.pow_add,show hi [2,3,8,6] = 2386 by rfl] at r
    unfold scale at *
    omega
  · intro u len eq
    have sc : scale u = scale w := by simp [scale,len]
    have t : T x = (2386*scale u+value u)*10000+6831 := by
      rw [b,sc]
      grind
    have goal : target n = 7436*(10000*scale u+1) := by
      rw [target,scale,len,l,Nat.pow_add]
      grind
    rw [goal,t]
    exact PellFinish.stage2386 u

end PellInverse
