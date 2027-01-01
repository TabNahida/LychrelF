import NineFrame
import NineRate

/-! Two entry profiles. Each middle accepted by the corresponding graph
extends to all legal ordered splits of the eight specified outer sums. -/
namespace Nine
open Coded (value mirrorSum lead)
open PellMiddle
open PellFront (T)
open PellCut (sums hi lo)
open PellRows (mark)
open Ordinary (orbit rev)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {x q n g : Nat} {qs : List Nat} {z : Box} {zs : List Box} {w : W}

/-- All times 0 through 8 are nonpalindromic. The first and last copies
in row 9 start g+8 places apart. -/
def reaches (g : Nat) (w : W) := 0 < lead w ∧ early 9 (value w) ∧
    orbit 10 (value w) 9 = target g

def gate (q : Nat) (qs : List Nat) (x g : Nat) (z : Box) (zs : List Box) :=
  q%2=1 ∧ (q::qs).length=8 ∧ extra 9 x=g ∧
  glue x (hi (q::qs)) (lo (q::qs)) z ∧ guide 8 (x/64) z zs=true

instance (q : Nat) (qs : List Nat) (x g : Nat) (z : Box) (zs : List Box) :
    Decidable (gate q qs x g z zs) := by unfold gate; infer_instance

theorem enter (h : gate q qs x g z zs) (l : w.length=n+16)
    (s : mark (q::qs) (route 9 x) w) : reaches (n+g) w := by
  obtain ⟨odd,len,grow,left,right⟩ := h
  have dig := (Coded.correct ten w s.1).2
  have r : rev 10 (value w) = value w.reverse := by rw [Ordinary.reversal ten,dig]
  have neq : value w ≠ rev 10 (value w) := by
    intro e
    have t := (Ordinary.palindrome ten _).mp e
    rw [dig,List.reverse_reverse] at t
    have f : sums w 0 = q := s.2.1
    rw [sums,t] at f
    omega
  have fit : 2*(q::qs).length ≤ w.length := by omega
  obtain ⟨u,v⟩ := (PellRows.fits _ _ _ fit).mp s.2
  obtain ⟨d,c⟩ := PellCut.remove _ _ fit
  rw [u,len] at c
  rw [len] at v d
  obtain ⟨y,f,k⟩ := v
  have eq : T (value w) = side z y := by
    change value w+rev 10 (value w) = _
    rw [r,← mirrorSum,c,attach left f]
  have span : y.length+extra 8 (x/64) = n+g := by
    obtain ⟨m,a,_,rfl⟩ := f
    rw [extra] at grow
    rw [List.length_append,a]
    omega
  obtain ⟨t,o⟩ := realize right k
  rw [span] at o
  refine ⟨s.1,⟨neq,?_⟩,?_⟩
  · rw [eq]; exact t
  · rw [show 9=8+1 by decide,shift,eq]; exact o

theorem copies {u : Node} (h : gate q qs x g z zs) (entry : u.states=[x]) (n : Nat) :
    PellRows.ways q qs * count n u ≤ tally (n+16) (reaches (n+g)) := by
  have same : accepts u = route 9 x := by
    funext w
    simp [accepts,entry]
  have base := PellRows.marked n q qs (route 9 x)
  rw [h.2.1] at base
  rw [count,same,← base]
  apply PellLengths.mono
  exact fun _ l s => enter h l s

def common : List Box := [
  ⟨[1,4,2,5,7,3,0,7],[6,9,2,7,6,2,3,1]⟩,
  ⟨[2,7,5,2,4,6,0,3],[3,9,6,5,1,4,7,2]⟩,
  ⟨[5,4,9,4,0,2,9,7],[7,0,2,9,4,0,4,4]⟩,
  ⟨[9,8,9,8,9,5,0,5],[4,9,4,9,8,9,8,9]⟩,
  ⟨[1,9,7,9,7,9,0,0],[0,0,0,9,7,9,7,8]⟩,
  ⟨[1,0,7,7,7,6,9,0],[0,1,0,7,7,7,6,9]⟩,
  ⟨[1,0,7,5,5,4,7,0],[1,0,7,5,5,4,7,0]⟩]

theorem even_copies {u : Node} (entry : u.states=[1143976384281064]) (n : Nat) :
    7938000*count n u ≤ tally (n+16) (reaches (n+5)) := by
  have g : gate 9 [12,6,9,1,9,8,9] 1143976384281064 5
      ⟨[1,0,2,6,9,1,9,8],[9,8,9,1,9,7,2,9]⟩
      (⟨[1,0,3,0,6,1,1,8],[8,8,1,1,5,9,3,0]⟩ :: common) := by decide +kernel
  have k := copies g entry n
  rw [show PellRows.ways 9 [12,6,9,1,9,8,9]=7938000 by decide +kernel] at k
  exact k

theorem odd_copies {u : Node} (entry : u.states=[1143976384281026]) (n : Nat) :
    364500*count n u ≤ tally (n+16) (reaches (n+4)) := by
  have g : gate 5 [1,4,17,14,10,8,8] 1143976384281026 4
      ⟨[5,1,5,8,5,0,8,9],[8,9,1,5,7,4,1,5]⟩
      (⟨[1,0,3,0,6,0,2,8],[8,7,2,1,5,9,3,0]⟩ :: common) := by decide +kernel
  have k := copies g entry n
  rw [show PellRows.ways 5 [1,4,17,14,10,8,8]=364500 by decide +kernel] at k
  exact k

end Nine
