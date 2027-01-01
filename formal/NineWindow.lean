import NineOpenRate

/-! Describe the exact outside digits reached on step nine. Starting
a guard on this row requires a certificate covering the displayed ends,
not just a statement about one nine-step orbit. -/
namespace Nine.Open
open Coded (value mirrorSum lead)
open Ordinary (orbit rev)
open PellMiddle
open PellFront (T)
open PellCut (hi lo sums)
open PellRows (mark)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {x n t q r L : Nat} {p : Box} {ps : List Box} {w : W}

def block : W := [1,0,7,5,5,4,7,0]
def window (n : Nat) (v : W) :=
  value (block ++ (List.replicate n 0 ++ (v ++ List.replicate n 0) ++ block))

def reaches (n : Nat) (w : W) := 0 < lead w ∧ early 9 (value w) ∧
    ∃ v, orbit 10 (value w) 9 = window n v

theorem realize (g : guide t x p ps=true) (h : path t x n w) :
    early t (side p w) ∧ ∃ v, orbit 10 (side p w) t=window n v := by
  induction t generalizing x p ps w with
  | zero =>
    simp only [guide,decide_eq_true_eq] at g
    obtain ⟨v,e⟩ := h
    refine ⟨trivial,v,?_⟩
    let z : Box := ⟨block,block⟩
    change side p w=side z (List.replicate n 0 ++ (v ++ List.replicate n 0))
    rw [← e,side,side,Coded.val_wrap _ _ (g.1.1.trans g.1.2.1.symm),
        Coded.val_wrap z _ (by rfl),g.1.1,g.2.1,g.2.2]
    rfl
  | succ t ih =>
    cases ps with
    | nil => simp [guide] at g
    | cons p' ps =>
      simp only [guide,Bool.and_eq_true,decide_eq_true_eq] at g
      obtain ⟨v,f,r⟩ := h
      rw [early,shift,advance_box g.1.1 g.1.2.2 f]
      obtain ⟨a,b⟩ := ih g.2 r
      exact ⟨⟨distinct _ g.1.1 g.1.2.1,a⟩,b⟩

def outside := [9,12,6,9,1,9,8,9]

private theorem enter (l : w.length=L+16)
    (s : mark outside (path 9 1143976384281064 n) w) : reaches n w := by
  have gate0 : gate 9 [12,6,9,1,9,8,9] 1143976384281064 5
      ⟨[1,0,2,6,9,1,9,8],[9,8,9,1,9,7,2,9]⟩
      (⟨[1,0,3,0,6,1,1,8],[8,8,1,1,5,9,3,0]⟩ :: common) := by decide +kernel
  obtain ⟨_,_,_,left,right⟩ := gate0
  have dig := (Coded.correct ten w s.1).2
  have r : rev 10 (value w) = value w.reverse := by rw [Ordinary.reversal ten,dig]
  have neq : value w ≠ rev 10 (value w) := by
    intro e
    have t := (Ordinary.palindrome ten _).mp e
    rw [dig,List.reverse_reverse] at t
    have f : sums w 0=9 := s.2.1
    rw [sums,t] at f
    omega
  have fit : 2*outside.length ≤ w.length := by rw [show outside.length=8 by rfl]; omega
  obtain ⟨u,v⟩ := (PellRows.fits _ _ _ fit).mp s.2
  obtain ⟨d,c⟩ := PellCut.remove _ _ fit
  rw [u,show outside.length=8 by rfl] at c
  obtain ⟨v',f,k⟩ := v
  have a := attach left f
  have eq : T (value w) = side ⟨[1,0,2,6,9,1,9,8],[9,8,9,1,9,7,2,9]⟩ v' := by
    change value w+rev 10 (value w) = _
    rw [r,← mirrorSum,c]
    exact a
  obtain ⟨t,o⟩ := realize right k
  refine ⟨s.1,⟨neq,?_⟩,?_⟩
  · rw [eq]; exact t
  · rw [show 9=8+1 by decide,shift,eq]; exact o

theorem frame_count {y : Node} (e : y.states=[1143976384281064]) (r n : Nat) :
    7938000*total r n y ≤ tally (2*n+r+16) (reaches n) := by
  have same : accepts n y = path 9 1143976384281064 n := by
    funext w; simp [accepts,e]
  have c := PellRows.marked (2*n+r) 9 [12,6,9,1,9,8,9] (path 9 1143976384281064 n)
  rw [show PellRows.ways 9 [12,6,9,1,9,8,9]=7938000 by decide +kernel] at c
  rw [total,same,← c]
  apply PellLengths.mono
  exact fun _ l a => enter l a

def safe (n t : Nat) := ∀ v, DecimalDelay.guard (window n v) t

theorem inherits (a : reaches n w) (g : safe n t) : PellLengths.avoids (9+t) w := by
  obtain ⟨l,h,v,c⟩ := a
  refine ⟨l,?_⟩
  intro i e
  by_cases b : i < 9
  · exact before_nine h b
  have no : window n v ≠ rev 10 (window n v) := by
    let u := List.replicate n (0 : D) ++ (v ++ List.replicate n 0)
    exact distinct (p:=⟨block,block⟩) u (by decide +kernel) (by decide +kernel)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ i by omega)
  have eq (i : Nat) : orbit 10 (value w) (9+i) = orbit 10 (window n v) i := by
    induction i with
    | zero => exact c
    | succ i ih => rw [← Nat.add_assoc,orbit,ih,orbit.eq_2 10 (window n v)]
  rw [eq]
  by_cases z : d=0
  · rw [z]; exact no
  · exact g v d (by omega) (by omega)

end Nine.Open
