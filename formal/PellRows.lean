import PellCount

/-! Count all ordered choices of outer digits, excluding a leading zero. -/
namespace PellRows
open PellMiddle
open Coded (lead value digits correct)
open PellCut (center sums)
open PellFront (T target)
open DecimalDelay (block seen)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def face : List Nat → (W → Prop) → W → Prop
  | [], P, w => P w
  | q::qs, P, w => sums w 0 = q ∧ face qs P (center 1 w)

theorem pair (q : Nat) (qs : List Nat) (P : W → Prop) (w : W) (i j : D) :
    face (q::qs) P (pad i j w) ↔ i.val+j.val=q ∧ face qs P w := by
  rw [face,PellCut.middle,center]
  simp [sums,pad,Middle.atPos,Nat.add_comm]
  intro _
  rfl

theorem fits (qs : List Nat) (P : W → Prop) (w : W) (size : 2*qs.length ≤ w.length) :
    face qs P w ↔ block (sums w) 0 qs.length=qs ∧ P (center qs.length w) := by
  induction qs generalizing w with
  | nil => simp [face,center,block]
  | cons q qs ih =>
    simp only [List.length_cons] at size
    obtain ⟨i,j,u,rfl⟩ := PellCut.unpad w (by omega)
    rw [PellMiddle.length] at size
    rw [pair,ih u (by omega),List.length_cons,PellCut.middle,
        PellCut.peel i j u qs.length (by omega),List.cons.injEq,and_assoc]

def mark (qs : List Nat) (P : W → Prop) (w : W) := 0 < lead w ∧ face qs P w

def first (q : Nat) (u : D × D) := if 0 < u.1.val ∧ u.1.val+u.2.val=q then 1 else 0

def prod : List Nat → Nat
  | [] => 1
  | q::qs => splits q * prod qs

def ways (q : Nat) (qs : List Nat) := (allPairs.map (first q)).sum * prod qs

theorem count (n : Nat) (qs : List Nat) (P : W → Prop) :
    tally (n+2*qs.length) (face qs P) = prod qs * tally n P := by
  induction qs with
  | nil =>
    have s : face [] P = P := by funext w; rfl
    rw [s,prod,Nat.one_mul]; rfl
  | cons q qs ih =>
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc,
        one _ q _ _ (pair q qs P),ih,prod,Nat.mul_assoc]

theorem marked (n q : Nat) (qs : List Nat) (P : W → Prop) :
    tally (n+2*(q::qs).length) (mark (q::qs) P) = ways q qs * tally n P := by
  let m := n+2*qs.length
  have e (u : D × D) :
      tally m (fun w => mark (q::qs) P (pad u.1 u.2 w)) =
      first q u*tally m (face qs P) + first q u*0 := by
    have h (w : W) : mark (q::qs) P (pad u.1 u.2 w) ↔
        (0 < u.1.val ∧ u.1.val+u.2.val=q) ∧ face qs P w := by
      rw [mark,pair,and_assoc]; rfl
    by_cases a : 0 < u.1.val ∧ u.1.val+u.2.val=q
    · simp only [h,a,true_and,first,ite_true,Nat.one_mul,Nat.mul_zero,Nat.add_zero]
    · simp only [h,a,false_and,first,ite_false,empty,Nat.zero_mul,Nat.add_zero]
  change tally (m+2) _ = _
  rw [tally]
  simp only [e]
  rw [linear,Nat.mul_zero,Nat.add_zero,show m=n+2*qs.length by rfl,count,ways,Nat.mul_assoc]

abbrev A := mark [7,13,12] PellInverse.Nines
abbrev B := mark [7,13,17] (Pass 1 0)
abbrev C := mark [7,18,2] PellSources.Full
abbrev D0 := mark [7,18,7] (fun w => PellInverse.Zero w ∨ Pass 0 0 w)
abbrev E := mark [1,13,7,16] (Pass 1 0)

theorem weights :
    ways 7 [13,12]=294 ∧ ways 7 [13,17]=84 ∧ ways 7 [18,2]=21 ∧
    ways 7 [18,7]=56 ∧ ways 1 [13,7,16]=144 := by decide +kernel

/-- Canonical decimal inputs, read most significant digit first. -/
def source (n : Nat) (w : W) :=
  0 < lead w ∧ T (T (T (value w))) = target n

theorem size {w : W} (p : 0 < lead w) :
    PellFront.W (value w) = w.length ∧ 0 < value w ∧
    Middle.pair ten (value w) = sums w := by
  have e := (correct ten w p).2
  refine ⟨by simp only [PellFront.W,Middle.width,e,List.length_reverse],?_,?_⟩
  · have := (correct ten w p).1
    cases w with
    | nil => simp [lead] at p
    | cons => simp at this; omega
  · funext i
    simp only [Middle.pair,Middle.high,Middle.low,sums,e,List.reverse_reverse]

theorem short (n : Nat) (w : W) (s : w.length=n+7) :
    source n w ↔ A w ∨ B w ∨ C w ∨ D0 w := by
  by_cases p : 0 < lead w
  · obtain ⟨h,pos,r⟩ := size p
    rw [source,PellSources.sources pos]
    have f (a b c : Nat) (P : W → Prop) := fits [a,b,c] P w (by simp; omega)
    simp [A,B,C,D0,mark,p,f,seen,r,(correct ten w p).2,h,s,PellSources.first]
  · simp [source,p,A,B,C,D0,mark]

theorem long (n : Nat) (w : W) (s : w.length=n+8) : source n w ↔ E w := by
  by_cases p : 0 < lead w
  · obtain ⟨h,pos,r⟩ := size p
    rw [source,PellSources.sources pos]
    have f := fits [1,13,7,16] (Pass 1 0) w (by simp; omega)
    simp [E,mark,p,f,seen,r,(correct ten w p).2,h,s]
  · simp [source,p,E,mark]

end PellRows
