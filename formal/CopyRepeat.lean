import CopyBuild

/-! Every ten steps of these two arrays consume exactly six pairs. -/
namespace Guard.Budget.Pattern
open Middle (width low high pair upper lower next)
open Ordinary (orbit)

def need (i : Nat) := i/2 + (i+9)/10

theorem needStep (i : Nat) : need (i+1) = need i + used true i := by
  simp only [need,used,extra,growth,Bool.true_and,beq_iff_eq]
  split <;> omega

structure Ready (n v k i d : Nat) : Prop where
  cp : Copies ten n v k
  ref : Fits false i v 0 d
  mid : Fits true i n (width ten v+k) d

variable {n v k i d : Nat}

theorem Ready.charge (s : Ready n v k i (d+3)) :
    cost n v k = used true i := by
  have p : 0 < width ten v := Middle.width_pos ten s.cp.pos
  have a := s.cp.room
  have high := s.mid.highBit (j:=0) (Middle.positive ten (by omega)) (by omega)
  have e : max (h true i 0) (growth i) = used true i := (initial true i).2.1
  unfold cost
  rw [s.ref.refGain s.cp.pos,Nat.max_comm]
  exact (congrArg (fun z => max z (growth i)) high).trans e

theorem Ready.advance (s : Ready n v k i (d+3)) (fit : used true i ≤ k) :
    Ready (next 10 n) (next 10 v) (k-used true i) (i+1) d := by
  have p : 0 < width ten v := Middle.width_pos ten s.cp.pos
  have room := s.cp.room
  have pos := Middle.positive ten (n:=n) (by omega)
  have costed := s.charge
  have refRise := s.ref.refGain s.cp.pos
  have len : width ten (next 10 v) = width ten v + upper ten v 0 := (Middle.grows ten v s.cp.pos).1
  have hit : cost n v k ≤ k := by omega
  have rise := (equalRise s.cp (by unfold cost at hit; omega)).trans refRise
  have z : lower ten n (width ten v+k) = 0 := blankLow s.cp (by omega) (by omega) (by unfold cost at hit; omega)
  have keep := preserved s.cp hit
  rw [costed] at keep
  have spent : used true i = growth i + extra true i := rfl
  refine ⟨keep,s.ref.refStep s.cp.pos,s.mid.nextRow pos z rise (by omega) ?_ ?_⟩
  · intro one
    have r := fringe s.cp (by omega)
    have on := s.mid.highBit (j:=0) pos (by omega)
    rw [show width ten (next 10 v)+(k-used true i) = width ten v+k-1+upper ten n 0 by omega]
    exact r.trans on
  · intro one
    have : growth i = 0 := by have := stepCost i; omega
    have b := (low_zero ten (s.cp.blank (width ten v+k-1) (by omega) (by omega))).2
    have c := blankLow s.cp (j:=width ten v+k-1) (by omega) (by omega) (by omega)
    rw [show width ten (next 10 v)+(k-used true i) = width ten v+k-1 by omega]
    exact b.trans c

theorem Ready.travel {t : Nat} (s : Ready n v k 0 (d+3*t)) (fit : need t ≤ k) :
    Ready (orbit 10 n t) (orbit 10 v t) (k-need t) t d := by
  induction t generalizing d with
  | zero => simpa [need,orbit] using s
  | succ t ih =>
    rw [needStep] at fit ⊢
    rw [show d+3*(t+1) = d+3+3*t by omega] at s
    have m := ih s (by omega)
    rw [show k-(need t+used true t) = k-need t-used true t by omega]
    exact m.advance (by omega)

theorem Ready.collision (s : Ready n v 0 i 3) (last : i%10 = 9) :
    ¬ Same ten (next 10 n) (next 10 v) (width ten (next 10 v)) := by
  have grow : upper ten v 0 = 1 := by
    rw [s.ref.refGain (d:=0) s.cp.pos]
    unfold growth
    omega
  have a := atStart s.cp
  have b : pair ten n (width ten v) = 9 := (s.mid 0 (by omega)).trans (firstSum i last)
  have c := (lowEq n (width ten v)).2
  rw [b,a,grow] at c
  have size : width ten (next 10 v) = width ten v+upper ten v 0 := (Middle.grows ten v s.cp.pos).1
  have h := (Middle.grows ten v s.cp.pos).2 grow
  rw [mirror ten _ (by omega), show width ten (next 10 v)-1-0 = width ten v by omega] at h
  intro same
  have eq := (same (width ten v) (by omega)).1
  omega

#print axioms Ready.travel
#print axioms Ready.collision
end Guard.Budget.Pattern
