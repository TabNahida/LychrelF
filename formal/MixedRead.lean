import MixedStep

/-! One phase suffices to read every code. A terminal and a wrapping
block can share a marker since they have different lengths. -/
namespace Mixed
open Coded SwitchLayer SwitchStep
set_option maxHeartbeats 1800000
variable {b d : Nat} {ι : Type} {r : Phase b ι} {hb : 1<b}

def ends (d : Nat) (x : Word b) := (x.take d,x.reverse.take d)

def neutral (hb : 1<b) (r : Phase b ι) :=
  ([digit hb r.outer.mid.high],[digit hb (!r.outer.mid.high)])

structure Marked (hb : 1<b) (r : Phase b ι) (d : Nat) : Prop where
  depth : 0<d
  size : ∀ i, d≤(r.core i).word.length
  clear : ∀ i, ends 1 (r.core i).word ≠ neutral hb r
  unique : Function.Injective (fun i => ends d (r.core i).word)

theorem observe (hb : 1<b) (q : Center b) (x : Word b)
    (le : d≤q.word.length) :
    ends d ((q.sides hb).wrap x)=ends d q.word := by
  have h : d≤q.word.reverse.length := by simpa
  cases f : q.long <;>
    simp only [ends,Center.sides,f,ite_true,Bool.false_eq_true,ite_false,
      Pair.wrap,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.take_append_of_le_length le,List.take_append_of_le_length h]

theorem pad (hb : 1<b) (r : Phase b ι) (u : Code ι) :
    ends 1 (r.body hb (.pad u))=neutral hb r := by
  simp [Phase.body,ends,Center.pad,Pair.wrap,neutral]

theorem Marked.positive (m : Marked hb r d) (i : ι) : 0<(r.core i).word.length := by
  by_cases h : 0<(r.core i).word.length
  · exact h
  have := m.depth
  have := m.size i
  omega

theorem cancel {p : Pair b} {x y : Word b} (h : p.wrap x=p.wrap y) : x=y :=
  List.append_cancel_right (List.append_cancel_left h)

theorem different (hb : 1<b) (q : Center b) (pos : 0<q.word.length) (x : Word b) :
    q.word ≠ (q.sides hb).wrap x := by
  intro eq
  have h := congrArg List.length eq
  have s := side_width hb q
  have a := s.1
  have e := s.2.1
  simp only [Pair.wrap,List.length_append,a,e,Center.width] at h
  split at h <;> omega

theorem Marked.read (m : Marked hb r d) : Function.Injective (r.body hb) := by
  intro u
  induction u with
  | stop i =>
    intro v eq
    cases v with
    | stop j =>
      exact congrArg Code.stop (m.unique (congrArg (ends d) eq))
    | pad v =>
      have h := congrArg (ends 1) eq
      rw [pad] at h
      exact (m.clear i h).elim
    | wrap j v =>
      have h := congrArg (ends d) eq
      simp only [Phase.body,observe hb _ _ (m.size j)] at h
      have e : i=j := m.unique h
      subst j
      exact (different hb (r.core i) (m.positive i) _ eq).elim
  | pad u ih =>
    intro v eq
    have h := congrArg (ends 1) eq
    rw [pad] at h
    cases v with
    | stop j => exact (m.clear j h.symm).elim
    | pad v => exact congrArg Code.pad (ih (cancel eq))
    | wrap j v =>
      simp only [Phase.body,observe hb _ _ (m.positive j)] at h
      exact (m.clear j h.symm).elim
  | wrap i u ih =>
    intro v eq
    cases v with
    | stop j =>
      have h := congrArg (ends d) eq
      simp only [Phase.body,observe hb _ _ (m.size i)] at h
      have e : i=j := m.unique h
      subst j
      exact (different hb (r.core i) (m.positive i) _ eq.symm).elim
    | pad v =>
      have h := congrArg (ends 1) eq
      rw [pad] at h
      simp only [Phase.body,observe hb _ _ (m.positive i)] at h
      exact (m.clear i h).elim
    | wrap j v =>
      have h := congrArg (ends d) eq
      simp only [Phase.body,observe hb _ _ (m.size i),observe hb _ _ (m.size j)] at h
      have e : i=j := m.unique h
      subst j
      exact congrArg (Code.wrap i) (ih (SwitchRead.inject_bar (cancel eq)))

#print axioms Marked.read
end Mixed
