import MidWrite

/-!
A certificate lists every reachable state, including dead ones.
The map to a smaller automaton sends dead states beyond its final tag.
We check all forward arcs and require a lift of every live arc,
forcing a zero state on a final self-loop.
-/
namespace FourPhase.Middle
open Early

def ideal (pat : List Nat) (s d : Nat) : List Nat :=
  if d = pat[s]?.getD 0 then
    if s+1 < pat.length then [s+1] else [0,pat.length]
  else []

def Blocks (pat : List Nat) (f : Seq) := Spells (ideal pat) 0 pat.length f
def machine (w : Plan) (s d : Nat) := advance w s (2*d)

structure Chart where
  w : Plan
  pat : List Nat
  states : List Nat
  tag : Nat → Nat

namespace Chart
variable (C : Chart)
abbrev last := C.pat.length
abbrev start := outside C.w
abbrev lower := machine C.w
abbrev upper := ideal C.pat

def Sound (a d : Nat) :=
  ∀ b ∈ C.lower a d, b ∈ C.states ∧
    (C.tag b ≤ C.last → C.tag a ≤ C.last ∧ C.tag b ∈ C.upper (C.tag a) d)

def Full (a d : Nat) :=
  C.tag a ≤ C.last → ∀ j ∈ C.upper (C.tag a) d, ∃ b ∈ C.lower a d,
    b ∈ C.states ∧ C.tag b = j ∧ (C.tag a = C.last → j = C.last → b = 0)

instance (a d : Nat) : Decidable (C.Sound a d) := by unfold Sound; infer_instance
instance (a d : Nat) : Decidable (C.Full a d) := by unfold Full; infer_instance

def Cert : Prop :=
  C.start ∈ C.states ∧ C.tag C.start = 0 ∧ C.tag 0 = C.last ∧
  ∀ a ∈ C.states, ∀ d ∈ List.range 10, C.Sound a d ∧ C.Full a d
instance : Decidable C.Cert := by unfold Cert; infer_instance

variable {C} {f : Seq}

theorem project (ok : C.Cert) (dig : ∀ j, f j < 10)
    (path : Spells C.lower C.start 0 f) : Blocks C.pat f := by
  obtain ⟨u,s,⟨k,t⟩,e⟩ := path
  have inside (j : Nat) : u j ∈ C.states := by
    induction j with
    | zero => rw [s]; exact ok.1
    | succ j ih =>
      exact ((ok.2.2.2 _ ih _ (List.mem_range.mpr (dig j))).1 _ (e j)).1
  have step (j : Nat) :=
    ((ok.2.2.2 _ (inside j) _ (List.mem_range.mpr (dig j))).1 _ (e j)).2
  have live (j : Nat) : C.tag (u j) ≤ C.last := by
    exact backward (P:=fun j => C.tag (u j) ≤ C.last)
      ⟨k,fun i a => by rw [t i a,ok.2.2.1]; exact Nat.le_refl _⟩
      (fun i b => (step i b).1) j
  exact ⟨fun j => C.tag (u j),by dsimp only; rw [s,ok.2.1],
    ⟨k,fun j l => by dsimp only; rw [t j l,ok.2.2.1]⟩,fun j => (step j (live _)).2⟩

theorem lift (ok : C.Cert) (dig : ∀ j, f j < 10) (path : Blocks C.pat f) :
    Spells C.lower C.start 0 f := by
  obtain ⟨u,s,⟨k,t⟩,e⟩ := path
  have live (j : Nat) : u j ≤ C.last := by
    cases j with
    | zero => rw [s]; omega
    | succ j =>
      have a := e j
      unfold ideal at a
      split at a
      · split at a <;> simp at a <;> unfold last <;> omega
      · contradiction
  let Fiber (j : Nat) := {a : Nat // a ∈ C.states ∧ C.tag a = u j}
  have choices (j : Nat) (a : Fiber j) :
      ∃ b : Fiber (j+1), b.val ∈ C.lower a.val (f j) ∧
        (u j = C.last → u (j+1) = C.last → b.val = 0) := by
    have choices := (ok.2.2.2 a.val a.property.1 _ (List.mem_range.mpr (dig j))).2
    unfold Full at choices
    rw [a.property.2] at choices
    obtain ⟨b,x,y,z,h⟩ := choices (live j) _ (e j)
    exact ⟨⟨b,y,z⟩,x,h⟩
  let first : Fiber 0 := ⟨C.start,ok.1,ok.2.1.trans s.symm⟩
  let v : ∀ j, Fiber j := Nat.rec (motive:=Fiber) first (fun j a => Classical.choose (choices j a))
  have z (j : Nat) :
      (v (j+1)).val ∈ C.lower (v j).val (f j) ∧
        (u j = C.last → u (j+1) = C.last → (v (j+1)).val = 0) :=
    Classical.choose_spec (choices j (v j))
  refine ⟨fun j => (v j).val,rfl,⟨k+1,?_⟩,fun j => (z j).1⟩
  intro j h
  cases j with
  | zero => omega
  | succ j => exact (z j).2 (t _ (by omega)) (t _ (by omega))

end Chart
#print axioms FourPhase.Middle.Chart.project
#print axioms FourPhase.Middle.Chart.lift
end FourPhase.Middle
