import DecimalLayers

/-!
A labelled graph is a sufficient invariant if (1) the stable time sequence
is traced by a walk, (2) every bi-infinite outward layer over such a walk
can itself be traced by a walk, and (3) the exterior cannot be traced.
The map used to prove (2) takes the current vertex and the actual next
sum, and returns either a live vertex, or a tag with a descent obligation.
-/
namespace FourPhase
deriving instance BEq, ReflBEq, LawfulBEq for Cut

namespace Graph

structure Arc where
  label : Cut
  dst : Nat
deriving BEq, ReflBEq, LawfulBEq, Repr

structure Row where
  tags : Nat
  arcs : List Arc

/-- A finite dictionary indexed by pairs of residues. Missing rows have no arcs. -/
inductive Book where
  | leaf (r : Row)
  | fork (l r : Book)

def empty : Row := ⟨0,[]⟩

def get : Book → Nat → Row
  | .leaf r, k => if k = 0 then r else empty
  | .fork l r, k => if k % 2 = 0 then get l (k/2) else get r (k/2)

def Traces (g : Book) (i : Stream) : Prop :=
  ∃ v : Int → Nat, ∀ t, Arc.mk (i t) (v (t+1)) ∈ (get g (v t)).arcs

def mono (e : Cut) (a : Arc) (g : Book) : Bool :=
  !(a.label == e) || (get g a.dst).arcs.all (fun b => !(b.label == e))

def tag (r : Row) (q : Nat) : Nat := (r.tags >>> (12*q))%4096

/-- Tags below 1024 are actual projected vertices. Each larger tag
    chooses descent to the right if even, to the left if odd. -/
def localOK (g : Book) (a b : Nat) (v : Cut) : Bool :=
  if a < 1024 then
    if b < 1024 then (get g a).arcs.contains ⟨v,b⟩ else b%2 == 0
  else if a%2 = 0 then 1024 ≤ b && b < a && b%2 == 0
  else if b < 1024 then true else b%2 == 0 || a < b

def arcOK (g : Book) (r : Row) (e : Arc) : Bool :=
  mono outside e g && mono ⟨1,1,1,1,1,1,1,9⟩ e g &&
    (invert e.label).all (fun v =>
      localOK g (tag r v.a) (tag (get g e.dst) v.b) v.cut)

def allOK (g : Book) : Book → Bool
  | .leaf r => r.arcs.all (arcOK g r)
  | .fork l r => allOK g l && allOK g r

abbrev Valid (g : Book) := allOK g g = true

theorem access {g u : Book} (ok : allOK g u = true) (a : Nat) :
    (get u a).arcs.all (arcOK g (get u a)) = true := by
  induction u generalizing a with
  | leaf r =>
    rw [get]
    split
    · exact ok
    · rfl
  | fork l r il ir =>
    rw [allOK,Bool.and_eq_true_iff] at ok
    rw [get]
    split
    · exact il ok.1 _
    · exact ir ok.2 _

theorem rule {g : Book} (valid : Valid g) {a b : Nat} {i v : Cut} {q r : Nat}
    (edge : Arc.mk i b ∈ (get g a).arcs) (step : Block v i q r) :
    localOK g (tag (get g a) q) (tag (get g b) r) v = true := by
  have h := List.all_eq_true.mp (access valid a) _ edge
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (invert_complete step)

theorem semantics {g : Book} {a b : Nat} {c : Cut} (ok : localOK g a b c = true) :
    (1024 ≤ a → a%2 = 0 → 1024 ≤ b ∧ b < a) ∧
    (1024 ≤ b → b%2 = 1 → 1024 ≤ a ∧ a < b) ∧
    (a < 1024 → b < 1024 → Arc.mk c b ∈ (get g a).arcs) := by
  unfold localOK at ok
  repeat' split at ok
  all_goals simp at ok
  all_goals first | omega | exact ⟨by omega,by omega, fun _ _ => ok⟩

theorem stay {g : Book} {o : Stream} {v : Int → Nat}
    (ok : ∀ t, localOK g (v t) (v (t+1)) (o t) = true) (t : Int) : v t < 1024 := by
  suffices safe : ∀ k, ∀ s, v s = k → k < 1024 from safe _ _ rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s e
    by_cases low : k < 1024
    · exact low
    have n : 1024 ≤ v s := by omega
    by_cases even : v s % 2 = 0
    · have h := (semantics (ok s)).1 n even
      have := ih (v (s+1)) (by omega) _ rfl
      omega
    · have a := (semantics (ok (s-1))).2.1
      rw [Int.sub_add_cancel] at a
      have h := a n (by omega)
      have := ih (v (s-1)) (by omega) _ rfl
      omega

theorem cover {g : Book} (valid : Valid g) {i o : Stream} (w : Traces g i)
    (p : Layer o i) : Traces g o := by
  obtain ⟨v,h⟩ := w
  obtain ⟨q,s⟩ := p
  let u := fun t => tag (get g (v t)) (q t)
  have ok (t) : localOK g (u t) (u (t+1)) (o t) = true :=
    rule valid (h t) (s t)
  exact ⟨u,fun t => (semantics (ok t)).2.2 (stay ok t) (stay ok _)⟩

def other : Cut := ⟨1,1,1,1,1,1,1,9⟩

theorem ends {g : Book} (valid : Valid g) {c : Cut} (outer : c = outside ∨ c = other) :
    ¬ Traces g (flat c) := by
  rintro ⟨v,h⟩
  have a := List.all_eq_true.mp (access valid (v 0)) _ (h 0)
  have b := (Bool.and_eq_true_iff.mp a).1
  have m : mono c ⟨flat c 0,v (0+1)⟩ g = true := by
    rcases outer with rfl|rfl
    · exact (Bool.and_eq_true_iff.mp b).1
    · exact (Bool.and_eq_true_iff.mp b).2
  simp only [mono,flat,beq_self_eq_true,Bool.not_true,Bool.false_or] at m
  have no := List.all_eq_true.mp m _ (h (0+1))
  simp [flat] at no

theorem excludes {g : Book} (valid : Valid g) {c : Cut} (outer : c = outside ∨ c = other)
    {i : Stream} {k : Nat} (w : Traces g i) : ¬ Path k (flat c) i := by
  induction k generalizing i with
  | zero =>
    intro p
    rw [Path] at p
    exact ends valid outer (p.symm ▸ w)
  | succ k ih =>
    rintro ⟨m,p,e⟩
    exact ih (cover valid w e) p

#print axioms FourPhase.Graph.rule
#print axioms FourPhase.Graph.stay
#print axioms FourPhase.Graph.cover
#print axioms FourPhase.Graph.excludes
end Graph
end FourPhase
