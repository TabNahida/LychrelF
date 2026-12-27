import HalfStop

/-! A certificate for cycles of *any* circumference. Strict ranks rule out
    edges between components. On a component the new names recover the old
    name and the exposed digit sum. At a stop only literal loops survive. -/
namespace Half
set_option maxHeartbeats 3000000

structure Arc where
  u : Nat
  v : Nat
  s : Nat
  p : Gate
  q : Gate
  deriving DecidableEq

structure Hop where
  rank : Nat
  child : Nat
  node : Nat
  deriving Inhabited

structure Panel where
  rows : List Arc
  hops : List Hop
  restore : List (Nat × Nat)
  scores : List Nat

abbrev Board := Nat → Panel

def Panel.hop (m : Panel) (u s : Nat) : Hop := m.hops.getD (3*u+s) default
def Panel.backName (m : Panel) (r n : Nat) : Nat × Nat :=
  m.restore.getD (8*r+n) (0,0)
def Panel.score (m : Panel) (u s d : Nat) : Nat :=
  m.scores.getD (3*(3*u+s)+d) 0

variable (B : Board) (m : Panel) (r : Arc)

def stops (d : Nat) (w : Nat × Nat) : Prop :=
  m.score r.u r.s d < m.score r.v w.1 w.2 ∨
  (r.u=r.v ∧ r.s=w.1 ∧ d=w.2)
instance (d : Nat) (w : Nat × Nat) : Decidable (stops m r d w) := by unfold stops;infer_instance

def follows (x : Nat) (e : Exit) : Prop :=
  let h := m.hop r.u r.s
  let k := m.hop r.v e.t
  h.rank < k.rank ∨
    (h.rank=k.rank ∧ h.child=k.child ∧ m.backName h.rank h.node=(r.u,r.s) ∧
      Arc.mk h.node k.node x e.p e.q ∈ (B h.child).rows)
instance (x : Nat) (e : Exit) : Decidable (follows B m r x e) := by unfold follows;infer_instance

def tri : List Nat := [0,1,2]
theorem inTri {s : Nat} (h : s≤2) : s∈tri := by simp [tri];omega

def checked : Prop :=
  (∀ d ∈ tri, ∀ w ∈ endsAt r.p r.q d, stops m r d w) ∧
  (∀ x ∈ tri, ∀ e ∈ windows r.p r.q x, follows B m r x e)
instance : Decidable (checked B m r) := by unfold checked;infer_instance

def initial : Prop :=
  ∀ x ∈ tri, ∀ e ∈ windows root root x, e.t=1 → Arc.mk 0 0 x e.p e.q ∈ (B 0).rows
instance : Decidable (initial B) := by unfold initial;infer_instance

def verified (k : Nat) : Prop := ∀ r ∈ (B k).rows, checked B (B k) r
instance (k : Nat) : Decidable (verified B k) := by unfold verified;infer_instance

structure Good : Prop where
  start : initial B
  safe : ∀ k, verified B k

end Half
