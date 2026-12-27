import HalfRim

/-! A path in the acyclic graph of components pays one unit for each
    transient vertex, or the budget of a smaller problem inside a component.
    An explicit list of paths suffices. Completeness is checked locally. -/
namespace Half.Time
set_option maxHeartbeats 2000000

abbrev Paths := List (List Nat)
structure Slot where
  key : Nat
  before : Paths
  deriving Inhabited

structure Plan where
  base : Nat
  scores : List Nat
  slots : List Slot
  tops : Paths

abbrev Plans := Nat → Plan
def Plan.mark (p : Plan) (u s d : Nat) := p.scores.getD (3*(3*u+s)+d) 0
def Plan.slot (p : Plan) (i : Nat) := p.slots.getD i default

def covers (s : Slot) (paths : Paths) : Prop :=
  [s.key] ∈ paths ∧ ∀ a ∈ s.before, s.key::a ∈ paths
instance (s : Slot) (l : Paths) : Decidable (covers s l) := by unfold covers;infer_instance

def cost (w : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => w j
def total (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::l => cost w a+total w l
def peak (w : Nat → Nat) : Paths → Nat
  | [] => 0
  | a::l => max (total w a) (peak w l)

variable {P : Plans} {s : Slot} {t : List Nat} {l : Paths}

theorem included (w : Nat → Nat) (h : t ∈ l) : total w t ≤ peak w l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem covered (w : Nat → Nat) (h : covers s l) :
    peak w s.before + cost w s.key ≤ peak w l := by
  have aux (r : Paths) (e : ∀ a ∈ r, s.key::a ∈ l) :
      peak w r + cost w s.key ≤ peak w l := by
    induction r with
    | nil =>
      have f := included w h.1
      simpa [peak,total] using f
    | cons a r ih =>
      have f := included w (e a (List.mem_cons_self ..))
      rw [total] at f
      rw [peak]
      have g := ih (fun x hx => e x (List.mem_cons_of_mem _ hx))
      omega
  exact aux _ h.2

def size (P : Plans) : Nat → Nat → Nat
  | 0, k => max 1 (P k).base
  | n+1, k => max 1 (peak (size P n) (P k).tops)

theorem positive (P : Plans) (n i : Nat) : 0 < size P n i := by
  cases n <;> rw [size] <;> omega

variable (B : Board) (p : Plan) (m : Panel) (r : Arc)
def lastOK (d : Nat) (e : Nat × Nat) : Prop :=
  let a := p.mark r.u r.s d
  let b := p.mark r.v e.1 e.2
  a<p.base ∧ b<p.base ∧ (a<b ∨ (r.u=r.v ∧ r.s=e.1 ∧ d=e.2))
instance (d : Nat) (e : Nat × Nat) : Decidable (lastOK p r d e) := by
  unfold lastOK;infer_instance

def nextOK (x : Nat) (e : Exit) : Prop :=
  let h := m.hop r.u r.s
  let j := m.hop r.v e.t
  let a := p.slot h.rank
  let b := p.slot j.rank
  covers a p.tops ∧ covers b p.tops ∧
    (covers a b.before ∨
     (h.rank=j.rank ∧ h.child=j.child ∧ a.key=h.child+1 ∧
      m.backName h.rank h.node=(r.u,r.s) ∧ m.backName j.rank j.node=(r.v,e.t) ∧
      Arc.mk h.node j.node x e.p e.q ∈ (B h.child).rows))
instance (x : Nat) (e : Exit) : Decidable (nextOK B p m r x e) := by
  unfold nextOK;infer_instance

def legal (P : Plans) (i : Nat) : Prop :=
  ∀ a ∈ (B i).rows,
    (∀ d ∈ tri, ∀ e ∈ endsAt a.p a.q d, lastOK (P i) a d e) ∧
    (∀ x ∈ tri, ∀ e ∈ windows a.p a.q x, nextOK B (P i) (B i) a x e)
instance (P : Plans) (i : Nat) : Decidable (legal B P i) := by unfold legal;infer_instance

end Half.Time
