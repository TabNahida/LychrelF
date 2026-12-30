import ExtensionRow

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

open DecimalSignal (Aligned)

/-- No widths or reflected endpoints in the data. -/
structure Sheet where
  D : Nat → Nat
  G : Nat → Nat → Gate
  Q : Nat → Nat → Nat

variable {S : Sheet}

def cell (S : Sheet) (i j : Nat) :=
  Fits ⟨S.D i,S.G i j,S.G i (j+1)⟩ (S.Q i j) (S.Q (i+1) j)

def edge (S : Sheet) (i : Nat) :=
  S.G i 0=first ∧ (S.G i 1).a ≤ S.Q i 0

def warning (S : Sheet) (i j : Nat) := ¬Aligned (S.D i) (S.G i j)

/-- A rectangle of width W(x)+n suffices. The part uniquely determined
at time i loses a column only on a step with no gain. -/
def Side (x n i : Nat) := W (O x i)+(n-i)

def widthFrom (x : Nat) (D : Nat → Nat) : Nat → Nat
  | 0 => W x
  | i+1 => widthFrom x D i+gain (D i)

structure Cone (x n : Nat) (S : Sheet) : Prop where
  start : ∀ j, j<W x+n → S.Q 0 j=pair ten x j
  edge_ok : ∀ i, i<n → edge S i
  cells : ∀ i, i<n → ∀ j, j<W x+n → cell S i j

def Flags (x n : Nat) (S : Sheet) :=
  ∀ i, i<n → ∃ j, j≤widthFrom x S.D i ∧ warning S i j

def avoids (x i : Nat) := O x (i+1) ≠ Ordinary.rev 10 (O x (i+1))

def Seed (x n : Nat) := 0<x ∧ ∃ S, Cone x n S ∧ Flags x n S

theorem wid (x i : Nat) : W (O x i)≤W x+i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have b : W (O x (i+1)) ≤ W (O x i)+1 := (Middle.length_step ten (O x i)).2
    omega

theorem room (lt : i<n) : W (O x i)<Side x n i := by
  have h := wid x i
  unfold Side
  omega

theorem step_width (p : 0<x) (i : Nat) :
    W (O x (i+1))=W (O x i)+gain (factor (O x i)) := by
  rw [DecimalPanel.gain_value]
  exact (Middle.grows ten _ (DecimalStrip.pos p i)).1

theorem Cone.row (h : Cone x n S) (lt : i<n)
    (state : ∀ j, j<Side x n i → S.Q i j=pair ten (O x i) j) :
    Row (O x i) (Side x n i) (S.D i) (S.G i) (S.Q (i+1)) := by
  obtain ⟨a,b⟩ := h.edge_ok i lt
  rw [state 0 (Nat.zero_lt_of_lt (room lt))] at b
  refine ⟨room lt,a,b,?_⟩
  intro j l
  rw [←state j l]
  exact h.cells i lt j (by have := wid x i; unfold Side at l; omega)

theorem Cone.identify (pos : 0<x) (c : Cone x n S) (t : i≤n)
    (l : j<Side x n i) : S.Q i j=pair ten (O x i) j := by
  induction i generalizing j with
  | zero => exact c.start j l
  | succ i ih =>
    have r := c.row t (fun j r => ih (by omega) r)
    have a := DecimalStrip.pos pos i
    have e := r.mode a
    rw [e] at r
    unfold Side at l
    rw [step_width pos] at l
    rcases DecimalStrip.factor_cases (O x i) with h|h
    · rw [h,show gain 1=0 by decide] at l
      exact r.output a (by unfold Side; omega)
    rw [h,show gain 10=1 by decide] at l
    exact r.output_gain a h (by unfold Side; omega)

theorem Cone.data (pos : 0<x) (c : Cone x n S) (t : i<n) :
    S.D i=factor (O x i) ∧ ∀ j, j<Side x n i → S.G i j=cut (O x i) j := by
  have r := c.row t (fun j r => c.identify pos (by omega) r)
  have a := DecimalStrip.pos pos i
  have e := r.mode a
  rw [e] at r
  exact ⟨e,fun _ l => r.restore a l⟩

theorem Cone.width (pos : 0<x) (c : Cone x n S) (t : i≤n) :
    widthFrom x S.D i=W (O x i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [widthFrom,ih (by omega),(c.data pos t).1,step_width pos]

theorem Cone.detect (pos : 0<x) (c : Cone x n S) (t : i<n) :
    (∃ j, j≤widthFrom x S.D i ∧ warning S i j) ↔ avoids x i := by
  obtain ⟨g,h⟩ := c.data pos t
  rw [c.width pos (by omega),
      ← show DecimalPanel.marked (DecimalPanel.natural x) i ↔ avoids x i from
        DecimalPanel.real_mark pos _ (DecimalPanel.complete pos) i]
  constructor
  · rintro ⟨j,z,q⟩
    refine ⟨j,z,?_⟩
    rw [warning,g,h j (Nat.lt_of_le_of_lt z (room t))] at q
    exact q
  rintro ⟨j,z,q⟩
  have b : j<Side x n i := Nat.lt_of_le_of_lt z (room t)
  exact ⟨j,z,by rw [warning,g,h j b];exact q⟩

def actual (x : Nat) : Sheet where
  D i := factor (O x i)
  G i := cut (O x i)
  Q i := pair ten (O x i)

theorem real_edge (p : 0<x) (i : Nat) : edge (actual x) i := by
  have a := DecimalStrip.pos p i
  have b := DecimalPanel.left_edge a
  have s := (DecimalStrip.full_cell a 0).2.2.2.1
  rw [b] at s
  have t : 0 < high ten (next 10 (O x i)) 0 :=
    Middle.leading ten (show 0<next 10 (O x i) by unfold next;omega)
  refine ⟨b,?_⟩
  change (cut (O x i) 1).a≤pair ten (O x i) 0
  rcases DecimalStrip.factor_cases (O x i) with f|f <;>
    rw [f] at s <;> simp only [first,Nat.zero_add] at s <;> omega

theorem real_cell (p : 0<x) (i j : Nat) : cell (actual x) i j :=
  ⟨DecimalStrip.factor_cases _,DecimalStrip.valid _ _,DecimalStrip.valid _ _,_,_,
    DecimalStrip.full_cell (DecimalStrip.pos p i) j,by simp [actual,pair,Nat.add_comm,O,Ordinary.orbit,next]⟩

theorem supply (p : 0<x) (n : Nat) : Cone x n (actual x) :=
  ⟨fun _ _ => rfl,fun i _ => real_edge p i,fun i _ j _ => real_cell p i j⟩

theorem finite_exact : Seed x n ↔ 0<x ∧ ∀ i, i<n → avoids x i := by
  constructor
  · rintro ⟨p,S,c,h⟩
    exact ⟨p,fun _ t => (c.detect p t).mp (h _ t)⟩
  rintro ⟨p,h⟩
  exact ⟨p,actual x,supply p n,fun i t => ((supply p n).detect p t).mpr (h i t)⟩

end DecimalExtension
