import ExtensionBoard

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

open DecimalSignal (Aligned)
variable {U : Grid} {flag : Bool}

/-- Arithmetic tests at one column and two consecutive blocks.
The input is the only word used in these tests. -/
structure Checks (x : Nat) (U : Grid) : Prop where
  valid : ∀ i j, (U i j).good (radix i)
  first_cut : ∀ i, U i 0=first
  growth : ∀ i, radix i=10 → (U i 1).a=0 ∨ (U i 1).c=1
  initial : ∀ j, entrance U 0 j=pair ten x j
  blocks : ∀ r j, join U r j

def Seen (x : Nat) (U : Grid) :=
  ∀ i, factor (O x i)=radix i ∧ ∀ j, U i j=cut (O x i) j

theorem Checks.board (h : Checks x U) (n : Nat) : Board x n U :=
  ⟨fun i _ j _ => h.valid i j,fun i _ => h.first_cut i,
   fun i _ => h.growth i,fun _ j _ => h.initial j,fun r _ j _ => (h.blocks r j).1,
   fun r _ j _ => (h.blocks r j).2⟩

theorem boards (v : ∀ n, Board x n U) : Checks x U := by
  refine ⟨fun i j => (v (i+j+1)).valid i (by omega) j (by omega),
    fun i => (v (i+1)).first_cut i (by omega),
    fun i => (v (i+1)).growth i (by omega),
    fun j => (v (j+1)).initial (by omega) j (by omega),?_⟩
  intro r j
  have b := v (r+j+2)
  exact ⟨b.passes r (by omega) j (by omega),b.handoff r (by omega) j (by omega)⟩

/-- Time-periodicity is imposed only on the growth bits. The exterior
condition and the initial padded sums suffice to identify all cuts. -/
theorem whole (p : 0<x) : Checks x U ↔ Seen x U := by
  constructor
  · intro s i
    refine ⟨((s.board (i+1)).read p (by omega : i<53*(i+1))).1,?_⟩
    intro j
    exact ((s.board (i+j+1)).read p (by omega : i<53*(i+j+1))).2 j
      (by unfold Side;omega)
  intro h
  have e : U=(actual x).G := by funext i j;exact (h i).2 j
  rw [e]
  exact boards (fun _ => observed p (fun i _ => (h i).1))

def Forever (x : Nat) := ∀ i, factor (O x i)=radix i

theorem projected :
    (VanLandingham.Lychrel 10 x ∧ Forever x) ↔
      0<x ∧ ∃ U, Checks x U ∧ ∀ i, ∃ j, ¬Aligned (radix i) (U i j) := by
  rw [all_steps]
  constructor
  · rintro ⟨⟨p,t⟩,d⟩
    refine ⟨p,(actual x).G,(whole p).mpr (fun i => ⟨d i,fun j => rfl⟩),?_⟩
    intro i
    rw [←d i]
    exact ((source p).marked p i).mpr (t i)
  rintro ⟨p,U,c,w⟩
  have g := (whole p).mp c
  refine ⟨⟨p,?_⟩,fun i => (g i).1⟩
  intro i
  apply ((source p).marked p i).mp
  obtain ⟨j,l⟩ := w i
  rw [←(g i).1,(g i).2] at l
  exact ⟨j,l⟩

def Test (flag : Bool) (x n : Nat) :=
  0<x ∧ ∃ U, Board x n U ∧ (flag=true → Marked x n U)

def Durable (flag : Bool) (b : Nat) :=
  ∀ n, ∃ m x, n≤m ∧ W x≤b ∧ Test flag x m

theorem test_iff :
    Test flag x n ↔ 0<x ∧ Pattern x n ∧ (flag=true → ∀ i, i<53*n → avoids x i) := by
  cases flag with
  | false =>
    simp only [Test,Bool.false_eq_true,false_implies,and_true]
    exact ⟨fun ⟨p,h⟩ => ⟨p,(finite_pattern p).mp h⟩,
      fun ⟨p,h⟩ => ⟨p,(finite_pattern p).mpr h⟩⟩
  | true =>
    simp only [Test,true_implies]
    exact ⟨fun ⟨p,h⟩ => ⟨p,(finite_marked p).mp h⟩,
      fun ⟨p,h⟩ => ⟨p,(finite_marked p).mpr h⟩⟩

theorem reduce_test (h : Test flag x n) (l : m≤n) : Test flag x m := by
  obtain ⟨p,f,g⟩ := test_iff.mp h
  exact test_iff.mpr ⟨p,fun i t => f i (by omega),fun e i t => g e i (by omega)⟩

theorem one_input :
    (∀ n, Test flag x n) ↔ 0<x ∧ Forever x ∧ (flag=true → VanLandingham.Lychrel 10 x) := by
  constructor
  · intro h
    have p := (test_iff.mp (h 0)).1
    exact ⟨p,fun i => (test_iff.mp (h (i+1))).2.1 i (by omega),fun e =>
      all_steps.mpr ⟨p,fun i => (test_iff.mp (h (i+1))).2.2 e i (by omega)⟩⟩
  rintro ⟨p,f,g⟩ n
  exact test_iff.mpr ⟨p,fun i _ => f i,fun e i _ => (all_steps.mp (g e)).2 i⟩

/-- Both the boards and the actual starts may vary with the requested
duration. Bounded starting width is the compactness hypothesis. -/
theorem durable :
    Durable flag b ↔ ∃ x, W x≤b ∧ 0<x ∧ Forever x ∧ (flag=true → VanLandingham.Lychrel 10 x) := by
  rw [Durable,←uniformly (Test flag) (fun _ _ _ => reduce_test)]
  simp only [one_input]

end DecimalExtension
