import SignalGates
import StripDigits

namespace DecimalSignal
open DecimalStrip (Gate Cell)
set_option maxHeartbeats 800000
variable {d s t q r h l i j k n m x : Nat} {u v f : Nat → Nat}

open DecimalStrip (O W ten cut)
open Middle (pair high low next)

/-- A matched sum of nine forces the next two gates to agree in space. -/
theorem advance {b : Gate} (g : d=1 ∨ d=10) (a : s≤1) (f : b.good d)
    (c : Cell d (neutral d s) b 9 h l) : b=neutral d s ∧ h+l=9 := by
  obtain ⟨_,m,n,u,v⟩ := c
  obtain ⟨i,j⟩ := f
  refine ⟨DecimalStrip.equal_gate ?_ ?_,?_⟩ <;>
    rcases g with rfl|rfl <;> simp only [neutral,Nat.one_mul] at * <;> omega

/-- At a gain a single neutral inner gate forces the preceding sum. -/
theorem before {b : Gate} (c : Cell 10 b (neutral 10 s) q h l) : q=9 := by
  obtain ⟨a,_,_,e,_⟩ := c
  simp only [neutral] at e; omega

def At (x j : Nat) := ∃ s, s≤1 ∧ cut x j=neutral (DecimalStrip.factor x) s

theorem different (eq : pair ten x j=9) : x ≠ Ordinary.rev 10 x := by
  intro h
  have e : low ten x j=high ten x j :=
    congrArg (fun w => Middle.atPos w j) ((Ordinary.palindrome ten x).mp h)
  unfold pair at eq; omega

theorem keep (r : j<W x) (a : At x j) (q : pair ten x j=9) :
    At x (j+1) ∧ pair ten (next 10 x) j=9 := by
  obtain ⟨s,b,f⟩ := a
  have e := DecimalStrip.at_cell r
  rw [f,q] at e
  obtain ⟨l,m⟩ := advance (DecimalStrip.factor_cases _) b (DecimalStrip.valid _ _) e
  refine ⟨⟨s,b,l⟩,?_⟩
  simpa only [pair,Nat.add_comm] using m

theorem previous (r : j<W x) (a : At x (j+1)) (g : DecimalStrip.factor x=10) :
    pair ten x j=9 := by
  obtain ⟨s,_,e⟩ := a
  have f := DecimalStrip.at_cell r
  rw [e,g] at f
  exact before f

/-- The inner cut is needed only at the initial gain. -/
theorem window (p : 0<x) (r : j<W x) (g : DecimalStrip.factor x=10)
    (a : ∀ i, i<n → At (O x i) j) (b : At x (j+1)) (m : k≤n) :
    pair ten (O x k) j=9 ∧ O x k ≠ Ordinary.rev 10 (O x k) := by
  suffices h : pair ten (O x k) j=9 from ⟨h,different h⟩
  induction k with
  | zero => exact previous r b g
  | succ k ih =>
    have h := DecimalStrip.room p k
    exact (keep (by omega) (a k m) (ih (by omega))).2

/-- Only the outer cut has to keep its form. No periodicity is assumed. -/
theorem forever (p : 0<x) (r : j<W x) (a : ∀ i, At (O x i) j)
    (q : pair ten x j=9) : Coded.Lychrel ten x := by
  apply (Ordinary.equivalence ten x).mpr
  refine ⟨p,fun i => ?_⟩
  have fixed (k : Nat) : pair ten (O x k) j=9 := by
    induction k with
    | zero => exact q
    | succ k ih =>
      have h := DecimalStrip.room p k
      exact (keep (by omega) (a k) ih).2
  exact different (fixed i)

def Observes (n x j : Nat) (u v : Nat → Nat) :=
  ∀ i, i<53*n →
    DecimalStrip.factor (O x i)=mode n i ∧ cut (O x i) j=neutral (mode n i) (u i) ∧
    cut (O x i) (j+1)=neutral (mode n i) (v i)

/-- Relate observations on a genuine finite input to the local equations. -/
theorem actual (p : 0<x) (r : j<W x) (a : Tape n u) (b : Tape n v)
    (e : Observes n x j u v) :
    Stripe n u v (fun i => pair ten (O x i) j) := by
  intro i h
  have ht := DecimalStrip.room p i
  have m := DecimalStrip.at_cell (x:=O x i) (j:=j) (by omega)
  obtain ⟨d,s,t⟩ := e i h
  rw [d,s,t] at m
  exact ⟨alphabet h,a _ h,b _ h,_,_,m,by simp only [pair,O,Ordinary.orbit,next,Nat.add_comm]⟩

theorem protected_window (p : 0<x) (r : j<W x) (z : 0<n) (a : Tape n u)
    (b : Tape n v) (e : Observes n x j u v) :
    Test n u v ∧ ∀ i, i≤53*n → O x i ≠ Ordinary.rev 10 (O x i) := by
  have h := actual p r a b e
  exact ⟨(join_iff z a b).mpr ⟨_,h⟩,
    fun i l => different ((identical z h).2 i l)⟩

end DecimalSignal
