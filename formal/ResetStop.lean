import DecimalReset
import SignalExamples

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral At)
open Middle (pair)
set_option maxHeartbeats 4000000
set_option maxRecDepth 131072
variable {d b i j k u v x y q r p z h l m n t : Nat}

/-- Only a finite interval of neutrality is needed. -/
theorem finite (p : 0<x) (u : 0<y) (a : j≤W x) (b : j≤W y)
    (l : ∀ t, t<n → At (O x t) j) (r : ∀ t, t<n → At (O y t) j)
    (s : Same j x y) : Same j (O x n) (O y n) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    have v := ih (fun t h => l t (by omega)) (fun t h => r t (by omega))
    exact (determines (DecimalStrip.pos p n) (DecimalStrip.pos u n)
      (Nat.le_trans a (DecimalStrip.room p n)) (Nat.le_trans b (DecimalStrip.room u n))
      (l _ (by omega)) (r _ (by omega)) v).2.2

theorem obligatory (p : 0<x) (a : j<W x) (h : At x (j+1))
    (m : 10≤pair ten x 0) : pair ten x j=9 := by
  apply DecimalSignal.previous a h
  rcases DecimalStrip.factor_cases x with e | e
  · obtain ⟨_,l,_,v,_⟩ :=
      DecimalStrip.at_cell (x:=x) (j:=0) (Middle.width_pos ten p)
    have b := (DecimalStrip.valid x 1).1
    rw [root p,e] at v
    rw [e] at b
    change (cut x (0+1)).a ≤ 1 at b
    dsimp only at v
    omega
  exact e

def Runs (x j n : Nat) := ∀ t, t<n → At (O x t) j
def Stops (x j n : Nat) :=
  Runs x j n ∧ ∀ y, 0<y → j≤W y → Same j x y → ¬Runs y j (n+1)

/-- Alter any number of inner digits, but preserve the first j+1
pair sums. Once an outer gain requires a conflicting last pair,
that extra row is impossible, even with an unspecified growth schedule. -/
theorem stop (p : 0<x) (a : j<W x) (l : Runs x (j+1) n)
    (m : 10≤pair ten (O x n) 0) (e : pair ten (O x n) j≠9) :
    Stops x (j+1) n := by
  refine ⟨l,fun y u b s r => ?_⟩
  have v := finite p u a b l (fun t h => r t (by omega)) s
  have w : j<W (O y n) := Nat.le_trans b (DecimalStrip.room u n)
  have eq := v 0 (by omega)
  rw [v j (by omega)] at e
  exact e (obligatory (DecimalStrip.pos u n) w (r n (by omega)) (by omega))

open DecimalStrip.Fast (orbit advance size bit gate)

def accepted (x j : Nat) :=
  let d := if bit x (size x)=1 then 10 else 1
  decide ((gate x j).c≤1 ∧ gate x j=neutral d (gate x j).c)

def repeatAt (j : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | x, n+1 => accepted x j && repeatAt j (advance x) n

theorem run_valid (a : repeatAt j x n=true) : Runs x j n := by
  intro t h
  induction n generalizing t x with
  | zero => omega
  | succ n ih =>
    rw [repeatAt,Bool.and_eq_true] at a
    cases t with
    | zero =>
      refine ⟨(cut x j).c,?_⟩
      change (cut x j).c≤1 ∧ cut x j=neutral (factor x) (cut x j).c
      simpa only [factor,Middle.upper,Nat.sub_zero,DecimalStrip.Fast.bit_eq,
        DecimalStrip.Fast.size_eq,DecimalStrip.Fast.gate_eq,accepted,
        decide_eq_true_eq] using a.1
    | succ t =>
      rw [←DecimalSignal.later]
      exact ih a.2 t (by omega)

def test (x j n : Nat) :=
  let z := orbit x n
  repeatAt (j+1) x n && decide
    (0<x ∧ j<size x ∧ 10≤DecimalStrip.Fast.q z 0 ∧ DecimalStrip.Fast.q z j≠9)

theorem test_ok (e : test x j n=true) : Stops x (j+1) n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at e
  apply stop e.2.1 (by rw [DecimalStrip.Fast.size_eq]; exact e.2.2.1) (run_valid e.1)
  · simpa only [pair,DecimalStrip.Fast.orbit_eq,DecimalStrip.Fast.high_eq,
      DecimalStrip.Fast.low_eq,DecimalStrip.Fast.q,Nat.add_comm] using e.2.2.2.1
  simpa only [pair,DecimalStrip.Fast.orbit_eq,DecimalStrip.Fast.high_eq,
    DecimalStrip.Fast.low_eq,DecimalStrip.Fast.q,Nat.add_comm] using e.2.2.2.2

end DecimalReset
