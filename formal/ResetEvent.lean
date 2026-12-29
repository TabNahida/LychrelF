import ResetSecond

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}


abbrev Q (x j i : Nat) := Middle.pair ten (O x i) j
abbrev F (x i : Nat) := factor (O x i)
abbrev K (x j i : Nat) := cut (O x i) j

def Read (x j i d b : Nat) : Prop :=
  F x i=d ∧ K x j i=neutral d b

def Trigger (x j i : Nat) : Prop :=
  Read x j i 10 1 ∧ Read x j (i+1) 1 0 ∧ Read x j (i+2) 1 0 ∧
  Read x j (i+3) 1 1 ∧ Read x j (i+4) 1 1 ∧ Read x j (i+5) 10 1 ∧
  Read x j (i+6) 1 0 ∧ Read x j (i+7) (F x (i+7)) 1

theorem step_of (r : j+2≤W (O x i)) (s : Read x j i d b) :
    Step d b (Q x j i) (Q x (j+1) i) (Q x j (i+1)) (Q x (j+1) (i+1)) := by
  obtain ⟨u,v⟩ := s
  have h := DecimalStrip.true_move r
  unfold F at u
  unfold K at v
  rw [u,v] at h
  exact ⟨_,_,h.2.1,h.2.2.1,h.2.2.2⟩

theorem trigger (r : ∀ k, i≤k → j+2≤W (O x k)) (s : Trigger x j i) :
    Q x j (i+7)=9 := by
  obtain ⟨s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩ := s
  exact locked (step_of (r i (by omega)) s₀)
    (step_of (r (i+1) (by omega)) s₁) (step_of (r (i+2) (by omega)) s₂)
    (step_of (r (i+3) (by omega)) s₃) (step_of (r (i+4) (by omega)) s₄)
    (step_of (r (i+5) (by omega)) s₅) (step_of (r (i+6) (by omega)) s₆)
    (side (step_of (r (i+7) (by omega)) s₇) (DecimalStrip.factor_cases _))

/-- The last two input digits need not be disjoint from the first two. -/
theorem enough (p : 0<x) (r : j+2≤W x + i/6) (h : i≤k) :
    j+2≤W (O x k) := by
  have e := Middle.wait_bound ten p (k:=4) (by decide) k
  change k+6*W x<6*(W (O x k)+1) at e
  omega

theorem force (p : 0<x) (r : j+2≤W x + i/6) (s : Trigger x j i) :
    Q x j (i+7)=9 :=
  trigger (fun _ => enough p r) s

end DecimalReset
