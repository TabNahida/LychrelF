import EndAgreement

/-! Exact examples attaining the depth-dependent eleven-step bounds.
The checker also proves nonpalindromicity at every intermediate time. -/
namespace DecimalWatch
open RunCertificate EndAgreement
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

abbrev orbit := Ordinary.orbit 10
abbrev ten : 1 < 10 := by decide

def Frame (d n x m y : Nat) : Bool :=
  let a := x / 10^(n-d)
  let c := x % 10^d
  let u := x / 10^d % 10^(n-2*d)
  let v := y / 10^d % 10^(m-2*d)
  decide (0 < d ∧ 10^(d-1) ≤ a ∧ a < 10^d ∧ c < 10^d ∧
    u < 10^(n-2*d) ∧ v < 10^(m-2*d) ∧
    (a*10^(n-2*d)+u)*10^d+c = x ∧ (a*10^(m-2*d)+v)*10^d+c = y)

theorem frame_ok {d n x m y : Nat} (h : Frame d n x m y = true) :
    Agree ten d x y := by
  simp only [Frame, decide_eq_true_eq] at h
  obtain ⟨hd,ha,hb,hc,hu,hv,hx,hy⟩ := h
  exact common ten (m:=n-2*d) (n:=m-2*d) ⟨hd,ha,hb,hc⟩ ⟨hu,hv⟩ hx hy

def test (d n x : Nat) : Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | j, y, m::ms =>
    let v := fixedReverse 10 8 m y
    decide (0 < m ∧ m ≤ 256 ∧ 10^(m-1) ≤ y ∧ y < 10^m ∧ y ≠ v) &&
    (if j % 11 = 0 then Frame d n x m y else true) &&
    test d n x (j+1) (y+v) ms

theorem shift (x t : Nat) : orbit x (t+1) = orbit (orbit x 1) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change orbit x (t+1) + Ordinary.rev 10 (orbit x (t+1)) =
      orbit (orbit x 1) t + Ordinary.rev 10 (orbit (orbit x 1) t)
    rw [ih]

def Good (d x j y : Nat) : Prop :=
  y ≠ Ordinary.rev 10 y ∧ (j % 11 = 0 → Agree ten d x y)

theorem test_ok {d n x j y : Nat} {ms : List Nat}
    (h : test d n x j y ms = true) (i : Nat) (hi : i < ms.length) :
    Good d x (j+i) (orbit y i) := by
  induction ms generalizing j y i with
  | nil => simp at hi
  | cons m ms ih =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm,le,lo,up,ne⟩,ok⟩,rest⟩ := h
    have step : orbit y 1 = y+fixedReverse 10 8 m y :=
      sound ten (d:=8) (ns:=[m])
        (by simp [march,hm,show m ≤ 2^8 from le,lo,up])
    cases i with
    | zero =>
      change y + Ordinary.rev 10 y = y + fixedReverse 10 8 m y at step
      change y ≠ Ordinary.rev 10 y ∧ (j % 11 = 0 → Agree ten d x y)
      refine ⟨?_,fun hj => frame_ok (n:=n) (m:=m) ?_⟩
      · rwa [Nat.add_left_cancel step]
      · simpa [hj] using ok
    | succ i =>
      rw [shift,step,show j+(i+1)=j+1+i by omega]
      exact ih rest i (by simpa using hi)

def Example (d n rounds x : Nat) : Prop :=
  (10^(n-1) ≤ x ∧ x < 10^n) ∧
  (∀ j : Nat, j ≤ rounds → Agree ten d x (orbit x (11*j))) ∧
  (∀ t : Nat, t ≤ 11*rounds → orbit x t ≠ Ordinary.rev 10 (orbit x t))

theorem certify {d n rounds x : Nat} (ms : List Nat)
    (h : 10^(n-1) ≤ x ∧ x < 10^n) (size : ms.length = 11*rounds+1)
    (ok : test d n x 0 x ms = true) : Example d n rounds x := by
  refine ⟨h,fun j hj => ?_,fun t ht => (test_ok ok t (by omega)).1⟩
  exact (test_ok ok (11*j) (by omega)).2 (by simp)
