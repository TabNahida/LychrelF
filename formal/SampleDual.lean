import SampleTag

/-! Reflection in the middle digit sum 9 complements both carries. The
width bits of the local calculation stay fixed. This operation need not
complement the leading digits of a genuine integer. -/
namespace DecimalSample

def flip (x : Row) : Row :=
  ⟨fun i => 18-x.q i, fun i => 1-x.c i, fun i => 1-x.h i,
    fun i => 9-x.d i, fun i => 9-x.u i⟩

def dual (s : Strip) : Strip := fun t => flip (s t)

variable {n e i t : Nat} {x y : Row} {s : Strip} {g l r : Tape}

theorem Step.flip_step (v : Step x y n e) : Step (flip x) (flip y) n e := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,v.bit,?_⟩
  · intro i _; simp only [flip];omega
  · intro i _; simp only [flip];omega
  · intro i _; simp only [flip];omega
  · intro i _; simp only [flip];omega
  · intro i _; simp only [flip];omega
  · intro i p
    have := v.left i (by omega)
    have := v.left (i+1) p
    have := v.smallL i p
    have := v.low i p
    have := v.capacity i p
    simp only [flip]
    omega
  · intro i p
    have := v.right i (by omega)
    have := v.right (i+1) p
    have := v.smallH i p
    have := v.high i p
    have := v.capacity i p
    simp only [flip]
    omega
  · intro i p
    have := v.smallL (i+e) p
    have := v.smallH i (by omega)
    have := v.join i p
    simp only [flip]
    omega

theorem Runs.dual_run (v : Runs s n g t) : Runs (dual s) n g t :=
  fun i p => (v i p).flip_step

theorem unaltered (d : Nat) : 18-d ≠ 9 ↔ d ≠ 9 := by omega

theorem Gate.dual_gate (u : Gate s n g t l r) : Gate (dual s) n g t l r :=
  ⟨u.bounded,u.order,fun i h => (unaltered _).mpr (u.keepL i h),
    fun i h => (unaltered _).mpr (u.keepR i h),u.shrink⟩

def shifted (s : Strip) (g : Tape) (t i : Nat) := (label s g t i+6)%11

theorem shifted_dual (v : Runs s n g t) (p : 0 < i) (f : i ≤ n)
    (past : ∃ k, k < t ∧ g k = 1) :
    shifted s g t i + shifted (dual s) g t i = 10 := by
  induction t with
  | zero => obtain ⟨_,f,_⟩ := past;omega
  | succ t ih =>
    have k := v t (Nat.lt_succ_self _)
    have := k.left i f
    by_cases step : g t = 0
    · have prev : ∃ j, j < t ∧ g j = 1 := by
        obtain ⟨j,a,b⟩ := past
        have : j ≠ t := by intro u;subst j;omega
        exact ⟨j,by omega,b⟩
      have old := ih v.drop prev
      have := k.right i f
      simp only [shifted,label,advance,step,ite_true,dual,flip] at old ⊢
      omega
    · have := k.right (i-1) (by omega)
      have := k.capacity (i-1) (by omega)
      simp only [shifted,label,advance,ite_eq_right step,dual,flip]
      omega

theorem favorable (d : Nat) (p : d ≤ 18) (s : d ≠ 9) :
    (9 < d ↔ ¬9 < 18-d) ∧
    ((d = 0 ∨ d = 11) → 18-d ≠ 0 ∧ 18-d ≠ 11) ∧
    ((18-d = 0 ∨ 18-d = 11) → d ≠ 0 ∧ d ≠ 11) := by omega

/-- A free unequal pair gives exactly ten representatives of each residue. -/
theorem uneven : (List.range 9).all (fun r =>
    ((List.range 100).filter (fun a => decide (a/10 ≠ a%10 ∧
      (a/10+a%10)%9 = r))).length == 10) = true := by decide +kernel

end DecimalSample
