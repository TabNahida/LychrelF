import NeutralFour

/-! Finite sets of affine cuts, closed under the indicated column relation.
The integer parameter k is unbounded. -/
namespace NeutralFour
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem I0_0_0_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+1*k) ⟨1, -16-1*k, 1, 0, -1, 0, 1, 0⟩ n) :
    n = ⟨1, -16-1*k, 1, 0, -1, 0, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI0_0_0 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (17+1*k)) (cap (17+1*k)) (inside (17+1*k) 0 0 0) := by
  apply exclude (fun n => n = ⟨1, -16-1*k, 1, 0, -1, 0, 1, 0⟩)
  · intro x hx
    rcases hx with rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I0_0_0_0 k hk n h
      exact e
  · have e : inside (17+1*k) 0 0 0 = ⟨1, -16-1*k, 1, 0, -1, 0, 1, 0⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact e

private theorem I2_0_0_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+1*k) ⟨1, -16-1*k, 1, 0, 16+1*k, 1, 1, 0⟩ n) :
    n = ⟨1, -16-1*k, 1, 0, 16+1*k, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI2_0_0 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (17+1*k)) (cap (17+1*k)) (inside (17+1*k) 0 1 0) := by
  apply exclude (fun n => n = ⟨1, -16-1*k, 1, 0, 16+1*k, 1, 1, 0⟩)
  · intro x hx
    rcases hx with rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I2_0_0_0 k hk n h
      exact e
  · have e : inside (17+1*k) 0 1 0 = ⟨1, -16-1*k, 1, 0, 16+1*k, 1, 1, 0⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact e

private theorem I4_0_0_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+1*k) ⟨1, -16-1*k, 1, 0, -1, 0, 0, 1⟩ n) :
    n = ⟨1, -16-1*k, 1, 0, -1, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI4_0_0 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (17+1*k)) (cap (17+1*k)) (inside (17+1*k) 0 0 1) := by
  apply exclude (fun n => n = ⟨1, -16-1*k, 1, 0, -1, 0, 0, 1⟩)
  · intro x hx
    rcases hx with rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I4_0_0_0 k hk n h
      exact e
  · have e : inside (17+1*k) 0 0 1 = ⟨1, -16-1*k, 1, 0, -1, 0, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact e

private theorem I6_0_0_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+1*k) ⟨1, -16-1*k, 1, 0, 16+1*k, 1, 0, 1⟩ n) :
    n = ⟨1, -16-1*k, 1, 0, 16+1*k, 1, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI6_0_0 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (17+1*k)) (cap (17+1*k)) (inside (17+1*k) 0 1 1) := by
  apply exclude (fun n => n = ⟨1, -16-1*k, 1, 0, 16+1*k, 1, 0, 1⟩)
  · intro x hx
    rcases hx with rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I6_0_0_0 k hk n h
      exact e
  · have e : inside (17+1*k) 0 1 1 = ⟨1, -16-1*k, 1, 0, 16+1*k, 1, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact e

private theorem I1_1_0_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (18+2*k) ⟨1, -17-2*k, 0, 1, -1, 0, 1, 0⟩ n) :
    n = ⟨1, -17-2*k, 0, 1, -1, 0, 1, 0⟩ ∨
      n = ⟨1, -8-1*k, 0, 0, -1, 0, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I1_1_0_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (18+2*k) ⟨1, -8-1*k, 0, 0, -1, 0, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI1_1_0 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (18+2*k)) (cap (18+2*k)) (inside (18+2*k) 1 0 0) := by
  apply exclude (fun n => n = ⟨1, -17-2*k, 0, 1, -1, 0, 1, 0⟩ ∨
    n = ⟨1, -8-1*k, 0, 0, -1, 0, 1, 0⟩)
  · intro x hx
    rcases hx with rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I1_1_0_0 k hk n h
      rcases e with g | g
      · exact Or.inl g
      · exact Or.inr (g)
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I1_1_0_1 k hk n h
      exact e.elim
  · have e : inside (18+2*k) 1 0 0 = ⟨1, -17-2*k, 0, 1, -1, 0, 1, 0⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I1_1_1_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+2*k) ⟨1, -16-2*k, 0, 1, -1, 0, 1, 0⟩ n) :
    n = ⟨1, -16-2*k, 0, 1, -1, 0, 1, 0⟩ ∨
      n = ⟨1, -7-1*k, 1, 0, -1, 0, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I1_1_1_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+2*k) ⟨1, -7-1*k, 1, 0, -1, 0, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI1_1_1 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (17+2*k)) (cap (17+2*k)) (inside (17+2*k) 1 0 0) := by
  apply exclude (fun n => n = ⟨1, -16-2*k, 0, 1, -1, 0, 1, 0⟩ ∨
    n = ⟨1, -7-1*k, 1, 0, -1, 0, 1, 0⟩)
  · intro x hx
    rcases hx with rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I1_1_1_0 k hk n h
      rcases e with g | g
      · exact Or.inl g
      · exact Or.inr (g)
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I1_1_1_1 k hk n h
      exact e.elim
  · have e : inside (17+2*k) 1 0 0 = ⟨1, -16-2*k, 0, 1, -1, 0, 1, 0⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I7_1_0_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (18+2*k) ⟨1, -17-2*k, 0, 1, 17+2*k, 1, 0, 1⟩ n) :
    n = ⟨1, -17-2*k, 0, 1, 17+2*k, 1, 0, 1⟩ ∨
      n = ⟨1, -8-1*k, 0, 0, 17+2*k, 1, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I7_1_0_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (18+2*k) ⟨1, -8-1*k, 0, 0, 17+2*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI7_1_0 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (18+2*k)) (cap (18+2*k)) (inside (18+2*k) 1 1 1) := by
  apply exclude (fun n => n = ⟨1, -17-2*k, 0, 1, 17+2*k, 1, 0, 1⟩ ∨
    n = ⟨1, -8-1*k, 0, 0, 17+2*k, 1, 0, 1⟩)
  · intro x hx
    rcases hx with rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I7_1_0_0 k hk n h
      rcases e with g | g
      · exact Or.inl g
      · exact Or.inr (g)
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I7_1_0_1 k hk n h
      exact e.elim
  · have e : inside (18+2*k) 1 1 1 = ⟨1, -17-2*k, 0, 1, 17+2*k, 1, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I7_1_1_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+2*k) ⟨1, -16-2*k, 0, 1, 16+2*k, 1, 0, 1⟩ n) :
    n = ⟨1, -16-2*k, 0, 1, 16+2*k, 1, 0, 1⟩ ∨
      n = ⟨1, -7-1*k, 1, 0, 16+2*k, 1, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I7_1_1_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+2*k) ⟨1, -7-1*k, 1, 0, 16+2*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI7_1_1 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (17+2*k)) (cap (17+2*k)) (inside (17+2*k) 1 1 1) := by
  apply exclude (fun n => n = ⟨1, -16-2*k, 0, 1, 16+2*k, 1, 0, 1⟩ ∨
    n = ⟨1, -7-1*k, 1, 0, 16+2*k, 1, 0, 1⟩)
  · intro x hx
    rcases hx with rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I7_1_1_0 k hk n h
      rcases e with g | g
      · exact Or.inl g
      · exact Or.inr (g)
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I7_1_1_1 k hk n h
      exact e.elim
  · have e : inside (17+2*k) 1 1 1 = ⟨1, -16-2*k, 0, 1, 16+2*k, 1, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

end NeutralFour
