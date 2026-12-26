import NeutralFour

/-! Finite sets of affine cuts, closed under the indicated column relation.
The integer parameter k is unbounded. -/
namespace NeutralFour
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem I3_2_0_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (20+4*k) ⟨1, -19-4*k, 0, 1, 19+4*k, 1, 1, 0⟩ n) :
    n = ⟨1, -19-4*k, 0, 1, 19+4*k, 1, 1, 0⟩ ∨
      n = ⟨1, -9-2*k, 0, 0, 19+4*k, 1, 1, 0⟩ ∨
      n = ⟨1, -4-1*k, 0, 0, 9+2*k, 0, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_2_0_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (20+4*k) ⟨1, -9-2*k, 0, 0, 19+4*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_2_0_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (20+4*k) ⟨1, -4-1*k, 0, 0, 9+2*k, 0, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI3_2_0 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (20+4*k)) (cap (20+4*k)) (inside (20+4*k) 1 1 0) := by
  apply exclude (fun n => n = ⟨1, -19-4*k, 0, 1, 19+4*k, 1, 1, 0⟩ ∨
    n = ⟨1, -9-2*k, 0, 0, 19+4*k, 1, 1, 0⟩ ∨
    n = ⟨1, -4-1*k, 0, 0, 9+2*k, 0, 1, 1⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_2_0_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_2_0_1 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_2_0_2 k hk n h
      exact e.elim
  · have e : inside (20+4*k) 1 1 0 = ⟨1, -19-4*k, 0, 1, 19+4*k, 1, 1, 0⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I3_2_2_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (18+4*k) ⟨1, -17-4*k, 0, 1, 17+4*k, 1, 1, 0⟩ n) :
    n = ⟨1, -17-4*k, 0, 1, 17+4*k, 1, 1, 0⟩ ∨
      n = ⟨1, -8-2*k, 0, 0, 17+4*k, 1, 1, 0⟩ ∨
      n = ⟨1, -3-1*k, 1, 0, 8+2*k, 0, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_2_2_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (18+4*k) ⟨1, -8-2*k, 0, 0, 17+4*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_2_2_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (18+4*k) ⟨1, -3-1*k, 1, 0, 8+2*k, 0, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI3_2_2 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (18+4*k)) (cap (18+4*k)) (inside (18+4*k) 1 1 0) := by
  apply exclude (fun n => n = ⟨1, -17-4*k, 0, 1, 17+4*k, 1, 1, 0⟩ ∨
    n = ⟨1, -8-2*k, 0, 0, 17+4*k, 1, 1, 0⟩ ∨
    n = ⟨1, -3-1*k, 1, 0, 8+2*k, 0, 1, 1⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_2_2_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_2_2_1 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_2_2_2 k hk n h
      exact e.elim
  · have e : inside (18+4*k) 1 1 0 = ⟨1, -17-4*k, 0, 1, 17+4*k, 1, 1, 0⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I5_2_1_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+4*k) ⟨1, -16-4*k, 0, 1, -1, 0, 0, 1⟩ n) :
    n = ⟨1, -16-4*k, 0, 1, -1, 0, 0, 1⟩ ∨
      n = ⟨1, -11-3*k, 1, 0, 7+2*k, 1, 1, 0⟩ ∨
      n = ⟨1, -7-2*k, 1, 0, -1, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_2_1_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+4*k) ⟨1, -11-3*k, 1, 0, 7+2*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_2_1_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (17+4*k) ⟨1, -7-2*k, 1, 0, -1, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI5_2_1 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (17+4*k)) (cap (17+4*k)) (inside (17+4*k) 1 0 1) := by
  apply exclude (fun n => n = ⟨1, -16-4*k, 0, 1, -1, 0, 0, 1⟩ ∨
    n = ⟨1, -11-3*k, 1, 0, 7+2*k, 1, 1, 0⟩ ∨
    n = ⟨1, -7-2*k, 1, 0, -1, 0, 0, 1⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_2_1_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_2_1_1 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_2_1_2 k hk n h
      exact e.elim
  · have e : inside (17+4*k) 1 0 1 = ⟨1, -16-4*k, 0, 1, -1, 0, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I5_2_3_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (19+4*k) ⟨1, -18-4*k, 0, 1, -1, 0, 0, 1⟩ n) :
    n = ⟨1, -18-4*k, 0, 1, -1, 0, 0, 1⟩ ∨
      n = ⟨1, -13-3*k, 0, 0, 8+2*k, 1, 1, 0⟩ ∨
      n = ⟨1, -8-2*k, 1, 0, -1, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_2_3_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (19+4*k) ⟨1, -13-3*k, 0, 0, 8+2*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_2_3_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (19+4*k) ⟨1, -8-2*k, 1, 0, -1, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI5_2_3 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (19+4*k)) (cap (19+4*k)) (inside (19+4*k) 1 0 1) := by
  apply exclude (fun n => n = ⟨1, -18-4*k, 0, 1, -1, 0, 0, 1⟩ ∨
    n = ⟨1, -13-3*k, 0, 0, 8+2*k, 1, 1, 0⟩ ∨
    n = ⟨1, -8-2*k, 1, 0, -1, 0, 0, 1⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_2_3_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_2_3_1 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_2_3_2 k hk n h
      exact e.elim
  · have e : inside (19+4*k) 1 0 1 = ⟨1, -18-4*k, 0, 1, -1, 0, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I5_3_0_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (24+8*k) ⟨1, -23-8*k, 0, 1, -1, 0, 0, 1⟩ n) :
    n = ⟨1, -23-8*k, 0, 1, -1, 0, 0, 1⟩ ∨
      n = ⟨1, -17-6*k, 0, 0, 11+4*k, 1, 0, 0⟩ ∨
      n = ⟨1, -11-4*k, 0, 0, -1, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_3_0_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (24+8*k) ⟨1, -17-6*k, 0, 0, 11+4*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_3_0_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (24+8*k) ⟨1, -11-4*k, 0, 0, -1, 0, 0, 1⟩ n) :
    n = ⟨0, -8-3*k, 1, 0, 17+6*k, 1, 0, 0⟩ ∨
      n = ⟨1, -7-3*k, 1, 0, 17+6*k, 1, 0, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_3_0_3 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (24+8*k) ⟨0, -8-3*k, 1, 0, 17+6*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_3_0_4 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (24+8*k) ⟨1, -7-3*k, 1, 0, 17+6*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI5_3_0 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (24+8*k)) (cap (24+8*k)) (inside (24+8*k) 1 0 1) := by
  apply exclude (fun n => n = ⟨1, -23-8*k, 0, 1, -1, 0, 0, 1⟩ ∨
    n = ⟨1, -17-6*k, 0, 0, 11+4*k, 1, 0, 0⟩ ∨
    n = ⟨1, -11-4*k, 0, 0, -1, 0, 0, 1⟩ ∨
    n = ⟨0, -8-3*k, 1, 0, 17+6*k, 1, 0, 0⟩ ∨
    n = ⟨1, -7-3*k, 1, 0, 17+6*k, 1, 0, 0⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_0_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_0_1 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_0_2 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (g))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_0_3 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_0_4 k hk n h
      exact e.elim
  · have e : inside (24+8*k) 1 0 1 = ⟨1, -23-8*k, 0, 1, -1, 0, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I5_3_4_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (20+8*k) ⟨1, -19-8*k, 0, 1, -1, 0, 0, 1⟩ n) :
    n = ⟨1, -19-8*k, 0, 1, -1, 0, 0, 1⟩ ∨
      n = ⟨1, -14-6*k, 0, 0, 9+4*k, 1, 0, 0⟩ ∨
      n = ⟨1, -9-4*k, 0, 0, -1, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_3_4_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (20+8*k) ⟨1, -14-6*k, 0, 0, 9+4*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_3_4_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (20+8*k) ⟨1, -9-4*k, 0, 0, -1, 0, 0, 1⟩ n) :
    n = ⟨0, -7-3*k, 0, 0, 14+6*k, 1, 0, 0⟩ ∨
      n = ⟨1, -6-3*k, 0, 0, 14+6*k, 1, 0, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_3_4_3 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (20+8*k) ⟨0, -7-3*k, 0, 0, 14+6*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_3_4_4 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (20+8*k) ⟨1, -6-3*k, 0, 0, 14+6*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI5_3_4 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (20+8*k)) (cap (20+8*k)) (inside (20+8*k) 1 0 1) := by
  apply exclude (fun n => n = ⟨1, -19-8*k, 0, 1, -1, 0, 0, 1⟩ ∨
    n = ⟨1, -14-6*k, 0, 0, 9+4*k, 1, 0, 0⟩ ∨
    n = ⟨1, -9-4*k, 0, 0, -1, 0, 0, 1⟩ ∨
    n = ⟨0, -7-3*k, 0, 0, 14+6*k, 1, 0, 0⟩ ∨
    n = ⟨1, -6-3*k, 0, 0, 14+6*k, 1, 0, 0⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_4_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_4_1 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_4_2 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (g))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_4_3 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_3_4_4 k hk n h
      exact e.elim
  · have e : inside (20+8*k) 1 0 1 = ⟨1, -19-8*k, 0, 1, -1, 0, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

end NeutralFour
