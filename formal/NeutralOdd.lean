import NeutralFour

/-! Finite sets of affine cuts, closed under the indicated column relation.
The integer parameter k is unbounded. -/
namespace NeutralFour
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem I3_4_7_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (23+16*k) ⟨1, -22-16*k, 0, 1, 22+16*k, 1, 1, 0⟩ n) :
    n = ⟨1, -22-16*k, 0, 1, 22+16*k, 1, 1, 0⟩ ∨
      n = ⟨1, -10-8*k, 1, 0, 22+16*k, 1, 1, 0⟩ ∨
      n = ⟨1, -5-4*k, 0, 0, 11+8*k, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_7_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (23+16*k) ⟨1, -10-8*k, 1, 0, 22+16*k, 1, 1, 0⟩ n) :
    n = ⟨0, -20-14*k, 0, 1, 16+12*k, 0, 1, 1⟩ ∨
      n = ⟨1, -19-14*k, 0, 1, 16+12*k, 0, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_7_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (23+16*k) ⟨1, -5-4*k, 0, 0, 11+8*k, 0, 0, 1⟩ n) :
    n = ⟨0, -6-5*k, 0, 0, 1+2*k, 1, 1, 0⟩ ∨
      n = ⟨1, -5-5*k, 0, 0, 1+2*k, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_7_3 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (23+16*k) ⟨0, -20-14*k, 0, 1, 16+12*k, 0, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_7_4 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (23+16*k) ⟨1, -19-14*k, 0, 1, 16+12*k, 0, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_7_5 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (23+16*k) ⟨0, -6-5*k, 0, 0, 1+2*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_7_6 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (23+16*k) ⟨1, -5-5*k, 0, 0, 1+2*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI3_4_7 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (23+16*k)) (cap (23+16*k)) (inside (23+16*k) 1 1 0) := by
  apply exclude (fun n => n = ⟨1, -22-16*k, 0, 1, 22+16*k, 1, 1, 0⟩ ∨
    n = ⟨1, -10-8*k, 1, 0, 22+16*k, 1, 1, 0⟩ ∨
    n = ⟨1, -5-4*k, 0, 0, 11+8*k, 0, 0, 1⟩ ∨
    n = ⟨0, -20-14*k, 0, 1, 16+12*k, 0, 1, 1⟩ ∨
    n = ⟨1, -19-14*k, 0, 1, 16+12*k, 0, 1, 1⟩ ∨
    n = ⟨0, -6-5*k, 0, 0, 1+2*k, 1, 1, 0⟩ ∨
    n = ⟨1, -5-5*k, 0, 0, 1+2*k, 1, 1, 0⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_7_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_7_1 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_7_2 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (g))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_7_3 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_7_4 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_7_5 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_7_6 k hk n h
      exact e.elim
  · have e : inside (23+16*k) 1 1 0 = ⟨1, -22-16*k, 0, 1, 22+16*k, 1, 1, 0⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem I3_4_15_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (31+16*k) ⟨1, -30-16*k, 0, 1, 30+16*k, 1, 1, 0⟩ n) :
    n = ⟨1, -30-16*k, 0, 1, 30+16*k, 1, 1, 0⟩ ∨
      n = ⟨1, -14-8*k, 1, 0, 30+16*k, 1, 1, 0⟩ ∨
      n = ⟨1, -7-4*k, 0, 0, 15+8*k, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_15_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (31+16*k) ⟨1, -14-8*k, 1, 0, 30+16*k, 1, 1, 0⟩ n) :
    n = ⟨0, -27-14*k, 0, 1, 22+12*k, 0, 1, 1⟩ ∨
      n = ⟨1, -26-14*k, 0, 1, 22+12*k, 0, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_15_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (31+16*k) ⟨1, -7-4*k, 0, 0, 15+8*k, 0, 0, 1⟩ n) :
    n = ⟨0, -8-5*k, 1, 0, 2+2*k, 1, 1, 0⟩ ∨
      n = ⟨1, -7-5*k, 1, 0, 2+2*k, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_15_3 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (31+16*k) ⟨0, -27-14*k, 0, 1, 22+12*k, 0, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_15_4 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (31+16*k) ⟨1, -26-14*k, 0, 1, 22+12*k, 0, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_15_5 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (31+16*k) ⟨0, -8-5*k, 1, 0, 2+2*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I3_4_15_6 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (31+16*k) ⟨1, -7-5*k, 1, 0, 2+2*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI3_4_15 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (31+16*k)) (cap (31+16*k)) (inside (31+16*k) 1 1 0) := by
  apply exclude (fun n => n = ⟨1, -30-16*k, 0, 1, 30+16*k, 1, 1, 0⟩ ∨
    n = ⟨1, -14-8*k, 1, 0, 30+16*k, 1, 1, 0⟩ ∨
    n = ⟨1, -7-4*k, 0, 0, 15+8*k, 0, 0, 1⟩ ∨
    n = ⟨0, -27-14*k, 0, 1, 22+12*k, 0, 1, 1⟩ ∨
    n = ⟨1, -26-14*k, 0, 1, 22+12*k, 0, 1, 1⟩ ∨
    n = ⟨0, -8-5*k, 1, 0, 2+2*k, 1, 1, 0⟩ ∨
    n = ⟨1, -7-5*k, 1, 0, 2+2*k, 1, 1, 0⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_15_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_15_1 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_15_2 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (g))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_15_3 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_15_4 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_15_5 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I3_4_15_6 k hk n h
      exact e.elim
  · have e : inside (31+16*k) 1 1 0 = ⟨1, -30-16*k, 0, 1, 30+16*k, 1, 1, 0⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

end NeutralFour
