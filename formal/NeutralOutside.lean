import NeutralFour

/-! Finite sets of affine cuts, closed under the indicated column relation.
The integer parameter k is unbounded. -/
namespace NeutralFour
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem O3_3_1_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨0, 16+8*k, 1, 1, -1, 0, 1, 0⟩ n) :
    n = ⟨0, 16+8*k, 1, 1, -1, 0, 1, 0⟩ ∨
      n = ⟨1, 16+8*k, 1, 0, 8+4*k, 0, 1, 0⟩ ∨
      n = ⟨1, 7+4*k, 0, 0, 8+4*k, 1, 1, 0⟩ ∨
      n = ⟨0, 7+4*k, 0, 1, -1, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨1, 16+8*k, 1, 0, 8+4*k, 0, 1, 0⟩ n) :
    n = ⟨1, 3+2*k, 0, 0, 8+4*k, 1, 1, 0⟩ ∨
      n = ⟨1, 3+2*k, 0, 0, 7+4*k, 1, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨1, 7+4*k, 0, 0, 8+4*k, 1, 1, 0⟩ n) :
    n = ⟨0, 13+6*k, 1, 1, 3+2*k, 0, 0, 0⟩ ∨
      n = ⟨0, 13+6*k, 1, 1, 2+2*k, 0, 0, 1⟩ ∨
      n = ⟨0, 12+6*k, 1, 1, 3+2*k, 0, 1, 0⟩ ∨
      n = ⟨0, 12+6*k, 1, 1, 2+2*k, 0, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_3 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨0, 7+4*k, 0, 1, -1, 1, 1, 0⟩ n) :
    n = ⟨1, 8+4*k, 0, 0, 12+6*k, 1, 0, 0⟩ ∨
      n = ⟨1, 7+4*k, 0, 0, 12+6*k, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_4 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨1, 3+2*k, 0, 0, 8+4*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_5 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨1, 3+2*k, 0, 0, 7+4*k, 1, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_6 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨0, 13+6*k, 1, 1, 3+2*k, 0, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_7 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨0, 13+6*k, 1, 1, 2+2*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_8 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨0, 12+6*k, 1, 1, 3+2*k, 0, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_9 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨0, 12+6*k, 1, 1, 2+2*k, 0, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_10 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨1, 8+4*k, 0, 0, 12+6*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_1_11 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (17+8*k) ⟨1, 7+4*k, 0, 0, 12+6*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noO3_3_1 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (back (17+8*k)) rim (outside (17+8*k) 1 1 0) := by
  apply exclude (fun n => n = ⟨0, 16+8*k, 1, 1, -1, 0, 1, 0⟩ ∨
    n = ⟨1, 16+8*k, 1, 0, 8+4*k, 0, 1, 0⟩ ∨
    n = ⟨1, 7+4*k, 0, 0, 8+4*k, 1, 1, 0⟩ ∨
    n = ⟨0, 7+4*k, 0, 1, -1, 1, 1, 0⟩ ∨
    n = ⟨1, 3+2*k, 0, 0, 8+4*k, 1, 1, 0⟩ ∨
    n = ⟨1, 3+2*k, 0, 0, 7+4*k, 1, 1, 1⟩ ∨
    n = ⟨0, 13+6*k, 1, 1, 3+2*k, 0, 0, 0⟩ ∨
    n = ⟨0, 13+6*k, 1, 1, 2+2*k, 0, 0, 1⟩ ∨
    n = ⟨0, 12+6*k, 1, 1, 3+2*k, 0, 1, 0⟩ ∨
    n = ⟨0, 12+6*k, 1, 1, 2+2*k, 0, 1, 1⟩ ∨
    n = ⟨1, 8+4*k, 0, 0, 12+6*k, 1, 0, 0⟩ ∨
    n = ⟨1, 7+4*k, 0, 0, 12+6*k, 1, 1, 0⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_0 k hk n h
      rcases e with g | g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_1 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_2 k hk n h
      rcases e with g | g | g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_3 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (g)))))))))))
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_4 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_5 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_6 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_7 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_8 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_9 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_10 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_1_11 k hk n h
      exact e.elim
  · have e : outside (17+8*k) 1 1 0 = ⟨0, 16+8*k, 1, 1, -1, 0, 1, 0⟩ := by
      simp only [outside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

private theorem O3_3_5_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨0, 20+8*k, 1, 1, -1, 0, 1, 0⟩ n) :
    n = ⟨0, 20+8*k, 1, 1, -1, 0, 1, 0⟩ ∨
      n = ⟨1, 20+8*k, 1, 0, 10+4*k, 0, 1, 0⟩ ∨
      n = ⟨1, 9+4*k, 0, 0, 10+4*k, 1, 1, 0⟩ ∨
      n = ⟨0, 9+4*k, 0, 1, -1, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨1, 20+8*k, 1, 0, 10+4*k, 0, 1, 0⟩ n) :
    n = ⟨1, 4+2*k, 0, 0, 10+4*k, 1, 1, 0⟩ ∨
      n = ⟨1, 4+2*k, 0, 0, 9+4*k, 1, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨1, 9+4*k, 0, 0, 10+4*k, 1, 1, 0⟩ n) :
    n = ⟨0, 16+6*k, 1, 1, 4+2*k, 0, 0, 0⟩ ∨
      n = ⟨0, 16+6*k, 1, 1, 3+2*k, 0, 0, 1⟩ ∨
      n = ⟨0, 15+6*k, 1, 1, 4+2*k, 0, 1, 0⟩ ∨
      n = ⟨0, 15+6*k, 1, 1, 3+2*k, 0, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_3 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨0, 9+4*k, 0, 1, -1, 1, 1, 0⟩ n) :
    n = ⟨1, 10+4*k, 0, 0, 15+6*k, 1, 0, 0⟩ ∨
      n = ⟨1, 9+4*k, 0, 0, 15+6*k, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_4 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨1, 4+2*k, 0, 0, 10+4*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_5 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨1, 4+2*k, 0, 0, 9+4*k, 1, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_6 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨0, 16+6*k, 1, 1, 4+2*k, 0, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_7 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨0, 16+6*k, 1, 1, 3+2*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_8 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨0, 15+6*k, 1, 1, 4+2*k, 0, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_9 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨0, 15+6*k, 1, 1, 3+2*k, 0, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_10 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨1, 10+4*k, 0, 0, 15+6*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem O3_3_5_11 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : back (21+8*k) ⟨1, 9+4*k, 0, 0, 15+6*k, 1, 1, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [back, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),(h|h),(h|h),(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noO3_3_5 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (back (21+8*k)) rim (outside (21+8*k) 1 1 0) := by
  apply exclude (fun n => n = ⟨0, 20+8*k, 1, 1, -1, 0, 1, 0⟩ ∨
    n = ⟨1, 20+8*k, 1, 0, 10+4*k, 0, 1, 0⟩ ∨
    n = ⟨1, 9+4*k, 0, 0, 10+4*k, 1, 1, 0⟩ ∨
    n = ⟨0, 9+4*k, 0, 1, -1, 1, 1, 0⟩ ∨
    n = ⟨1, 4+2*k, 0, 0, 10+4*k, 1, 1, 0⟩ ∨
    n = ⟨1, 4+2*k, 0, 0, 9+4*k, 1, 1, 1⟩ ∨
    n = ⟨0, 16+6*k, 1, 1, 4+2*k, 0, 0, 0⟩ ∨
    n = ⟨0, 16+6*k, 1, 1, 3+2*k, 0, 0, 1⟩ ∨
    n = ⟨0, 15+6*k, 1, 1, 4+2*k, 0, 1, 0⟩ ∨
    n = ⟨0, 15+6*k, 1, 1, 3+2*k, 0, 1, 1⟩ ∨
    n = ⟨1, 10+4*k, 0, 0, 15+6*k, 1, 0, 0⟩ ∨
    n = ⟨1, 9+4*k, 0, 0, 15+6*k, 1, 1, 0⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_0 k hk n h
      rcases e with g | g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_1 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_2 k hk n h
      rcases e with g | g | g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_3 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (g)))))))))))
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_4 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_5 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_6 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_7 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_8 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_9 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_10 k hk n h
      exact e.elim
    · refine ⟨by simp [rim], ?_⟩
      intro n h
      have e := O3_3_5_11 k hk n h
      exact e.elim
  · have e : outside (21+8*k) 1 1 0 = ⟨0, 20+8*k, 1, 1, -1, 0, 1, 0⟩ := by
      simp only [outside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

end NeutralFour
