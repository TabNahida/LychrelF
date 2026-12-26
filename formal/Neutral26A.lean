import NeutralFour

/-! Finite sets of affine cuts, closed under the indicated column relation.
The integer parameter k is unbounded. -/
namespace NeutralFour
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem I5_8_26_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -281-256*k, 0, 1, -1, 0, 0, 1⟩ n) :
    n = ⟨1, -281-256*k, 0, 1, -1, 0, 0, 1⟩ ∨
      n = ⟨1, -210-192*k, 1, 0, 140+128*k, 1, 0, 0⟩ ∨
      n = ⟨1, -140-128*k, 0, 0, -1, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -210-192*k, 1, 0, 140+128*k, 1, 0, 0⟩ n) :
    n = ⟨0, -123-112*k, 1, 1, 105+96*k, 0, 0, 0⟩ ∨
      n = ⟨0, -264-240*k, 0, 1, 104+96*k, 1, 0, 0⟩ ∨
      n = ⟨1, -122-112*k, 1, 1, 105+96*k, 0, 0, 0⟩ ∨
      n = ⟨1, -263-240*k, 0, 1, 104+96*k, 1, 0, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -140-128*k, 0, 0, -1, 0, 0, 1⟩ n) :
    n = ⟨0, -105-96*k, 0, 0, 210+192*k, 1, 1, 0⟩ ∨
      n = ⟨1, -104-96*k, 0, 0, 210+192*k, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_3 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -123-112*k, 1, 1, 105+96*k, 0, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_4 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -264-240*k, 0, 1, 104+96*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_5 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -122-112*k, 1, 1, 105+96*k, 0, 0, 0⟩ n) :
    n = ⟨0, -207-188*k, 0, 1, 97+88*k, 0, 0, 0⟩ ∨
      n = ⟨1, -206-188*k, 0, 1, 97+88*k, 0, 0, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_6 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -263-240*k, 0, 1, 104+96*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_7 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -105-96*k, 0, 0, 210+192*k, 1, 1, 0⟩ n) :
    n = ⟨0, -97-88*k, 0, 0, 122+112*k, 1, 1, 1⟩ ∨
      n = ⟨1, -96-88*k, 0, 0, 122+112*k, 1, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_8 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -104-96*k, 0, 0, 210+192*k, 1, 1, 0⟩ n) :
    n = ⟨0, -27-24*k, 0, 0, 264+240*k, 0, 0, 1⟩ ∨
      n = ⟨0, -167-152*k, 1, 0, 263+240*k, 1, 0, 1⟩ ∨
      n = ⟨1, -26-24*k, 0, 0, 264+240*k, 0, 0, 1⟩ ∨
      n = ⟨1, -166-152*k, 1, 0, 263+240*k, 1, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_9 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -207-188*k, 0, 1, 97+88*k, 0, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_10 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -206-188*k, 0, 1, 97+88*k, 0, 0, 0⟩ n) :
    n = ⟨0, -6-7*k, 1, 0, 146+134*k, 1, 0, 0⟩ ∨
      n = ⟨1, -5-7*k, 1, 0, 146+134*k, 1, 0, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_11 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -97-88*k, 0, 0, 122+112*k, 1, 1, 1⟩ n) :
    n = ⟨0, -6-6*k, 1, 0, 207+188*k, 0, 0, 1⟩ ∨
      n = ⟨0, -147-134*k, 0, 0, 206+188*k, 1, 0, 1⟩ ∨
      n = ⟨1, -5-6*k, 1, 0, 207+188*k, 0, 0, 1⟩ ∨
      n = ⟨1, -146-134*k, 0, 0, 206+188*k, 1, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_12 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -96-88*k, 0, 0, 122+112*k, 1, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_13 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -27-24*k, 0, 0, 264+240*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_14 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -167-152*k, 1, 0, 263+240*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_15 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -26-24*k, 0, 0, 264+240*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_16 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -166-152*k, 1, 0, 263+240*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_17 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -6-7*k, 1, 0, 146+134*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_18 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -5-7*k, 1, 0, 146+134*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_19 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -6-6*k, 1, 0, 207+188*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_20 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨0, -147-134*k, 0, 0, 206+188*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_21 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -5-6*k, 1, 0, 207+188*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_26_22 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (282+256*k) ⟨1, -146-134*k, 0, 0, 206+188*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI5_8_26 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (282+256*k)) (cap (282+256*k)) (inside (282+256*k) 1 0 1) := by
  apply exclude (fun n => n = ⟨1, -281-256*k, 0, 1, -1, 0, 0, 1⟩ ∨
    n = ⟨1, -210-192*k, 1, 0, 140+128*k, 1, 0, 0⟩ ∨
    n = ⟨1, -140-128*k, 0, 0, -1, 0, 0, 1⟩ ∨
    n = ⟨0, -123-112*k, 1, 1, 105+96*k, 0, 0, 0⟩ ∨
    n = ⟨0, -264-240*k, 0, 1, 104+96*k, 1, 0, 0⟩ ∨
    n = ⟨1, -122-112*k, 1, 1, 105+96*k, 0, 0, 0⟩ ∨
    n = ⟨1, -263-240*k, 0, 1, 104+96*k, 1, 0, 0⟩ ∨
    n = ⟨0, -105-96*k, 0, 0, 210+192*k, 1, 1, 0⟩ ∨
    n = ⟨1, -104-96*k, 0, 0, 210+192*k, 1, 1, 0⟩ ∨
    n = ⟨0, -207-188*k, 0, 1, 97+88*k, 0, 0, 0⟩ ∨
    n = ⟨1, -206-188*k, 0, 1, 97+88*k, 0, 0, 0⟩ ∨
    n = ⟨0, -97-88*k, 0, 0, 122+112*k, 1, 1, 1⟩ ∨
    n = ⟨1, -96-88*k, 0, 0, 122+112*k, 1, 1, 1⟩ ∨
    n = ⟨0, -27-24*k, 0, 0, 264+240*k, 0, 0, 1⟩ ∨
    n = ⟨0, -167-152*k, 1, 0, 263+240*k, 1, 0, 1⟩ ∨
    n = ⟨1, -26-24*k, 0, 0, 264+240*k, 0, 0, 1⟩ ∨
    n = ⟨1, -166-152*k, 1, 0, 263+240*k, 1, 0, 1⟩ ∨
    n = ⟨0, -6-7*k, 1, 0, 146+134*k, 1, 0, 0⟩ ∨
    n = ⟨1, -5-7*k, 1, 0, 146+134*k, 1, 0, 0⟩ ∨
    n = ⟨0, -6-6*k, 1, 0, 207+188*k, 0, 0, 1⟩ ∨
    n = ⟨0, -147-134*k, 0, 0, 206+188*k, 1, 0, 1⟩ ∨
    n = ⟨1, -5-6*k, 1, 0, 207+188*k, 0, 0, 1⟩ ∨
    n = ⟨1, -146-134*k, 0, 0, 206+188*k, 1, 0, 1⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_1 k hk n h
      rcases e with g | g | g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_2 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_3 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_4 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_5 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_6 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_7 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_8 k hk n h
      rcases e with g | g | g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_9 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_10 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_11 k hk n h
      rcases e with g | g | g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (g))))))))))))))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_12 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_13 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_14 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_15 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_16 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_17 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_18 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_19 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_20 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_21 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_26_22 k hk n h
      exact e.elim
  · have e : inside (282+256*k) 1 0 1 = ⟨1, -281-256*k, 0, 1, -1, 0, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

end NeutralFour
