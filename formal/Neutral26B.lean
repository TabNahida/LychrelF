import NeutralFour

/-! Finite sets of affine cuts, closed under the indicated column relation.
The integer parameter k is unbounded. -/
namespace NeutralFour
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem I5_8_154_0 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -153-256*k, 0, 1, -1, 0, 0, 1⟩ n) :
    n = ⟨1, -153-256*k, 0, 1, -1, 0, 0, 1⟩ ∨
      n = ⟨1, -114-192*k, 1, 0, 76+128*k, 1, 0, 0⟩ ∨
      n = ⟨1, -76-128*k, 0, 0, -1, 0, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_1 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -114-192*k, 1, 0, 76+128*k, 1, 0, 0⟩ n) :
    n = ⟨0, -67-112*k, 1, 1, 57+96*k, 0, 0, 0⟩ ∨
      n = ⟨0, -144-240*k, 0, 1, 56+96*k, 1, 0, 0⟩ ∨
      n = ⟨1, -66-112*k, 1, 1, 57+96*k, 0, 0, 0⟩ ∨
      n = ⟨1, -143-240*k, 0, 1, 56+96*k, 1, 0, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_2 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -76-128*k, 0, 0, -1, 0, 0, 1⟩ n) :
    n = ⟨0, -57-96*k, 0, 0, 114+192*k, 1, 1, 0⟩ ∨
      n = ⟨1, -56-96*k, 0, 0, 114+192*k, 1, 1, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_3 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -67-112*k, 1, 1, 57+96*k, 0, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_4 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -144-240*k, 0, 1, 56+96*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_5 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -66-112*k, 1, 1, 57+96*k, 0, 0, 0⟩ n) :
    n = ⟨0, -113-188*k, 0, 1, 53+88*k, 0, 0, 0⟩ ∨
      n = ⟨1, -112-188*k, 0, 1, 53+88*k, 0, 0, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_6 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -143-240*k, 0, 1, 56+96*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_7 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -57-96*k, 0, 0, 114+192*k, 1, 1, 0⟩ n) :
    n = ⟨0, -53-88*k, 0, 0, 66+112*k, 1, 1, 1⟩ ∨
      n = ⟨1, -52-88*k, 0, 0, 66+112*k, 1, 1, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_8 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -56-96*k, 0, 0, 114+192*k, 1, 1, 0⟩ n) :
    n = ⟨0, -15-24*k, 0, 0, 144+240*k, 0, 0, 1⟩ ∨
      n = ⟨0, -91-152*k, 1, 0, 143+240*k, 1, 0, 1⟩ ∨
      n = ⟨1, -14-24*k, 0, 0, 144+240*k, 0, 0, 1⟩ ∨
      n = ⟨1, -90-152*k, 1, 0, 143+240*k, 1, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_9 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -113-188*k, 0, 1, 53+88*k, 0, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_10 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -112-188*k, 0, 1, 53+88*k, 0, 0, 0⟩ n) :
    n = ⟨0, -3-7*k, 0, 0, 79+134*k, 1, 0, 0⟩ ∨
      n = ⟨1, -2-7*k, 0, 0, 79+134*k, 1, 0, 0⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_11 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -53-88*k, 0, 0, 66+112*k, 1, 1, 1⟩ n) :
    n = ⟨0, -3-6*k, 1, 0, 113+188*k, 0, 0, 1⟩ ∨
      n = ⟨0, -80-134*k, 0, 0, 112+188*k, 1, 0, 1⟩ ∨
      n = ⟨1, -2-6*k, 1, 0, 113+188*k, 0, 0, 1⟩ ∨
      n = ⟨1, -79-134*k, 0, 0, 112+188*k, 1, 0, 1⟩ := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_12 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -52-88*k, 0, 0, 66+112*k, 1, 1, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_13 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -15-24*k, 0, 0, 144+240*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_14 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -91-152*k, 1, 0, 143+240*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_15 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -14-24*k, 0, 0, 144+240*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_16 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -90-152*k, 1, 0, 143+240*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_17 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -3-7*k, 0, 0, 79+134*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_18 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -2-7*k, 0, 0, 79+134*k, 1, 0, 0⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_19 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -3-6*k, 1, 0, 113+188*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_20 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨0, -80-134*k, 0, 0, 112+188*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_21 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -2-6*k, 1, 0, 113+188*k, 0, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

private theorem I5_8_154_22 (k : Int) (_hk : 0 ≤ k) (n : N)
    (h : step (154+256*k) ⟨1, -79-134*k, 0, 0, 112+188*k, 1, 0, 1⟩ n) :
    False := by
  rcases n with ⟨a,d,i,f,u,v,j,z⟩
  simp only [step, N.mk.injEq, Int.mul_one, Int.mul_zero] at *
  rcases h with ⟨x,y,p,q,r,s,t,w,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,h,(h|h),h,(h|h),(h|h),(h|h),h,(h|h)⟩
  all_goals grind (splits := 30) -ring

theorem noI5_8_154 (k : Int) (hk : 0 ≤ k) :
    ¬ Reaches (step (154+256*k)) (cap (154+256*k)) (inside (154+256*k) 1 0 1) := by
  apply exclude (fun n => n = ⟨1, -153-256*k, 0, 1, -1, 0, 0, 1⟩ ∨
    n = ⟨1, -114-192*k, 1, 0, 76+128*k, 1, 0, 0⟩ ∨
    n = ⟨1, -76-128*k, 0, 0, -1, 0, 0, 1⟩ ∨
    n = ⟨0, -67-112*k, 1, 1, 57+96*k, 0, 0, 0⟩ ∨
    n = ⟨0, -144-240*k, 0, 1, 56+96*k, 1, 0, 0⟩ ∨
    n = ⟨1, -66-112*k, 1, 1, 57+96*k, 0, 0, 0⟩ ∨
    n = ⟨1, -143-240*k, 0, 1, 56+96*k, 1, 0, 0⟩ ∨
    n = ⟨0, -57-96*k, 0, 0, 114+192*k, 1, 1, 0⟩ ∨
    n = ⟨1, -56-96*k, 0, 0, 114+192*k, 1, 1, 0⟩ ∨
    n = ⟨0, -113-188*k, 0, 1, 53+88*k, 0, 0, 0⟩ ∨
    n = ⟨1, -112-188*k, 0, 1, 53+88*k, 0, 0, 0⟩ ∨
    n = ⟨0, -53-88*k, 0, 0, 66+112*k, 1, 1, 1⟩ ∨
    n = ⟨1, -52-88*k, 0, 0, 66+112*k, 1, 1, 1⟩ ∨
    n = ⟨0, -15-24*k, 0, 0, 144+240*k, 0, 0, 1⟩ ∨
    n = ⟨0, -91-152*k, 1, 0, 143+240*k, 1, 0, 1⟩ ∨
    n = ⟨1, -14-24*k, 0, 0, 144+240*k, 0, 0, 1⟩ ∨
    n = ⟨1, -90-152*k, 1, 0, 143+240*k, 1, 0, 1⟩ ∨
    n = ⟨0, -3-7*k, 0, 0, 79+134*k, 1, 0, 0⟩ ∨
    n = ⟨1, -2-7*k, 0, 0, 79+134*k, 1, 0, 0⟩ ∨
    n = ⟨0, -3-6*k, 1, 0, 113+188*k, 0, 0, 1⟩ ∨
    n = ⟨0, -80-134*k, 0, 0, 112+188*k, 1, 0, 1⟩ ∨
    n = ⟨1, -2-6*k, 1, 0, 113+188*k, 0, 0, 1⟩ ∨
    n = ⟨1, -79-134*k, 0, 0, 112+188*k, 1, 0, 1⟩)
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_0 k hk n h
      rcases e with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr (Or.inl g))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_1 k hk n h
      rcases e with g | g | g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_2 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_3 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_4 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_5 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_6 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_7 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_8 k hk n h
      rcases e with g | g | g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_9 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_10 k hk n h
      rcases e with g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_11 k hk n h
      rcases e with g | g | g | g
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (g))))))))))))))))))))))
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_12 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_13 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_14 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_15 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_16 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_17 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_18 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_19 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_20 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_21 k hk n h
      exact e.elim
    · refine ⟨by simp only [cap, Int.mul_zero, Int.mul_one]; omega, ?_⟩
      intro n h
      have e := I5_8_154_22 k hk n h
      exact e.elim
  · have e : inside (154+256*k) 1 0 1 = ⟨1, -153-256*k, 0, 1, -1, 0, 0, 1⟩ := by
      simp only [inside, N.mk.injEq, Int.mul_zero, Int.mul_one]
      grind -ring
    exact Or.inl e

end NeutralFour
