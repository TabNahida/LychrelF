import GaugeTrace

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Test all common leading-digit strings still allowed by the outer sums.
The continuation receives the digits in the same order as trace. -/
def common : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0,_,_,f => f 0
  | n+1,a,b,f =>
    let go := fun i j =>
      top a i != top b j ||
        common n (one a i) (one b j) (fun z => f (top a i + 10*z))
    go 0 0 && go 0 1 && go 1 0 && go 1 1

theorem accepts (hx : 0<x) (hy : 0<y) (h : Same H (T x) (T y) n)
    {f : Nat → Bool} (test : common n (A x) (A y) f = true) : f (trace x n) = true := by
  induction n generalizing x y f with
  | zero => exact test
  | succ n ih =>
    have u : H (T x)=H (T y) := h 0 (Nat.succ_pos _)
    have v := h.drop
    rw [stepH hx,stepH hy] at u
    rw [trace,stepH hx]
    apply ih (pos hx) (pos hy) v (f:=fun z => f (top (A x) (upper ten x 1)+10*z))
    rw [stepA hx,stepA hy]
    simp only [common,Bool.and_eq_true] at test
    rcases Middle.bit ten (n:=x) (j:=1) with e|e <;>
      rcases Middle.bit ten (n:=y) (j:=1) with g|g <;> rw [e,g] at u ⊢
    · simpa only [u,bne_self_eq_false,Bool.false_or] using test.1.1.1
    · simpa only [u,bne_self_eq_false,Bool.false_or] using test.1.1.2
    · simpa only [u,bne_self_eq_false,Bool.false_or] using test.1.2
    · simpa only [u,bne_self_eq_false,Bool.false_or] using test.2

theorem trace_eq (h : Same H (T x) (T y) n) : trace x n = trace y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have u : H (T x)=H (T y) := h 0 (Nat.succ_pos _)
    rw [trace,trace,u,ih h.drop]

def apart (n a b : Nat) :=
  common n a b (fun w => blocked a w n || blocked b w n)

theorem conflict (hx : 0<x) (hy : 0<y) (h : Same H (T x) (T y) n)
    (test : apart n (A x) (A y) = true) : False := by
  have v := accepts hx hy h (f:=fun w => blocked (A x) w n || blocked (A y) w n) test
  rw [unblocked hx,trace_eq h,unblocked hy] at v
  contradiction

def compareAt (a b : Nat) :=
  !(a < b && b < a+10) || apart 9 a b

theorem separate : each 18 (fun i => each 18 (fun j =>
    compareAt (i+1) (j+1))) = true := by decide +kernel

theorem firstGain : apart 6 1 9 = true ∧ apart 6 1 10 = true := by decide +kernel

theorem Same.symm {f : Nat → Nat} (h : Same f x y n) : Same f y x n :=
  fun i hi => (h i hi).symm

theorem order (hx : 0<x) (hy : 0<y) (h : Same H x y 10) : A y ≤ A x := by
  by_cases lt : A x < A y
  · have v : H x=H y := h 0 (by decide)
    have near : A y < A x+10 := by
      have : L y<10 := smallL y
      change L y+H y < L x+H x+10
      omega
    have u := sumPos hx
    have w := sumPos hy
    have a : A x < 19 := qBound x 0
    have b : A y < 19 := qBound y 0
    have z := extract (extract separate (show A x-1 < 18 by omega)) (show A y-1 < 18 by omega)
    apply False.elim
    apply conflict hx hy h.drop
    simpa [compareAt,Nat.sub_add_cancel u,Nat.sub_add_cancel w,lt,near] using z
  omega

theorem leading_sum (hx : 0<x) (hy : 0<y) (h : Same H x y 10) : A x = A y :=
  Nat.le_antisymm (order hy hx h.symm) (order hx hy h)

theorem leading_last (hx : 0<x) (hy : 0<y) (h : Same H x y 10) : L x = L y := by
  have e : H x = H y := h 0 (by decide)
  have z : L x+H x=L y+H y := leading_sum hx hy h
  omega

theorem gain_order (hx : 0<x) (hy : 0<y) (h : Same H x y 7) : G y ≤ G x := by
  have s : H x = H y := h 0 (by decide)
  have t : H (T x) = H (T y) := h 1 (by decide)
  have u : G x < 2 := hiBound _ _
  have v : G y < 2 := hiBound _ _
  by_cases le : G y ≤ G x
  · exact le
  have a : upper ten x 0 = 0 := by change G x=0; omega
  have b : upper ten y 0 = 1 := by change G y=1; omega
  have e : H (T x)=1 := t.trans ((Middle.grows ten y hy).2 b)
  have m := Guard.Budget.col x 0 hx
  have r := (highEq y 0 hy).1
  rw [a] at m
  rw [b] at r
  change A x + _ = 10*0 + H (T x) at m
  change 1 = (A y+upper ten y 1)/10 at r
  have w := hiBound y 1
  have z := sumPos hx
  have ax : A x=1 := by omega
  have ax' : L x+H x = 1 := ax
  have ay : A y = L y+H y := rfl
  have l := smallL y
  have bound : A y=9 ∨ A y=10 := by omega
  apply False.elim
  apply conflict hx hy h.drop
  rw [ax]
  rcases bound with q|q
  · exact q.symm ▸ firstGain.1
  · exact q.symm ▸ firstGain.2

theorem leading_gain (hx : 0<x) (hy : 0<y) (h : Same H x y 7) : G x = G y :=
  Nat.le_antisymm (gain_order hy hx h.symm) (gain_order hx hy h)

end DecimalRead
