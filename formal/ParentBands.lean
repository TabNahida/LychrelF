import CenterParents

/-! Local tests for the existence of a second decimal predecessor.
An interior band starts with two unspecified carry bits. If the first
addition gains a digit, one high digit is also unspecified. -/
namespace ParentBands
open CenterTransfer CenterParents Ordinary
set_option maxHeartbeats 2000000

variable {d n x y z k h l w : Nat}

def band : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, n, y => edges (n-2) y :: band k (n-2) (center 1 (n-2) y)

def slice (w n k y : Nat) := band k n (center w n y)

theorem smaller {v : Nat} : center w n v < 10^n :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem band_eq (cap : n ≤ 2^d) (len : 2*k ≤ n)
    (hx : x < 10^n) (hy : y < 10^n) (eq : key 10 d n x = key 10 d n y) :
    band k n x = band k n y := by
  induction k generalizing n x y with
  | zero => rfl
  | succ k ih =>
    obtain ⟨r,rfl⟩ : ∃ r, n=r+2 := ⟨n-2, by omega⟩
    rw [band,band,Nat.add_sub_cancel]
    have c : r ≤ 2^d := by omega
    have t := cut (w:=1) (m:=r) (x:=x) (y:=y) (f:=0) (g:=0)
      (d:=d) (by omega) (by rwa [show 1+r+1=r+2 by omega])
      (by rwa [show 1+r+1=r+2 by omega]) (by omega) (by omega)
      (by rw [show 1+r+1=r+2 by omega,eq])
    simp only [Nat.add_zero] at t
    rw [(peel cap hx).1,(peel cap hy).1,t] at eq
    have e := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_right_cancel eq)
    rw [e,ih c (by omega) smaller smaller t]

theorem slice_eq (len : 2*k ≤ n) (hx : proper (w+n+w) x) (hy : proper (w+n+w) y)
    (eq : orbit 10 x 1 = orbit 10 y 1) :
    slice w n k x = slice w n k y := by
  have cap : w+n+w ≤ 2^(w+n+w) := Nat.le_of_lt Nat.lt_two_pow_self
  rw [actual cap hx,actual cap hy] at eq
  have t := cut (f:=0) (g:=0) cap hx.2 hy.2 (by omega) (by omega) (by rw [eq])
  exact band_eq (d:=w+n+w) (by omega) len smaller smaller (Nat.add_right_cancel t)

structure Align (d n x y h l : Nat) : Prop where
  cap : n ≤ 2^d
  small : x < 10^n
  fit : y < 10^n
  high : h ≤ 1
  low : l ≤ 1
  eq : key 10 d n x+l = y+h*10^n

def Column (h l u v a b : Nat) :=
  ∃ q, q ≤ 18 ∧ q+l=b+10*v ∧ q+u=a+10*h

theorem top (hx : x < 10^(n+2)) : x/10^(n+1)<10 := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.mul_comm,← Nat.pow_succ]
  exact hx

theorem partition (n y : Nat) :
    y = (y/10^(n+1)*10^n+center 1 n y)*10+y%10 := by
  unfold center
  rw [Nat.pow_succ,Nat.mul_comm (10^n),← Nat.div_div_eq_div_mul,
      Nat.mul_comm _ (10^n),Nat.div_add_mod,Nat.mul_comm,Nat.div_add_mod]

theorem sum_bound (cap : n ≤ 2^d) (small : x < 10^n) :
    key 10 d n x+1 < 2*10^n := by
  obtain ⟨a,l,e⟩ := EndpointGrowth.fixed_width (by decide : 1 < 10) n x small
  have t := EndpointGrowth.word_bound (by decide : 1 < 10) a.reverse
  rw [List.length_reverse,l] at t
  rw [key, ← e, RunCertificate.fixed_correct (by decide : 1 < 10) cap a l]
  omega

theorem step (a : Align d (n+2) x y h l) :
    ∃ u v, Column h l u v (y/10^(n+1)) (y%10) ∧
      Align d n (center 1 n x) (center 1 n y) u v := by
  obtain ⟨cap,sm,fit,high,low,eq⟩ := a
  obtain ⟨e,b⟩ := peel cap sm
  let q := edges n x
  let v := (q+l)/10
  have f : v ≤ 1 := by unfold v q; omega
  have r := congrArg (· % 10) eq
  rw [e,Nat.pow_succ 10 n,Nat.pow_succ 10 (n+1)] at r
  simp [Nat.add_mod,Nat.mul_mod] at r
  have lp : q+l = y%10+10*v := by
    have m : (q+l)%10 = y%10 := by simpa [q,Nat.add_mod,Nat.mul_mod] using r
    exact (Nat.mod_add_div (q+l) 10).symm.trans (by rw [m])
  let inner := key 10 d n (center 1 n x)
  let u := (inner+v)/10^n
  have len : n ≤ 2^d := by omega
  have ub := sum_bound (x:=center 1 n x) len smaller
  have hu : u < 2 := by
    rw [show u=(inner+v)/10^n from rfl,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    unfold inner
    omega
  have mid : q*10^n+(inner+v) = center 1 n y+(y/10^(n+1)+10*h)*10^n := by
    rw [e, Nat.mul_add, Nat.mul_one, Nat.pow_succ 10 n, ← Nat.mul_assoc,
        Nat.pow_succ 10 (n+1), Nat.pow_succ 10 n, ← Nat.mul_assoc h, ← Nat.mul_assoc h] at eq
    have de := partition n y
    rw [Nat.pow_succ 10 n] at de
    unfold inner q at ⊢
    unfold q at lp
    rw [Nat.add_mul, Nat.mul_assoc 10, Nat.pow_succ 10 n]
    omega
  have hp := Nat.pow_pos (n:=n) (by decide : 0 < 10)
  have div := congrArg (· / 10^n) mid
  rw [Nat.mul_comm q, Nat.mul_add_div hp, Nat.mul_comm _ (10^n),Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt smaller,Nat.zero_add] at div
  refine ⟨u,v,⟨q,b,lp,div⟩,len,smaller,smaller,by omega,f,?_⟩
  change q+u=_ at div
  rw [← div,Nat.add_mul] at mid
  change inner+v = _
  omega

theorem trim (a : Align d (w+n+w) x y h l) :
    ∃ z u v, Align d n z (center w n y) u v := by
  induction w generalizing x y h l with
  | zero =>
    simp only [Nat.zero_add,Nat.add_zero] at a
    exact ⟨x,h,l,by simpa only [center,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt a.fit] using a⟩
  | succ w ih =>
    rw [show w+1+n+(w+1) = (w+n+w)+2 by omega] at a
    obtain ⟨_,_,_,e⟩ := step a
    simpa only [shrink] using ih e

def bits : List (Nat × Nat) := [(0,0),(0,1),(1,0),(1,1)]

theorem allowed (a : h ≤ 1) (b : l ≤ 1) : (h,l) ∈ bits := by
  simp [bits]
  omega

/-- Follow a band at equal width with no condition at its inner edge. -/
def evenBand (h l : Nat) : List Nat → Bool
  | [] => true
  | q::qs => bits.any fun (u,v) =>
    let s := (q+10*(h+v)-u-l)/2
    decide (2*s+u+l=q+10*(h+v) ∧ s ≤ 18 ∧
            10*h ≤ s+u ∧ s+u < 10*h+10 ∧ 10*v ≤ s+l ∧ s+l < 10*v+10) &&
      evenBand u v qs

theorem even_ok (len : 2*k ≤ n) (a : Align d n x y h l) :
    evenBand h l (band k n y) = true := by
  induction k generalizing n x y h l with
  | zero => rfl
  | succ k ih =>
    obtain ⟨r,rfl⟩ : ∃ r, n=r+2 := ⟨n-2,by omega⟩
    obtain ⟨u,v,⟨s,b,c,e⟩,f⟩ := step a
    rw [band,Nat.add_sub_cancel,evenBand]
    refine List.any_eq_true.mpr ⟨(u,v),allowed f.high f.low,?_⟩
    dsimp only
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨?_,ih (by omega) f⟩
    have := top a.fit
    have := Nat.zero_le (y/10^(r+1))
    dsimp only [edges]
    omega

/-- At the last pair, the shorter predecessor has a single digit left. -/
def oddBand (h l i : Nat) : List Nat → Bool
  | [] => false
  | [q] => decide (i ≤ q ∧ q-i < 10 ∧ l ≤ q-i+10*h ∧
      q-i+10*h-l ≤ 18 ∧ (q-i+10*h-l)%2=0)
  | q::r::qs => bits.any fun (u,v) =>
    let s := q-i+10*v-l
    decide (i ≤ q ∧ q-i < 10 ∧ l ≤ q-i+10*v ∧ s ≤ 18 ∧ 10*h ≤ s+u ∧ s+u < 10*h+10) &&
      oddBand u v (s+u-10*h) (r::qs)

/-- Relative to the shorter input, i is the extra output digit at the high end. -/
theorem odd_head (fit : y < 10^(n+1)) (i k : Nat) :
    band (k+1) (n+2) (i*10^(n+1)+y) =
      (i+y%10) :: band k n (y/10) := by
  have a : y/10 < 10^n := by rw [Nat.pow_succ] at fit; omega
  rw [band,Nat.add_sub_cancel,edges,Nat.mul_comm i,Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt fit,Nat.add_zero,center,Nat.pow_one,Nat.pow_succ 10 n,
      Nat.mul_right_comm _ 10 i,Nat.mul_comm _ 10,Nat.mul_add_mod,Nat.mul_add_div (by decide),
      Nat.mul_add_mod,Nat.mod_eq_of_lt a]

theorem odd_ok (a : Align d (2*k+1) x y h l) (i : Nat) :
    oddBand h l i (band (k+1) (2*k+2) (i*10^(2*k+1)+y)) = true := by
  induction k generalizing x y h l i with
  | zero =>
    rw [odd_head a.fit,band,oddBand,decide_eq_true_eq,Nat.mod_eq_of_lt a.fit]
    have e := a.eq
    rw [singleKey _ a.small] at e
    have := a.small
    have := a.fit
    omega
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega] at a
    obtain ⟨u,v,⟨s,b,c,e⟩,f⟩ := step a
    have p := ih f (y/10^(2*k+1+1))
    have t : y/10^(2*k+1+1)*10^(2*k+1)+center 1 (2*k+1) y = y/10 := by
      rw [center,Nat.pow_succ 10 (2*k+1),Nat.mul_comm (10^(2*k+1)),
          ← Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.div_add_mod]
    rw [t] at p
    rw [show 2*(k+1) = (2*k+2) by omega,odd_head a.fit,band,oddBand]
    have sel : i+y%10-i+10*v-l = s := by omega
    have lift : s+u-10*h = y/10^(2*k+1+1) := by rw [e,Nat.add_sub_cancel]
    have := top a.fit
    refine List.any_eq_true.mpr ⟨(u,v),allowed f.high f.low,?_⟩
    dsimp only
    rw [sel,lift,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,by rw [band] at p; exact p⟩

def equalOK (qs : List Nat) := bits.any fun (h,l) => evenBand h l qs

def shortOK (qs : List Nat) := bits.any fun (h,l) =>
  (List.range 10).any fun i => oddBand h l i qs

theorem equal_check (lim : 2*k ≤ n) (hx : proper (w+n+w) x)
    (hy : proper (w+n+w) y) (step : orbit 10 x 1 = y) :
    equalOK (slice w n k y) = true := by
  have len : w+n+w ≤ 2^(w+n+w) := Nat.le_of_lt Nat.lt_two_pow_self
  rw [actual len hx] at step
  have a : Align (w+n+w) (w+n+w) x y 0 0 :=
    ⟨len,hx.2,hy.2,by decide,by decide,by simpa using step⟩
  obtain ⟨_,_,_,z⟩ := trim a
  exact List.any_eq_true.mpr ⟨_,allowed z.high z.low,even_ok lim z⟩

theorem padded (y w n : Nat) :
    center w n (y%10^(w+n+w)) = center w (n+1) y%10^n := by
  unfold center
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (show n ≤ n+1 by omega)),
      ← Nat.mod_mul_right_div_self, ← Nat.pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (by omega)),Nat.pow_add,
      Nat.mod_mul_right_div_self]

theorem short_check (hx : proper (w+(2*k+1)+w) x)
    (hy : y < 2*10^(w+(2*k+1)+w)) (step : orbit 10 x 1 = y) :
    shortOK (slice w (2*k+2) (k+1) y) = true := by
  let n := w+(2*k+1)+w
  have len : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
  rw [actual len hx] at step
  have h : y/10^n < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hy
  have a : Align n n x (y%10^n) (y/10^n) 0 :=
    ⟨len,hx.2,Nat.mod_lt _ (Nat.pow_pos (by decide)),by omega,by decide,
       by rw [step,Nat.add_zero,Nat.mul_comm,Nat.mod_add_div]⟩
  obtain ⟨_,_,_,z⟩ := trim (n:=2*k+1) (w:=w) a
  rw [padded] at z
  let v := center w (2*k+2) y
  have lt := top (x:=v) (n:=2*k) smaller
  have r := odd_ok z (v/10^(2*k+1))
  rw [Nat.mul_comm (v/10^(2*k+1)),Nat.div_add_mod] at r
  exact List.any_eq_true.mpr ⟨_,allowed z.high z.low,List.any_eq_true.mpr
    ⟨_,List.mem_range.mpr lt,r⟩⟩

theorem pal_check (len : 2*k ≤ n) (cap : n ≤ 2^d)
    (hx : x < 10^n) (eq : x+x = key 10 d n x) :
    (band k n x).all (fun q => decide (q%2=0)) = true := by
  induction k generalizing n x with
  | zero => rfl
  | succ k ih =>
    obtain ⟨r,rfl⟩ : ∃ r, n=r+2 := ⟨n-2,by omega⟩
    have h := diagonal cap hx eq
    rw [band,Nat.add_sub_cancel,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by unfold edges; rw [h]; omega, ih (by omega) (by omega) smaller ?_⟩
    have e := partition r x
    rw [h] at e
    rw [(peel cap hx).1,edges,h,Nat.pow_succ,Nat.mul_add,Nat.mul_one,
        ← Nat.mul_assoc,Nat.add_mul] at eq
    omega

def safe (m a k p t x : Nat) :=
  equalOK (slice a (m-2*a) k x) = false ∧
  shortOK (slice p (2*t+2) (t+1) x) = false ∧
  (band 4 m x).all (fun q => decide (q%2=0)) = false

def root (x : Nat) := 0 < x ∧ x ≠ rev 10 x ∧ ¬parented x

theorem root_of_bands {a p t : Nat} (lim : 2*(a+k) ≤ n) (size : n=p+(2*t+2)+p)
    (eight : 8 ≤ n) (ok : proper n x) (good : safe n a k p t x)
    (other : proper n y) (eq : orbit 10 y 1 = orbit 10 x 1) : root y := by
  obtain ⟨bs,br,bp⟩ := good
  have cap : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
  have e := eq
  rw [actual cap ok,actual cap other] at e
  refine ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) other.1,?_,?_⟩
  · intro pal
    have step := actual cap other
    rw [orbit,orbit,← pal] at step
    have cert := pal_check (k:=4) eight cap other.2 step
    rw [band_eq cap eight other.2 ok.2 e,bp] at cert
    contradiction
  rintro ⟨z,_,h⟩
  by_cases wide : 10^(n-1) ≤ z
  · have v : proper n z := by
      rw [orbit,orbit] at h
      have := other.2
      exact ⟨wide,by omega⟩
    have alt : n = a+(n-2*a)+a := by omega
    have oy := other
    have ox := ok
    rw [alt] at v oy ox
    have check := equal_check (k:=k) (by omega) v oy h
    rw [slice_eq (k:=k) (by omega) oy ox eq,bs] at check
    contradiction
  · have v : proper (p+(2*t+1)+p) z := by
      have g : n-1=p+(2*t+1)+p := by omega
      rw [g] at wide
      refine ⟨Nat.le_of_not_gt ?_,Nat.lt_of_not_ge wide⟩
      intro sm
      have b := small_step sm
      have low := other.1
      rw [g,show p+(2*t+1)+p = (p+(2*t+1)+p-1)+1 by omega,Nat.pow_succ] at low
      omega
    have b := small_step (Nat.lt_of_not_ge wide)
    rw [show n-1=p+(2*t+1)+p by omega,h] at b
    have check := short_check v b h
    rw [size] at other ok
    rw [slice_eq (k:=t+1) (by omega) other ok eq,br] at check
    contradiction

end ParentBands
