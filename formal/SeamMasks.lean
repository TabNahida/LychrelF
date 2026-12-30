import SeamLane

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

set_option exponentiation.threshold 1048576

variable {a b s : Nat}
def capacity : Nat := 131072

theorem both (a b i : Nat) : lane (a ||| b) i = lane a i ||| lane b i := by
  induction i generalizing a b with
  | zero =>
    rw [head,head,head]
    exact @Nat.or_mod_two_pow a b 8
  | succ i ih =>
    rw [shift,shift a,shift b,show (a ||| b)/256=a/256 ||| (b/256) from
        @Nat.or_div_two_pow a b 8]
    exact ih _ _

theorem full (h : j<n) : lane (P n-1) j=255 := by
  induction j generalizing n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have z : 0<P n := Nat.pow_pos (by decide)
    rw [head,step]
    omega
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have z : 0<P n := Nat.pow_pos (by decide)
    rw [shift,step,show (P n*256-1)/256=P n-1 by omega]
    exact ih (by omega)

theorem mask (x i : Nat) : lane x i &&& 255=lane x i := by
  have e := @Nat.and_two_pow_sub_one_eq_mod (lane x i) 8
  rw [Nat.mod_eq_of_lt (show lane x i<2^8 from Nat.mod_lt _ (by decide))] at e
  exact e

theorem slide (x s j : Nat) : lane (x/P s) j=lane x (s+j) := by
  simp only [lane,P,Nat.div_div_eq_div_mul,Nat.pow_add]

theorem up (x s j : Nat) : lane (x*P s) (s+j)=lane x j := by
  rw [←slide,Nat.mul_div_cancel x (by exact Nat.pow_pos (by decide))]

theorem below (x : Nat) (e : j<s) : lane (x*P s) j=0 := by
  rw [←drop _ e,Nat.mul_mod_left]
  simp [lane]

def stripe (s : Nat) := (P capacity-1)/(P s+1)

def validMask (s : Nat) :=
  let m := stripe s
  (m ||| (m*P s)) == P capacity-1 && (m &&& (m*P s)) == 0

theorem stripe_ok (e : k<17) : validMask (2^k)=true := by
  have h : (List.range 17).all (fun k => validMask (2^k))=true := by decide +kernel
  exact List.all_eq_true.mp h k (List.mem_range.mpr e)

theorem color (h : validMask s=true) (e : j<capacity) :
    (lane (stripe s*P s) j=0 → lane (stripe s) j=255) ∧
    (lane (stripe s*P s) j=255 → lane (stripe s) j=0) := by
  simp only [validMask,Bool.and_eq_true,beq_iff_eq] at h
  have x := congrArg (fun t => lane t j) h.1
  have y := congrArg (fun t => lane t j) h.2
  rw [both,full e] at x
  rw [lane_and,show lane 0 j=0 by simp [lane]] at y
  constructor
  · intro b
    simpa only [b,Nat.or_zero] using x
  · intro b
    simpa only [b,mask] using y

theorem light (h : validMask s=true) (e : j<s) (m : s*2∣a) (u : a+j<capacity) :
    lane (stripe s) (a+j)=255 := by
  obtain ⟨r,rfl⟩ := m
  induction r with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add] at u ⊢
    exact (color h u).1 (below _ e)
  | succ r ih =>
    rw [Nat.mul_succ] at u ⊢
    apply (color h u).1
    rw [show s*2*r+s*2+j=s+(s+(s*2*r+j)) by omega,up]
    apply (color h (by omega)).2
    rw [up]
    exact ih (by omega)

theorem dark (h : validMask s=true) (e : j<s) (m : s*2∣a) (u : s+(a+j)<capacity) :
    lane (stripe s) (s+(a+j))=0 := by
  apply (color h u).2
  rw [up,light h e m (by omega)]

end DecimalSeam.Bytes
