import SeamMasks

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

variable {a s : Nat}

/-- Swap each pair of neighbouring s-byte intervals, performing
all swaps of the same size in one arithmetic operation. -/
def swap (x s : Nat) := ((x &&& stripe s)*P s) ||| (x/P s &&& stripe s)

theorem left_swap (h : validMask s=true) (e : j<s) (m : s*2∣a)
    (u : a+j<capacity) (x : Nat) :
    lane (swap x s) (a+j)=lane x (a+s+j) := by
  have z : lane ((x &&& stripe s)*P s) (a+j)=0 := by
    obtain ⟨r,rfl⟩ := m
    cases r with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add]
      exact below _ e
    | succ r =>
      rw [Nat.mul_succ] at u ⊢
      rw [show s*2*r+s*2+j=s+(s+(s*2*r+j)) by omega,up,lane_and,
        dark h e (Nat.dvd_mul_right _ _) (by omega),Nat.and_zero]
  rw [swap,both,z,Nat.zero_or,lane_and,light h e m u,mask,slide]
  rw [show s+(a+j)=a+s+j by omega]

theorem right_swap (h : validMask s=true) (e : j<s) (m : s*2∣a)
    (u : a+s+j<capacity) (x : Nat) :
    lane (swap x s) (a+s+j)=lane x (a+j) := by
  rw [swap,both,show a+s+j=s+(a+j) by omega,up,lane_and,light h e m (by omega),
    mask,lane_and,dark h e m (by omega),Nat.and_zero,Nat.or_zero]

def reflect (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => swap (reflect x k) (2^k)

theorem local_reflection (x : Nat) (w : k≤17) (h : j<2^k) (m : 2^k∣a)
    (u : a+2^k≤capacity) :
    lane (reflect x k) (a+j)=lane x (a+(2^k-1-j)) := by
  induction k generalizing a j with
  | zero =>
    rw [Nat.pow_zero] at h ⊢
    rw [show j=0 by omega];rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h m u ⊢
    rw [reflect]
    have p : 2^k∣a := Nat.dvd_trans (Nat.dvd_mul_right _ 2) m
    by_cases l : j<2^k
    · rw [left_swap (stripe_ok (by omega)) l m (by omega),
        ih (by omega) l (Nat.dvd_add p (Nat.dvd_refl _)) (by omega)]
      congr 1
      omega
    let b := j-2^k
    have e : b<2^k := by unfold b;omega
    have q : a+j=a+2^k+b := by unfold b;omega
    rw [q,right_swap (stripe_ok (by omega)) e m (by omega),ih (by omega) e p (by omega)]
    congr 1
    unfold b
    omega

/-- Reverse exactly n lanes. Extra bytes before truncation are immaterial. -/
def mirror (n x : Nat) := reflect (x%P n) 17/P (capacity-n)

theorem reversal (x : Nat) (e : j<n) (h : n≤capacity) :
    lane (mirror n x) j=lane x (n-1-j) := by
  have u : 2^17=capacity := by decide
  have g := local_reflection (x%P n) (k:=17) (a:=0) (j:=capacity-n+j)
    (by decide) (by omega) (Nat.dvd_zero _) (by omega)
  simp only [Nat.zero_add,u] at g
  rw [mirror,slide,g,show capacity-1-(capacity-n+j)=n-1-j by omega,drop x (by omega)]

theorem beyond (x : Nat) (e : n≤j) : lane (x%P n) j=0 := by
  have l : x%P n<P j := Nat.lt_of_lt_of_le (Nat.mod_lt _
    (show 0<P n from Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) e)
  rw [lane,Nat.div_eq_of_lt l]

end DecimalSeam.Bytes
