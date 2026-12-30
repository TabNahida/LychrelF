import SeamPacked

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

variable {a b z l c : Nat}

theorem step (n : Nat) : P (n+1)=P n*256 := Nat.pow_succ 256 n

theorem count (n : Nat) : P n=255*units n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold units
    rw [step,ih]
    omega

theorem tick (n : Nat) : units (n+1)=1+256*units n := by
  have u := count (n+1)
  rw [step,count n] at u
  omega

theorem head (x : Nat) : lane x 0=x%256 := by simp [lane,P]

theorem shift (x j : Nat) : lane x (j+1)=lane (x/256) j := by
  rw [lane,lane,step,Nat.div_div_eq_div_mul,Nat.mul_comm (P j)]

theorem drop (x : Nat) (h : j<n) : lane (x%P n) j=lane x j := by
  induction j generalizing x n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [head,head,step]
    exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [shift,shift,step,Nat.mod_mul_left_div_self]
    exact ih _ (by omega)

theorem copies (h : j<n) : lane (units n) j=1 := by
  induction j generalizing n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [head,tick]
    omega
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [shift,tick,show (1+256*units n)/256=units n by omega]
    exact ih (by omega)

theorem lane_and (a b j : Nat) :
    lane (a &&& b) j=lane a j &&& lane b j := by
  induction j generalizing a b with
  | zero =>
    rw [head,head,head]
    exact @Nat.and_mod_two_pow a b 8
  | succ j ih =>
    rw [shift,shift a,shift b,show (a &&& b)/256=a/256 &&& (b/256) from
        @Nat.and_div_two_pow a b 8]
    exact ih _ _

theorem split (x y z a b : Nat)
    (e : x%256+a*(y%256)+b*(z%256)<256) :
    (x+a*y+b*z)%256=x%256+a*(y%256)+b*(z%256) ∧
    (x+a*y+b*z)/256=x/256+a*(y/256)+b*(z/256) := by
  have h : x+a*y+b*z=x%256+a*(y%256)+b*(z%256)+256*(x/256+a*(y/256)+b*(z/256)) := by
    calc
      _ = x%256+256*(x/256)+a*(y%256+256*(y/256))+b*(z%256+256*(z/256)) := by
        rw [Nat.mod_add_div,Nat.mod_add_div,Nat.mod_add_div]
      _ = _ := by
        simp only [Nat.mul_add,Nat.mul_left_comm a 256,Nat.mul_left_comm b 256]
        omega
  rw [h]
  omega

theorem linear (h : ∀ i, i≤j → lane x i+a*lane y i+b*lane z i<256) :
    lane (x+a*y+b*z) j=lane x j+a*lane y j+b*lane z j := by
  induction j generalizing x y z with
  | zero =>
    simp only [head]
    exact (split _ _ _ _ _ (by simpa only [head] using h 0 (by omega))).1
  | succ j ih =>
    have d := h 0 (Nat.zero_le _)
    simp only [head] at d
    have e := split _ _ _ _ _ d
    rw [shift,e.2,shift x,shift y,shift z]
    apply ih
    intro i l
    simpa only [shift] using h (i+1) (by omega)

theorem weighted (h : ∀ i, i≤j → lane x i+a*lane y i<256) :
    lane (x+a*y) j=lane x j+a*lane y j := by
  simpa only [Nat.zero_mul,Nat.add_zero] using
    (linear (j:=j) (x:=x) (a:=a) (y:=y) (b:=0) (z:=0) (by simpa))

theorem short (h : a &&& (128*units n)=0) (k : j<n) : lane a j<128 := by
  have e := congrArg (fun z => lane z j) h
  rw [lane_and] at e
  have m : lane (128*units n) j=128 := by
    have v := weighted (x:=0) (y:=units n) (j:=j) (a:=128) (by
      intro i l
      rw [copies (by omega)]
      simp [lane])
    rw [copies k] at v
    simpa [lane] using v
  rw [m,show lane 0 j=0 by simp [lane]] at e
  have v := @Nat.and_div_two_pow (lane a j) 128 7
  have w : lane a j<256 := Nat.mod_lt _ (by decide)
  rw [e] at v
  change 0/128=lane a j/128 &&& 1 at v
  rw [Nat.and_one_is_mod] at v
  omega

theorem bound (h : limited n m x=true) (k : j<n) : lane x j≤m := by
  simp only [limited,Bool.and_eq_true,beq_iff_eq] at h
  have e := short h.2 k
  rw [weighted (by
    intro i l
    rw [copies (by omega)]
    have := short h.1 (by omega : i<n)
    omega),copies k] at e
  omega

end DecimalSeam.Bytes
