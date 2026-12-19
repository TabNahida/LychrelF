import EndpointGrowth

/-!
A family of two-pair length bounds parametrized by the gap from a
power of two. All times and credits in the amortized bound are doubled
to allow a saving of a half step per overflow.
-/

namespace DyadicGrowth
open Coded EndpointGrowth

variable {b t g i j m k : Nat} {x y z w : Ends}

def power (i j : Nat) := 2^(i+j+2)
def rate (i j m : Nat) := 2*(i+j+2)-m

/-- For a base in this interval, the distance from the next power
of two is between 2^j + 2^m and 2^(j+1) - 1 inclusive. -/
def Interval (b i j m : Nat) : Prop :=
  0 < m ∧ m ≤ 2*i ∧ power i j < b+2*2^j ∧ b+2^j+2^m ≤ power i j

theorem factor (i j : Nat) : power i j = 2^i*(2^j*4) := by
  unfold power
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]

theorem Interval.size (a : Interval b i j m) :
    2^m < 2^j ∧ 2*2^j < b ∧ b < power i j := by
  have h := Nat.mul_le_mul_right (2^j*4) (show 1 ≤ 2^i from Nat.two_pow_pos _)
  rw [← factor] at h
  have := Nat.two_pow_pos m
  unfold Interval at a
  omega

/-- The full binary prefix is forced by the gap length and width. -/
theorem prefix_forced (hs : 0 < x.s) (sm : x.s < 2^i) (h : Gap b x z t)
    (lo : power i j < z.s+2*2^j) (hi : z.s+1+2^j < power i j) :
    power i j = (x.s+1)*2^t ∧ 4*2^j ≤ 2^t := by
  have hr := h.range
  have pos := Nat.two_pow_pos t
  have bound : 2^t ≤ power i j := by
    have := Nat.mul_le_mul_right (2^t) hs
    omega
  have le : t ≤ i+j+2 := (Nat.pow_le_pow_iff_right (by decide)).mp bound
  have wide : 4*2^j ≤ 2^t := by
    apply Nat.le_of_not_lt
    intro bad
    have lt : 2^t < 2^(j+2) := by rw [Nat.pow_add]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
    have cut := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ j+1 by omega)
    rw [Nat.pow_succ] at cut
    have smallbound := Nat.mul_le_mul_right (2^t) (show x.s+1 ≤ 2^i by omega)
    have bigbound := Nat.mul_le_mul_left (2^i) cut
    have half : power i j = 2*(2^i*(2^j*2)) := by rw [factor]; grind
    have := Nat.mul_le_mul_right (2^j*2) (show 1 ≤ 2^i from Nat.two_pow_pos _)
    omega
  have fact : power i j = 2^(i+j+2-t)*2^t := by
    unfold power
    rw [← Nat.pow_add, Nat.sub_add_cancel le]
  have lb : x.s < 2^(i+j+2-t) := Nat.lt_of_mul_lt_mul_right (a := 2^t) (by omega)
  have ub : 2^(i+j+2-t) < x.s+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    rw [Nat.add_mul]
    have sub := hr.2
    rw [Nat.add_mul] at sub
    omega
  exact ⟨by rw [fact, show 2^(i+j+2-t) = x.s+1 by omega], wide⟩

/-- Two successive resets cannot both be small. -/
theorem reset (a : Interval b i j m) (hs : 0 < x.s) (sm : x.s < 2^i)
    (hq : x.q < b+x.s) (h : Gap b x z t) (jump : Jump b z w) : 2^m ≤ w.s := by
  apply Nat.le_of_not_lt
  intro bad
  have size := a.size
  have lo : power i j < z.s+2*2^j := by unfold Interval Jump at *; omega
  have hi : z.s+1+2^j < power i j := by unfold Interval Jump at *; omega
  obtain ⟨eq,wide⟩ := prefix_forced hs sm h lo hi
  by_cases fixed : x.q+1 = b
  · rcases h.middle fixed with simple | ⟨k,half⟩
    · omega
    · have lt : 2^j < 2^k := by omega
      have gt : 2^k < 2^(j+1) := by rw [Nat.pow_succ]; omega
      rw [Nat.pow_lt_pow_iff_right (by decide)] at lt gt
      omega
  cases h with
  | done => simp at wide; have := Nat.two_pow_pos j; omega
  | @step x y z t first rest =>
    have pos := Nat.two_pow_pos t
    unfold Quiet at first
    rw [Nat.pow_succ] at eq wide
    by_cases ordinary : y.s = 2*x.s
    · have hi' := rest.range.2
      rw [ordinary] at hi'
      have rel : (x.s+1)*(2^t*2) = (2*x.s+1)*2^t + 2^t := by grind
      omega
    · have yy : y.s = 2*x.s+1 := by omega
      have yq : y.q < y.s := by omega
      have rel : (x.s+1)*(2^t*2) = y.s*2^t + 2^t := by grind
      have := rest.low yq
      omega

/-- Credits after doubling all lengths. -/
def credit (m s : Nat) :=
  if 2*2^m ≤ s then m+2 else if 2^m ≤ s then m else 0

theorem gap_length (a : Interval b i j m) (h : Gap b x z t) (jump : Jump b z w)
    (start : 2^k ≤ x.s) :
    t+1+k ≤ i+j+2+(if 2*2^m ≤ w.s then 1 else 0) := by
  have size := a.size
  split
  · apply h.time _ start
    rw [Nat.pow_succ]
    change z.s < power i j * 2
    unfold Jump at jump
    omega
  · rw [Nat.add_zero]
    apply h.time _ start
    change z.s < power i j
    unfold Jump Interval at *
    omega

theorem amortized (a : Interval b i j m) (hs : 0 < x.s) (hq : x.q < b+x.s)
    (h : Gap b x z t) (jump : Jump b z w) :
    2*(t+1)+credit m x.s ≤ rate i j m+credit m w.s := by
  have lim := a.2.1
  unfold rate
  by_cases huge : 2*2^m ≤ x.s
  · have h2 : 2^(m+1) ≤ x.s := by rw [Nat.pow_succ]; omega
    have := gap_length a h jump h2
    unfold credit
    split at this <;> (repeat' split) <;> omega
  by_cases high : 2^m ≤ x.s
  · have := gap_length (k := m) a h jump high
    unfold credit
    split at this <;> (repeat' split) <;> omega
  by_cases middle : 2^i ≤ x.s
  · have := gap_length (k := i) a h jump middle
    unfold credit
    split at this <;> (repeat' split) <;> omega
  have big := reset a hs (by omega) hq h jump
  have := gap_length (k := 0) a h jump (by simp; omega)
  unfold credit
  split at this <;> (repeat' split) <;> omega

theorem aligned (a : Interval b i j m) (h : Walk b x t g)
    (hs : 0 < x.s) (hq : x.q < b+x.s) :
    2*t+credit m x.s ≤ rate i j m*g + 2*(i+j+2) := by
  induction h with
  | @stop x z t gap last =>
    have final : z.s < 2^(i+j+2+1) := by
      rw [Nat.pow_succ]
      change z.s < power i j * 2
      have := a.size
      omega
    by_cases huge : 2*2^m ≤ x.s
    · have h2 : 2^(m+1) ≤ x.s := by rw [Nat.pow_succ]; omega
      have := gap.time final h2
      unfold credit
      (repeat' split) <;> omega
    by_cases high : 2^m ≤ x.s
    · have := gap.time final high
      unfold credit
      (repeat' split) <;> omega
    · have := gap.time (k := 0) final (by simp; omega)
      unfold credit
      (repeat' split) <;> omega
  | more gap jump _ ih =>
    have := amortized a hs hq gap jump
    have rest := ih jump.1 jump.2.2.1
    rw [Nat.mul_succ]
    omega

theorem finite_walk (a : Interval b i j m) (h : Walk b x t g) (hs : 0 < x.s) :
    2*t ≤ rate i j m*g + (2*(i+j+2)+m) := by
  cases h with
  | stop gap last =>
    have final : _ < 2^(i+j+2+1) := Nat.lt_of_lt_of_le last (by
      rw [Nat.pow_succ]
      change 2*b ≤ power i j * 2
      have := a.size
      omega)
    have := gap.time (k := 0) final (by simp; omega)
    omega
  | more gap jump rest =>
    have := gap_length (k := 0) a gap jump (by simp; omega)
    have tail := aligned a rest jump.1 jump.2.2.1
    rw [Nat.mul_succ]
    have lim : rate i j m+m = 2*(i+j+2) := by
      have := a.2.1
      unfold rate
      omega
    unfold credit at tail
    split at this <;> (repeat' split at tail) <;> omega

/-- Direct bound on actual integer iteration once two pairs are visible. -/
theorem length_growth (hb : 1 < b) (a : Interval b i j m) (n t : Nat)
    (length : 4 ≤ (digits hb n).length) :
    2*t ≤ rate i j m*((digits hb (iterate hb n t)).length - (digits hb n).length)
          + (2*(i+j+2)+m) := by
  obtain ⟨same,pos⟩ := standard_form hb n
  have hn : 0 < n := by
    by_cases h : n=0
    · simp [h,digits] at length
    · omega
  obtain ⟨p,hp⟩ := panel_of_word _ (pos hn) (by simpa using length)
  have hv : value p.word = n := by rw [hp,value,List.reverse_reverse,same]
  obtain ⟨u,trace,len⟩ := p.walk hb t
  have bound := finite_walk a trace p.valid.1
  rw [hv,hp,List.length_reverse] at len
  rw [len,Nat.add_sub_cancel_left]
  exact bound

/-- The previous band and both of its finite-time constants are recovered. -/
theorem prior_band {r : Nat} (a : Band b r) :
    Interval b r (2*r+1) (2*r) ∧ rate r (2*r+1) (2*r) = 2*(2*r+3) ∧
    2*(r+(2*r+1)+2)+2*r = 2*(4*r+3) := by
  have eq : power r (2*r+1) = top r := by
    unfold power top
    rw [show r+(2*r+1)+2 = 3*r+3 by omega]
  unfold Interval rate
  rw [eq,Nat.pow_succ]
  unfold Band square at a
  omega

/-- Every interval in the stated dyadic covering admits at least
a half step of improvement over the one-pair rate. -/
theorem half_step {D : Nat} (fit : j+3 ≤ D)
    (left : 2^D < b+2^(j+1)) (right : b+2^j+2 ≤ 2^D) :
    Interval b (D-j-2) j 1 ∧ rate (D-j-2) j 1 = 2*D-1 := by
  unfold Interval power rate
  rw [show D-j-2+j+2 = D by omega]
  rw [Nat.pow_succ] at left
  omega

/-- All starting points, including positive integers shorter than four digits. -/
theorem all_positive (hb : 1 < b) (a : Interval b i j m) (n t : Nat) (pos : 0 < n) :
    2*t ≤ rate i j m*(digits hb (iterate hb n t)).length
          + (2*(i+j+2)+m) + 2*(b^3-n) := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    by_cases len : 4 ≤ (digits hb n).length
    · have bound := length_growth hb a n (t+1) len
      have := Nat.mul_le_mul_left (rate i j m)
        (Nat.sub_le (digits hb (iterate hb n (t+1))).length (digits hb n).length)
      omega
    · have smalln : n < b^3 := by
        have bound := word_bound hb (digits hb n).reverse
        rw [value,List.length_reverse,List.reverse_reverse,(standard_form hb n).1] at bound
        exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega))
      have growth := increasing hb pos
      have next := ih (add hb n) (by omega)
      rw [iterate]
      omega

#print axioms DyadicGrowth.reset
#print axioms DyadicGrowth.finite_walk
#print axioms DyadicGrowth.length_growth
#print axioms DyadicGrowth.prior_band
#print axioms DyadicGrowth.half_step
#print axioms DyadicGrowth.all_positive

end DyadicGrowth
