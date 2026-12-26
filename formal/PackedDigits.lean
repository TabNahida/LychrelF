import RunCertificate

/-!
A kernel-reducible radix conversion for many digits at a time. The
binary representation has one u-bit slot per digit, least significant
slot first. Each pass combines adjacent slots without rounding.
-/
namespace PackedDigits
open RunCertificate

def tile (u a : Nat) : Nat → Nat
  | 0 => a
  | d+1 =>
    let v := tile u a d
    v + (v <<< (u * 2^d))

def join (back : Bool) (b x y : Nat) : Nat :=
  if back then y + b*x else x + b*y

def lo (u d x : Nat) := x &&& tile (2*u) (2^u-1) d

def hi (u d x : Nat) := (x - lo u d x) >>> u

def pairs (back : Bool) (b u d x : Nat) :=
  join back b (lo u d x) (hi u d x)

def convert (back : Bool) : (d u b x : Nat) → Nat
  | 0, _, _, x => x
  | d+1, u, b, x => convert back d (2*u) (b*b) (pairs back b u d x)

/-- With the slotwise complement added back, any carry into a slot
changes its low bit relative to the bitwise XOR. -/
def fits (u b d x : Nat) : Bool :=
  let t := tile u (b-1) d
  decide (x ≤ t) && decide (((x ^^^ (t-x) ^^^ t) &&& tile u 1 d) = 0)

variable {u b d x y : Nat}

private def size (u d : Nat) := 2^(u*2^d)

private theorem size_pos (u d : Nat) : 0 < size u d :=
  Nat.pow_pos (by decide)

private theorem sq (a d : Nat) : a^(2^(d+1)) = a^(2^d)*a^(2^d) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]

private theorem size_succ (u d : Nat) : size u (d+1) = size u d * size u d := by
  unfold size
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private theorem size_slot (u d : Nat) : size u (d+1) = size (2*u) d := by
  unfold size
  rw [Nat.pow_succ, Nat.mul_comm (2^d), Nat.mul_left_comm, Nat.mul_assoc]

private theorem size_zero (u : Nat) : size u 0 = 2^u := by simp [size]

private theorem tile_step (u a d : Nat) :
    tile u a (d+1) = tile u a d + size u d * tile u a d := by
  rw [tile, Nat.shiftLeft_eq, Nat.mul_comm, size]

private theorem concat_lt {m : Nat} (hx : x < m) (hy : y < m) : x + m*y < m*m := by
  have := Nat.mul_le_mul_left m hy
  rw [Nat.mul_succ] at this
  omega

private theorem tile_lt (d : Nat) (h : x < 2^u) : tile u x d < size u d := by
  induction d with
  | zero => simpa [tile,size]
  | succ d ih =>
    rw [tile_step, size_succ]
    exact concat_lt ih ih

private theorem halve {m : Nat} (hm : 0 < m) (hx : x < m*m) : x / m < m :=
  (Nat.div_lt_iff_lt_mul hm).mpr hx

private theorem and_concat (u d : Nat) (a : Nat) (ha : a < size u d) (v : Nat) :
    (x + size u d * y) &&& (a + size u d * v) =
    (x % size u d &&& a) + size u d * ((x / size u d + y) &&& v) := by
  rw [← Nat.mod_add_div ((x + _ * _) &&& _) (size u d)]
  rw [show size u d = 2^(u*2^d) from rfl,Nat.and_mod_two_pow,Nat.and_div_two_pow]
  have pos := size_pos u d
  unfold size at *
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ pos, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt ha, Nat.zero_add]


private theorem slot_lt (u : Nat) : 2^u - 1 < 2^(2*u) := by
  have h : 0 < 2^u := Nat.pow_pos (by decide)
  rw [Nat.two_mul, Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ h)

private theorem lo_concat (hx : x < size (2*u) d) (y : Nat) :
    lo u (d+1) (x + size (2*u) d * y) = lo u d x + size (2*u) d * lo u d y := by
  unfold lo
  rw [tile_step, and_concat _ _ _ (tile_lt _ (slot_lt u)),
      Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, Nat.zero_add]

private def Exact (u d x : Nat) := x = lo u d x + 2^u * hi u d x

private theorem split_hi (hx : x < size (2*u) d) (a : Exact u d x) (e : Exact u d y) :
    hi u (d+1) (x + size (2*u) d*y) = hi u d x + size (2*u) d * hi u d y ∧
    Exact u (d+1) (x + size (2*u) d*y) := by
  have h : x + size (2*u) d*y = lo u (d+1) (x + size (2*u) d*y) +
      2^u * (hi u d x + size (2*u) d * hi u d y) := by
    rw [lo_concat hx]
    unfold Exact at *
    grind
  have t : hi u (d+1) (x + size (2*u) d*y) = hi u d x + size (2*u) d * hi u d y := by
    rw [hi, Nat.shiftRight_eq_div_pow, Nat.sub_eq_of_eq_add' h,
        Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  exact ⟨t,by unfold Exact; rw [t]; exact h⟩

private theorem exact_slots (d x : Nat) (hx : x < size (2*u) d) : Exact u d x := by
  induction d generalizing x with
  | zero =>
    unfold Exact
    have e : lo u 0 x = x % 2^u := by
      rw [lo,tile,Nat.and_two_pow_sub_one_eq_mod]
    rw [hi, e, Nat.shiftRight_eq_div_pow, Nat.sub_eq_of_eq_add' (Nat.mod_add_div x (2^u)).symm,
        Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),Nat.mod_add_div]
  | succ d ih =>
    rw [size_succ] at hx
    have h := Nat.mod_lt x (size_pos (2*u) d)
    have t := split_hi h (ih _ h) (ih _ (halve (size_pos _ _) hx))
    rw [Nat.mod_add_div] at t
    exact t.2


private theorem pairs_split (r : Bool) (b : Nat)
    (hx : x < size (2*u) d) (hy : y < size (2*u) d) :
    pairs r b u (d+1) (x + size (2*u) d * y) =
      pairs r b u d x + size (2*u) d * pairs r b u d y := by
  have e := (split_hi hx (exact_slots _ _ hx) (exact_slots _ _ hy)).1
  unfold pairs
  rw [lo_concat hx, e]
  cases r <;> simp only [join, Bool.false_eq_true, ite_false, ite_true] <;> grind

private theorem pairs_zero (r : Bool) (b u x : Nat) :
    pairs r b u 0 x = join r b (x % 2^u) (x / 2^u) := by
  have e : lo u 0 x = x % 2^u := by
    rw [lo,tile,Nat.and_two_pow_sub_one_eq_mod]
  rw [pairs, hi, e, Nat.shiftRight_eq_div_pow, Nat.sub_eq_of_eq_add' (Nat.mod_add_div x (2^u)).symm,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

private theorem pairs_lt (r : Bool) (h : b ≤ 2^u) (d x : Nat)
    (hx : x < size (2*u) d) : pairs r b u d x < size (2*u) d := by
  induction d generalizing x with
  | zero =>
    rw [size_zero, Nat.two_mul, Nat.pow_add] at hx ⊢
    have p : 0 < 2^u := Nat.pow_pos (by decide)
    have a := Nat.mod_lt x p
    have e := halve p hx
    rw [pairs_zero]
    cases r
    · exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) (concat_lt a e)
    · exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) (concat_lt e a)
  | succ d ih =>
    rw [size_succ] at hx ⊢
    have p := size_pos (2*u) d
    have a := Nat.mod_lt x p
    have e := halve p hx
    have eq := pairs_split r b a e
    rw [Nat.mod_add_div] at eq
    rw [eq]
    exact concat_lt (ih _ a) (ih _ e)

private theorem convert_split (r : Bool) (h : b ≤ 2^u)
    (hx : x < size u d) (hy : y < size u d) :
    convert r (d+1) u b (x + size u d*y) =
    join r (b^(2^d)) (convert r d u b x) (convert r d u b y) := by
  induction d generalizing u b x y with
  | zero =>
    rw [size_zero] at hx ⊢
    simp only [convert, pairs_zero]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx,
        Nat.zero_add, Nat.pow_zero, Nat.pow_one]
  | succ d ih =>
    have h' : b*b ≤ 2^(2*u) := by
      rw [Nat.two_mul,Nat.pow_add]
      exact Nat.mul_le_mul h h
    rw [size_slot] at hx hy ⊢
    rw [convert, pairs_split r b hx hy, ih h' (pairs_lt r h d x hx) (pairs_lt r h d y hy),
        convert,convert,sq, Nat.mul_pow]


private def clear (u d x y t : Nat) : Prop :=
  ((x ^^^ y ^^^ t) &&& tile u 1 d) = 0

private theorem odd_tile (hu : 0 < u) (d : Nat) : tile u 1 d % 2 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : 2 ∣ size u d := by
      have : 1 ≤ u*2^d := Nat.mul_pos hu (Nat.pow_pos (by decide))
      simpa [size] using Nat.pow_dvd_pow 2 this
    rw [tile_step,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h (Nat.dvd_mul_right _ _)), ih]

private theorem parity {t : Nat} (hu : 0 < u) (ok : clear u d x y t) :
    (x + y) % 2 = t % 2 := by
  unfold clear at ok
  have e := congrArg (fun v : Nat => v.testBit 0) ok
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor] at e
  simp only [Nat.testBit_zero,odd_tile hu d] at e
  by_cases a : x % 2 = 1 <;> by_cases c : y % 2 = 1 <;> by_cases h : t % 2 = 1 <;>
    simp [a,c,h] at e <;> omega

private theorem clear_split {t : Nat} (hu : 0 < u)
    (ok : clear u (d+1) x y t) :
    clear u d (x%size u d) (y%size u d) (t%size u d) ∧
    clear u d (x/size u d) (y/size u d) (t/size u d) := by
  have l := tile_lt d (Nat.one_lt_two_pow (Nat.ne_of_gt hu))
  unfold clear at *
  rw [tile_step] at ok
  have a := congrArg (· % size u d) ok
  have c := congrArg (· / size u d) ok
  have p := size_pos u d
  unfold size at *
  simp only [Nat.and_mod_two_pow, Nat.xor_mod_two_pow, Nat.add_mul_mod_self_left,
             Nat.mod_eq_of_lt l, Nat.zero_mod] at a
  simp only [Nat.and_div_two_pow, Nat.xor_div_two_pow, Nat.add_mul_div_left _ _ p,
             Nat.div_eq_of_lt l, Nat.zero_div, Nat.zero_add] at c
  exact ⟨a,c⟩


private theorem both_halves {t m : Nat} (hm : 0 < m)
    (eq : x+y = t) (even : (x/m+y/m)%2 = (t/m)%2) :
    x%m+y%m = t%m ∧ x/m+y/m = t/m := by
  have e : t = (x%m+y%m) + m*(x/m+y/m) := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div x m
    have := Nat.mod_add_div y m
    omega
  have d : t/m = (x%m+y%m)/m+(x/m+y/m) := by
    rw [e,Nat.add_mul_div_left _ _ hm]
  have h : (x%m+y%m)/m < 2 :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by
      have := Nat.mod_lt x hm
      have := Nat.mod_lt y hm
      omega)
  have same (a b c : Nat) (he : a%2 = b%2) (hh : b = c+a) (hc : c < 2) : a = b := by omega
  have a := same _ _ _ even d h
  rw [a] at e
  have := Nat.mod_add_div t m
  omega

private theorem correctness (hu : 0 < u) (hb : 1 < b) (le : b ≤ 2^u)
    (eq : x+y = tile u (b-1) d)
    (ok : clear u d x y (tile u (b-1) d)) :
    convert false d u b x < b^(2^d) ∧
    splitReverse b d (convert false d u b x) = convert true d u b x := by
  induction d generalizing x y with
  | zero =>
    simp only [tile] at eq
    simp only [convert,Nat.pow_zero,Nat.pow_one,splitReverse,and_true]
    omega
  | succ d ih =>
    have a := tile_lt (u:=u) d (show b-1 < 2^u by omega)
    have p := size_pos u d
    have l := Nat.mod_lt x p
    have r := halve p (show x < size u d*size u d by
      rw [tile_step] at eq
      have := concat_lt a a
      omega)
    obtain ⟨loC,hiC⟩ := clear_split hu ok
    obtain ⟨loE,hiE⟩ := both_halves p eq (parity hu hiC)
    rw [tile_step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a] at loE loC
    rw [tile_step, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt a, Nat.zero_add] at hiE hiC
    obtain ⟨lb,lr⟩ := ih loE loC
    obtain ⟨rb,rr⟩ := ih hiE hiC
    have fs := convert_split false le l r
    have rs := convert_split true le l r
    rw [Nat.mod_add_div] at fs rs
    rw [fs, rs]
    simp only [join, Bool.false_eq_true, ite_false, ite_true]
    refine ⟨by rw [sq]; exact concat_lt lb rb, ?_⟩
    rw [splitReverse, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lb,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt lb, Nat.zero_add, lr, rr,
        Nat.mul_comm, Nat.add_comm]

theorem convert_correct (hb : 1 < b) (le : b ≤ 2^u) (ok : fits u b d x = true) :
    convert false d u b x < b^(2^d) ∧
    splitReverse b d (convert false d u b x) = convert true d u b x := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.pow_zero] at le; omega)
  exact correctness hu hb le (Nat.add_sub_of_le ok.1) ok.2


#print axioms PackedDigits.convert_correct


end PackedDigits
