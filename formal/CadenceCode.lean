import CadenceRepeat

/-! A radix code with one freely chosen coefficient per radial layer. -/
namespace Cadence.Contrast
set_option maxHeartbeats 3500000

variable {g d : Nat} {R : Rhythm g} {m : Int} (z : Contrast R m d)

private theorem sameValue {a b : Int} (h : Vanish m a) (e : a=b) : Vanish m b := e ▸ h

/-- No positive multiplier below L annihilates the first row. -/
def OrderAtLeast (L : Nat) : Prop :=
  ∀ r : Nat, 0 < r → r < L → ¬ ∀ i, m ∣ (r:Int)*z.x 1 i

theorem two : z.OrderAtLeast 2 := by
  intro r pos h all
  apply z.start
  exact fun i => Vanish.of_dvd (by simpa [show r=1 by omega] using all i)

/-- A longer gap strengthens the estimate without any number theory. -/
theorem wide {i L : Nat} (h : 2*(L:Int) ≤ R.a i) : z.OrderAtLeast L := by
  intro r pos short all
  have a := z.band i
  have b := z.band (i+1)
  rw [z.first] at b
  have e := Int.mul_lt_mul_of_pos_right (show 2*(r:Int) < R.a i by omega) a.1
  have c := Int.le_of_dvd (Int.mul_pos (show 0 < (r:Int) by omega) a.1) (all i)
  rw [Int.mul_assoc] at e
  omega

/-- Low coefficient first. The variables n and j point to the remaining
coefficients and the preceding layer respectively. -/
def code (L : Nat) : Nat → Nat → Nat → Nat → Int
  | 0, _, _, _ => 0
  | k+1, n, j, i =>
    ((n%L : Nat) : Int) * z.x (j+1) i + code L k (n/L) (j+1) i

theorem periodic (L k n j i : Nat) :
    z.code L k n j (i+g) = z.code L k n j i := by
  induction k generalizing n j with
  | zero => rfl
  | succ k ih => rw [code,code,z.cycle,ih]

/-- Apply the same difference around time to all coefficients. -/
theorem reduce (L k n j i : Nat) (h : j+k+1 ≤ d) :
    Vanish m (z.code L k n (j+1) (i+1) -
      R.a i * (z.code L k n (j+1) i + z.code L k n j i)) := by
  induction k generalizing n j with
  | zero => simpa [code] using (Vanish.zero (m:=m))
  | succ k ih =>
    have v := (Vanish.of_dvd (z.advance (j+1) i (by omega))).mul ((n%L : Nat):Int)
    have w := ih (n/L) (j+1) (by omega)
    rw [code,code,code]
    have E := v.add w
    exact sameValue E (by grind)

theorem peel (L k n i : Nat) (h : k+1 ≤ d) :
    Vanish m (z.code L (k+1) n 0 (i+1) -
      R.a i * (z.code L (k+1) n 0 i + z.code L k (n/L) 0 i)) := by
  have x := z.advance 0 i (by omega)
  rw [z.root, Int.add_zero] at x
  have v := (Vanish.of_dvd x).mul ((n%L : Nat):Int)
  have w := z.reduce L k (n/L) 0 i (by omega)
  rw [code,code]
  have E := v.add w
  exact sameValue E (by grind)

variable {L : Nat}

theorem digit {x y : Nat} (order : z.OrderAtLeast L) (hx : x < L) (hy : y < L)
    (h : ∀ i, Vanish m (((x:Int)-y)*z.x 1 i)) : x = y := by
  have test {a b : Nat} (ha : a < L) (lt : b < a)
      (v : ∀ i, Vanish m (((a:Int)-b)*z.x 1 i)) : False := by
    apply order (a-b) (by omega) (by omega)
    intro i
    rw [Int.natCast_sub (by omega : b ≤ a)]
    exact z.whole _ _ (v i)
  by_cases e : y < x
  · exact False.elim (test hx e h)
  by_cases u : x < y
  · apply False.elim
    apply test hy u
    intro i
    have := (h i).mul (-1)
    rwa [←Int.mul_assoc, show -1*((x:Int)-y)=(y:Int)-x by omega] at this
  · omega

theorem separate (order : z.OrderAtLeast L) (p : 0 < L) {k x y : Nat}
    (a : k ≤ d) (u : x < L^k) (v : y < L^k)
    (h : ∀ i, Vanish m (z.code L k x 0 i - z.code L k y 0 i)) : x = y := by
  induction k generalizing x y with
  | zero => simp at u v; omega
  | succ k ih =>
    have old (i : Nat) : Vanish m (z.code L k (x/L) 0 i - z.code L k (y/L) 0 i) := by
      apply retreat (R:=R) (i:=i) _ (h (i+1)) (h i)
      have e := (z.peel L k x i a).sub (z.peel L k y i a)
      exact sameValue e (by grind)
    rw [Nat.pow_succ] at u v
    have eq := ih (by omega) ((Nat.div_lt_iff_lt_mul p).mpr u)
      ((Nat.div_lt_iff_lt_mul p).mpr v) old
    have same := z.digit order (Nat.mod_lt x p) (Nat.mod_lt y p) (by
      intro i
      have f := h i
      rw [code,code,eq,Nat.zero_add] at f
      rw [Int.sub_mul]
      simpa only [Int.add_sub_add_right] using f)
    have e1 := Nat.mod_add_div x L
    have e2 := Nat.mod_add_div y L
    rw [eq,same] at e1
    omega

end Cadence.Contrast
