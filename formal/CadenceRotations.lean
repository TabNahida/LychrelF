import CadenceGain

/-! A time cycle with no shorter period has g distinct initial slopes.
Its reduced initial denominator is therefore at least g+1. -/
namespace Cadence.Rhythm
set_option maxHeartbeats 3500000
variable {g : Nat} (R : Rhythm g)

/-- Distinct rotations of the list of ordinary gap lengths. -/
def Primitive := ∀ i j, i < g → j < g → (∀ k, R.s (i+k) = R.s (j+k)) → i = j

theorem Astep (i : Nat) : R.A (i+1) = R.a i*R.A i - R.D := by
  have h := R.transfer (f:=fun _ => 1) (fun _ => rfl) i
  unfold A
  rw [Int.mul_one] at h
  omega

theorem Aband (i : Nat) : 0 < R.A i ∧ R.A i ≤ R.D := by
  let u : Record R := ⟨fun _ _ => 0,fun _ _ => 1,fun _ => rfl⟩
  have eq : (u.contrast (show 0 < 1 by decide)).x 1 i = R.A i := by
    change u.slope 1 1 i = R.A i
    simp [Record.slope,u.startNum]
  rw [←eq]
  simpa only [Int.pow_one] using (u.contrast (show 0 < 1 by decide)).band i

theorem interior (i : Nat) : R.A i < R.D := by
  have hb := R.Aband i
  have hd := R.large
  by_cases eq : R.A i = R.D
  · have all (n : Nat) : R.A (i+n) = R.D := by
      induction n with
      | zero => exact eq
      | succ n ih =>
        have a := R.Aband (i+n+1)
        rw [←Nat.add_assoc,R.Astep,ih]
        rw [R.Astep,ih] at a
        have low := Int.mul_le_mul_of_nonneg_right (R.low (i+n)) (Int.le_of_lt hd)
        omega
    obtain ⟨j,hj⟩ := R.high
    have rotate (n : Nat) : R.a (j+g*n) = R.a j := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,R.turn,ih]
    have enough : i ≤ j+g*i := by
      have := Nat.mul_le_mul_right i R.pos
      rw [Nat.one_mul] at this
      omega
    let n := j+g*i-i
    have high : 4 ≤ R.a (i+n) := by
      rw [show i+n = j+g*i by unfold n; omega, rotate]
      exact hj
    have v := all (n+1)
    rw [←Nat.add_assoc,R.Astep,all] at v
    have := Int.mul_le_mul_of_nonneg_right high (Int.le_of_lt hd)
    omega
  · omega

theorem uniqueGap {i j : Nat} (eq : R.A i = R.A j) : R.s i = R.s j := by
  have no {a b : Nat} (e : R.A a = R.A b) (h : R.s a < R.s b) : False := by
    have v : 2*R.a a ≤ R.a b := by
      unfold Rhythm.a
      rw [Int.mul_comm,←Int.pow_succ]
      rcases Nat.eq_or_lt_of_le (show R.s a+1 ≤ R.s b by omega) with h'|h'
      · rw [←h']
        exact Int.le_refl _
      · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) h')
    have q := Int.mul_le_mul_of_nonneg_right v (Int.le_of_lt (R.Aband a).1)
    rw [Int.mul_assoc] at q
    have h1 := R.Aband (a+1)
    have h2 := R.Aband (b+1)
    rw [R.Astep] at h1
    rw [R.Astep,←e] at h2
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (no eq.symm)) (Nat.le_of_not_gt (no eq))

theorem unique (prim : R.Primitive) {i j : Nat} (hi : i < g) (hj : j < g)
    (eq : R.A i = R.A j) : i = j := by
  have all (k : Nat) : R.A (i+k) = R.A (j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have a : R.a (i+k) = R.a (j+k) := by unfold a; rw [R.uniqueGap ih]
      rw [←Nat.add_assoc,←Nat.add_assoc,R.Astep,R.Astep,a,ih]
  exact prim i j hi hj (fun k => R.uniqueGap (all k))

theorem alphabet (prim : R.Primitive) : R.OrderAtLeast (g+1) := by
  intro h pos lt all
  let f := fun i => (h*R.A i/R.D).toNat - 1
  have data (i : Nat) : f i < h-1 ∧ R.D*((f i:Int)+1) = h*R.A i := by
    have t := Int.mul_ediv_cancel' (all i)
    have pp := Int.mul_pos (show 0 < (h:Int) by omega) (R.Aband i).1
    have ub := Int.mul_lt_mul_of_pos_left (R.interior i) (show 0 < (h:Int) by omega)
    have p1 : 0 < (h:Int)*R.A i/R.D := by
      by_cases e : h*R.A i/R.D ≤ 0
      · have v := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt R.large)
        rw [t,Int.mul_zero] at v
        omega
      · omega
    have p2 : (h:Int)*R.A i/R.D < h := by
      by_cases e : (h:Int) ≤ h*R.A i/R.D
      · have v := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt R.large)
        rw [t,Int.mul_comm R.D] at v
        omega
      · omega
    unfold f
    rw [show (((h*R.A i/R.D).toNat-1:Nat):Int)+1=h*R.A i/R.D by omega]
    exact ⟨by omega,t⟩
  have lim : g ≤ h-1 := by
    apply card f (fun i => (data i).1)
    intro i j hi hj e
    apply R.unique prim hi hj
    apply Int.eq_of_mul_eq_mul_left (show (h:Int) ≠ 0 by omega)
    rw [←(data i).2,←(data j).2,e]
  omega

theorem missing (prim : R.Primitive) : ¬ R.D ∣ (g:Int)*R.A 0 := by
  intro h
  apply R.alphabet prim g R.pos (by omega)
  intro i
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [R.Astep,Int.mul_sub,Int.mul_left_comm]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right ih) (Int.dvd_mul_left _ _)

end Cadence.Rhythm
