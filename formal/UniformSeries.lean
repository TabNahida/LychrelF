import UniformScale

/-! The successive differences around a prime number of time shifts
are a geometric progression. This module treats the geometric sum. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 3400000
variable {p q a k m n : Nat}

def series (a : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => a*series a n+1

theorem seriesAdd (a u v : Nat) : series a (u+v) = a^v * series a u + series a v := by
  induction v with
  | zero => simp [series]
  | succ v ih => rw [← Nat.add_assoc,series,ih,series,Nat.pow_succ]; grind

theorem power (a n : Nat) : (a:Int)^n-1 = ((a:Int)-1)*(series a n:Int) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,Int.pow_succ,Int.natCast_add,Int.natCast_mul]
    simp only [Int.natCast_one]
    grind

theorem ends (h : p ∣ series a q) : Cong p ((a:Int)^q) 1 := by
  unfold Cong
  rw [power]
  exact Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h)

theorem primeUnit (h : Simple p) (n : Nat) (bad : ¬p ∣ n) : p.Coprime n := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.gcd_eq_one_iff.mpr
  intro c hc hd
  rcases h.2 c hc with e|e
  · exact e
  · exact False.elim (bad (e ▸ hd))

theorem cancelNat {x : Int} (hp : p.Coprime n) (h : (p:Int) ∣ n*x) : (p:Int) ∣ x := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact hp.dvd_of_dvd_mul_left h

theorem minPeriod (sq : Simple q) (p1 : 1<p) (den : p ∣ series a q)
    (k1 : 0<k) (k2 : k<q) : ¬ p ∣ series a k := by
  intro bad
  obtain ⟨l,h⟩ := first (f:=fun i => p ∣ series a i) k1 bad
  have walk (v : Nat) : p ∣ series a (l*v) := by
    induction v with
    | zero => simp [series]
    | succ v ih =>
      rw [Nat.mul_succ,seriesAdd]
      exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd ih _) h.hit
  have r : p ∣ series a (q%l) := by
    have y : p ∣ series a (l*(q/l) + q%l) := by
      rw [Nat.add_comm,Nat.mod_add_div]
      exact den
    rw [seriesAdd] at y
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd (walk _) _)).mpr y
  have ld : l ∣ q := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases t : 0 < q%l
    · have := h.least _ t r
      have := Nat.mod_lt q h.pos
      omega
    · omega
  have := h.least _ k1 bad
  rcases sq.2 l ld with e|e
  · have dz : p ∣ 1 := by simpa [e,series] using h.hit
    have := Nat.dvd_one.mp dz
    omega
  · omega

theorem powersSeparate (sp : Simple p) (sq : Simple q) (pa : 1<a)
    (dv : p ∣ series a q) (no : ¬ p ∣ a-1) {i j : Nat}
    (lt : i<j) (hj : j<q) : ¬ Cong p ((a:Int)^j) ((a:Int)^i) := by
  intro eq
  have cop : p.Coprime a := by
    apply primeUnit sp
    intro u
    cases q with
    | zero => have := sq.1; omega
    | succ q =>
      rw [series] at dv
      have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd u _)).mpr dv)
      have := sp.1
      omega
  let k := j-i
  have e : (p:Int) ∣ (a^i:Nat)*(((a-1:Nat):Int)*(series a k:Int)) := by
    rw [Int.natCast_pow,Int.natCast_sub (by omega),Int.natCast_one,←power,
        Int.mul_sub,←Int.pow_add,show i+k = j from Nat.add_sub_of_le (by omega),Int.mul_one]
    exact eq
  have dd := cancelNat (primeUnit sp _ no) (cancelNat (cop.pow_right i) e)
  exact minPeriod sq sp.1 dv (show 0<k by unfold k; omega) (by unfold k; omega)
    (Int.natCast_dvd_natCast.mp dd)

theorem largePrime (sp : Simple p) (sq : Simple q) (pa : 1<a)
    (dv : p ∣ series a q) (no : ¬ p ∣ a-1) : q < p := by
  have pos := sp.1
  let f := fun i => a^i%p - 1
  have u (i : Nat) (hi : i<q) : 0 < a^i%p := by
    by_cases zero : a^i % p = 0
    · have b := Nat.dvd_of_mod_eq_zero zero
      have c := Nat.dvd_trans b (Nat.pow_dvd_pow a (Nat.le_of_lt hi))
      have e := (ends dv).same (by rw [←Int.natCast_pow]; exact Int.natCast_dvd_natCast.mpr c)
      have := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (show (p:Int) ∣ (1:Nat) from e))
      omega
    · omega
  have sep (i j : Nat) (hi : i<q) (hj : j<q) (e : f i = f j) (v : i<j) : False := by
    have ui := u i hi
    have uj := u j hj
    apply powersSeparate sp sq pa dv no v hj
    unfold f at e
    have h : a^j%p = a^i%p := by omega
    apply Int.dvd_iff_emod_eq_zero.mpr
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    exact_mod_cast h
  have h : q ≤ p-1 := by
    apply card f
    · intro i
      unfold f
      have := Nat.mod_lt (a^i) (by omega : 0<p)
      omega
    · intro i j hi hj e
      by_cases l : i<j
      · exact False.elim (sep _ _ hi hj e l)
      by_cases r : j<i
      · exact False.elim (sep _ _ hj hi e.symm r)
      omega
  omega
end Cadence.Uniform
