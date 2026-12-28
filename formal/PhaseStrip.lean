import PhaseBinary

/-! The part of a geometric sum supported on primes of a−1
divides its length, including repeated prime factors. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

theorem productSeries (pa : 1<a) (u t : Nat) :
    series a (u*t) = series a u * series (a^u) t := by
  apply Int.ofNat_inj.mp
  apply Int.eq_of_mul_eq_mul_left (show (a:Int)-1≠0 by omega)
  rw [Int.natCast_mul,←Int.mul_assoc,←power,←power,Int.pow_mul,
    ←Int.natCast_pow,power]

theorem stripSeries (pa : 1<a) (even : 2∣a) (pt : 0<t)
    (power : n ∣ (a-1)^j) (den : n ∣ series a t) : n ∣ t := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    have pn := Nat.pos_of_dvd_of_pos power (Nat.pow_pos (by omega))
    by_cases small : n=1
    · rw [small]; exact Nat.one_dvd _
    obtain ⟨p,sp,dv⟩ := select (show 1<n by omega)
    have pp := sp.1
    have pd : p ∣ a-1 := by
      apply Classical.byContradiction
      intro no
      have u := (primeUnit sp _ no).pow_right j
      have z := u.coprime_dvd_right (Nat.dvd_trans dv power)
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at z
      omega
    have dt := reduced pd pa (Nat.dvd_trans dv den)
    obtain ⟨u,hu⟩ := dt
    rw [Nat.mul_comm] at hu
    subst t
    have pu : 0<u := by by_cases e : u=0; simp [e] at pt; omega
    have lt : u<u*p := by
      have h := Nat.mul_lt_mul_of_pos_left pp pu
      simpa using h
    have high : 1<a^u := Nat.lt_of_lt_of_le pa (by
      simpa using Nat.pow_le_pow_right (show 0<a by omega) pu)
    have ev : 2 ∣ a^u := by
      cases u with
      | zero => omega
      | succ u => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd even _
    obtain ⟨w,h,maj⟩ := Major.extract sp high ev (Nat.dvd_refl (series (a^u) p))
    have dw : w ∣ series (a^u) p := by
      rcases h with e|⟨e,_⟩
      · rw [e]; exact Nat.dvd_refl _
      · rw [e]; exact Nat.dvd_mul_left ..
    have inc : series (a^u) p ∣ p*w := by
      rcases h with e|⟨e,_⟩
      · rw [e]; exact Nat.dvd_mul_left ..
      · rw [e]; exact Nat.dvd_refl _
    have cop := maj.unit high sp dw
    have step : a-1 ∣ a^u-1 := by
      change a-1 ∣ span a u
      rw [seriesProduct pa]
      exact Nat.dvd_mul_right ..
    have cw := ((cop.coprime_dvd_right step).pow_right j).symm
    rw [productSeries pa] at den
    obtain ⟨x,hx⟩ := dv
    subst n
    have xp := Nat.dvd_trans (Nat.dvd_mul_left x p) power
    have e := Nat.dvd_trans den (Nat.mul_dvd_mul_left _ inc)
    rw [Nat.mul_left_comm (series a u)] at e
    have k := Nat.dvd_of_mul_dvd_mul_left (show 0<p by omega) e
    have sub := (cw.coprime_dvd_left xp).dvd_of_dvd_mul_right k
    rw [Nat.mul_comm u]
    exact Nat.mul_dvd_mul_left p (ih u lt pu xp sub)

end Cadence.Uniform
