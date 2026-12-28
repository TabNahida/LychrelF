import UniformSeries

/-! Any small prime dividing the geometric sum is the number of
shifts itself and occurs just once. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 3400000
variable {p q a b n t : Nat}

theorem seriesLinear (dv : p ∣ a-1) (pa : 1<a) (n : Nat) :
    Cong ((p:Int)*p) (series a n) ((n:Int)+Pascal.tri n*((a:Int)-1)) := by
  have v := Int.natCast_dvd_natCast.mpr dv
  rw [Int.natCast_sub (by omega),Int.natCast_one] at v
  obtain ⟨z,e⟩ := v
  induction n with
  | zero => simp [series,Pascal.tri,Cong]
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    rw [series,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Pascal.tri,Int.natCast_succ]
    refine ⟨a*u+Pascal.tri n*z*z,?_⟩
    grind

theorem reduced (dv : p ∣ a-1) (pa : 1<a) (ds : p ∣ series a n) : p ∣ n := by
  have eq := seriesLinear dv pa n
  have dg := Int.natCast_dvd_natCast.mpr dv
  rw [Int.natCast_sub (by omega),Int.natCast_one] at dg
  have u := (Cong.same (m:=p) (Int.dvd_trans (Int.dvd_mul_right ..) eq)
    (Int.natCast_dvd_natCast.mpr ds))
  have k := Int.dvd_sub u (Int.dvd_mul_of_dvd_right (b:=Pascal.tri n) dg)
  rw [Int.add_sub_cancel] at k
  exact Int.natCast_dvd_natCast.mp k

theorem contains (sp : Simple p) (sq : Simple q) (pa : 1<a)
    (den : p ∣ series a q) (le : p≤q) : p=q ∧ p ∣ a-1 := by
  by_cases h : p ∣ a-1
  · rcases sq.2 p (reduced h pa den) with e|e
    · have := sp.1; omega
    · exact ⟨e,h⟩
  · have := largePrime sp sq pa den h
    omega

theorem square (sq : Simple q) (pa : 1<a) (even : 2∣a)
    (den : q ∣ series a q) : 2<q ∧ ¬ q*q ∣ series a q := by
  have dv := (contains sq sq pa den (Nat.le_refl _)).2
  have odd : ¬2∣q := by
    intro k
    have := Nat.dvd_trans k dv
    omega
  have := sq.1
  refine ⟨by omega,?_⟩
  intro bad
  have e := (seriesLinear dv pa q).same (by exact_mod_cast bad)
  have hd := Int.natCast_dvd_natCast.mpr dv
  rw [Int.natCast_sub (by omega),Int.natCast_one] at hd
  have ht : (q:Int) ∣ Pascal.tri q := by
    have tr := Pascal.triangle q
    have k : (q:Int)-1 = 2*((q:Int)/2) := by omega
    rw [k,show (q:Int)*(2*(q/2:Int)) = 2*(q*(q/2:Int)) by ac_rfl] at tr
    exact ⟨(q:Int)/2,by omega⟩
  have l := Int.dvd_sub e (Int.mul_dvd_mul ht hd)
  rw [Int.add_sub_cancel] at l
  have v : q*q ∣ q := by exact_mod_cast l
  have u := Nat.le_of_dvd (by omega : q>0) v
  have := Nat.mul_le_mul_left q (show 2≤q by omega)
  omega

structure Major (q p : Nat) : Prop where
  above : ∀ z, Simple z → z ∣ p → q<z

namespace Major
theorem big (h : Major q p) (pp : 1<p) : q<p := by
  obtain ⟨z,sz,dv⟩ := Arithmetic.select pp
  exact Nat.lt_of_lt_of_le (h.above z sz dv) (Nat.le_of_dvd (by omega) dv)

theorem coprime (h : Major q p) (top : ∀ z, Simple z → z ∣ t → z≤q)
    (pt : 0<t) : p.Coprime t := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.gcd_eq_one_iff.mpr
  intro k hk kt
  have := Nat.pos_of_dvd_of_pos kt pt
  by_cases small : 1<k
  · obtain ⟨z,sz,dv⟩ := Arithmetic.select small
    exact False.elim (Nat.not_le_of_lt (h.above z sz (Nat.dvd_trans dv hk))
      (top z sz (Nat.dvd_trans dv kt)))
  · omega

theorem unit (h : Major q p) (pa : 1<a) (sq : Simple q)
    (den : p ∣ series a q) : p.Coprime (a-1) := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.gcd_eq_one_iff.mpr
  intro k hk kt
  have := Nat.pos_of_dvd_of_pos kt (show 0<a-1 by omega)
  by_cases small : 1<k
  · obtain ⟨z,sz,dv⟩ := Arithmetic.select small
    have qz := h.above z sz (Nat.dvd_trans dv hk)
    have dz := reduced (Nat.dvd_trans dv kt) pa (Nat.dvd_trans dv (Nat.dvd_trans hk den))
    have := Nat.le_of_dvd (show 0<q by have := sq.1; omega) dz
    omega
  · omega

theorem extract (sq : Simple q) (pa : 1<a) (even : 2∣a)
    (den : n ∣ series a q) :
    ∃ p, (n=p ∨ n=q*p ∧ 2<q) ∧ Major q p := by
  by_cases dv : q∣n
  · have h := square sq pa even (Nat.dvd_trans dv den)
    obtain ⟨p,hp⟩ := dv
    refine ⟨p,Or.inr ⟨hp,h.1⟩,⟨?_⟩⟩
    intro z sz v
    apply Nat.lt_of_not_le
    intro le
    rw [hp] at den
    have r := (contains sz sq pa (Nat.dvd_trans (Nat.dvd_mul_left_of_dvd v q) den) le).1
    apply h.2
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left q (r ▸ v)) den
  · refine ⟨n,Or.inl rfl,⟨?_⟩⟩
    intro z sz v
    apply Nat.lt_of_not_le
    intro le
    exact dv ((contains sz sq pa (Nat.dvd_trans v den) le).1 ▸ v)
end Major

theorem largest (lo : 1<t) : ∃ q, Simple q ∧ q ∣ t ∧ ∀ z, Simple z → z ∣ t → z ≤ q := by
  obtain ⟨r,sr,dr⟩ := Arithmetic.select lo
  let f (k : Nat) := ∃ i, Simple i ∧ i ∣ t ∧ k+i=t+1
  have l := Nat.le_of_dvd (by omega : 0<t) dr
  obtain ⟨k,hk⟩ := first (f:=f) (show 0<t+1-r by omega) ⟨r,sr,dr,by omega⟩
  obtain ⟨q,sq,dq,eq⟩ := hk.hit
  refine ⟨q,sq,dq,?_⟩
  intro z sz dz
  have := Nat.le_of_dvd (by omega : 0<t) dz
  have := hk.least (t+1-z) (by omega) ⟨z,sz,dz,by omega⟩
  omega

end Cadence.Uniform
