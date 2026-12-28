import PhaseLookahead

/-! A lower bound for every depth after a nontrivial odd period occurs. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

namespace Split
variable (s : Split F (l+1) j t q n) (w : Rail F)
include s w

theorem factor :
    ∃ p, q<p ∧ n≤q*p ∧ Major q p ∧ p∣series (a^t) q ∧
      p.Coprime (span a t) ∧ F.Gain l p := by
  have bd := w.borders
  have before : F.Before (l+1) := fun h k => F.good bd (Nat.le_trans (Nat.le_of_lt k) s.depth)
  have pos := s.pos
  have pa : 1<a^t := by
    have := Nat.pow_le_pow_right (show 0<a by have := F.large; omega) pos
    rw [Nat.pow_one] at this
    have := F.large
    omega
  have even : 2 ∣ a^t := by
    cases t with
    | zero => omega
    | succ t => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd bd.even _
  obtain ⟨v,eq,major⟩ := Major.extract s.prime pa even s.closes
  have vl : 1<v := by
    have nn := s.large
    have no := bd.exception before s
    by_cases e : v=0
    · simp [e] at eq; omega
    by_cases u : v=1
    · simp [u] at eq; omega
    omega
  have qv := major.big vl
  have dv : v ∣ n := by
    rcases eq with e|⟨e,_⟩
    · rw [e]; exact Nat.dvd_refl _
    · rw [e]; exact Nat.dvd_mul_left ..
  have sum := Nat.dvd_trans dv s.closes
  have cop : v.Coprime (span a t) := major.unit pa s.prime sum
  have left : v.Coprime a := by
    have hs := spanUnit pa (show 0<q from Nat.lt_trans (by decide) s.prime.1)
    rw [seriesProduct pa] at hs
    have h := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_left_of_dvd sum (a^t-1)) hs
    have h1 : a∣a^t := by
      cases t with
      | zero => omega
      | succ u => rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
    exact Nat.Coprime.coprime_dvd_right h1 h
  have pt := major.coprime s.top (Nat.mul_pos pos (Nat.lt_trans (by decide) s.prime.1))
  have dl : l<d := s.depth
  have dj : j≤l := Nat.le_of_lt_succ s.active
  have start := F.beginChange s.old 0 (s.order 0) dv cop (by omega)
  have gain := F.propagate dl dj start s.full left pt
  refine ⟨v,qv,?_,major,sum,cop,gain⟩
  rcases eq with e|⟨e,_⟩
  · rw [e]; simpa using Nat.mul_le_mul_right v (Nat.le_of_lt s.prime.1)
  · exact Nat.le_of_eq e

theorem seven (big : 3≤q) (four : a=4) :
    ∃ p, 7≤p ∧ F.Gain l p := by
  subst a
  obtain ⟨p,above,_,major,sum,cop,gain⟩ := s.factor w
  obtain ⟨z,sz,dv⟩ := select (show 1<p by omega)
  have hz := major.above _ sz dv
  refine ⟨p,Nat.le_trans ?_ (Nat.le_of_dvd (by omega) dv),gain⟩
  have odd : ¬2 ∣ z := fun h => by
    rcases sz.2 _ h with e|e <;> omega
  have oddq : ¬2 ∣ q := fun h => by
    rcases s.prime.2 _ h with e|e <;> omega
  by_cases b : 7≤z
  · exact b
  have ez : z=5 := by omega
  subst z
  have pa : 1<4^t := by
    have := Nat.pow_le_pow_right (by decide : 0<4) s.pos
    rw [Nat.pow_one] at this
    omega
  have no : ¬5 ∣ 4^t-1 := by
    intro bad
    have h := (cop.coprime_dvd_left dv).coprime_dvd_right bad
    contradiction
  apply False.elim
  apply powersSeparate sz s.prime pa (Nat.dvd_trans dv sum) no
    (show 0<2 by decide) big
  unfold Cong
  rw [Int.pow_zero,Int.natCast_pow,←Int.pow_mul,Nat.mul_comm,Int.pow_mul,
    ←Int.natCast_pow,power]
  exact Int.dvd_mul_of_dvd_left (by decide)

theorem jump (big : 5≤q) (ha : a=4 ∨ 8≤a) :
    ∃ p, (a-1)*(a-1)<p ∧ F.Gain l p := by
  obtain ⟨p,above,np,major,_,_,gain⟩ := s.factor w
  refine ⟨p,?_,gain⟩
  rcases ha with e|h
  · subst a
    have odd : ¬2∣q := fun h => by
      rcases s.prime.2 _ h with e|e <;> omega
    have oddp : ¬2 ∣ p := fun h => by
      have := major.above 2 ⟨by decide,by
        intro k k2
        have := Nat.le_of_dvd (by decide) k2
        have := Nat.pos_of_dvd_of_pos k2 (by decide)
        omega⟩ h
      omega
    have trip : ¬3 ∣ p := fun h => by
      have := major.above 3 ⟨by decide,by
        intro k k3
        have := Nat.le_of_dvd (by decide) k3
        have := Nat.pos_of_dvd_of_pos k3 (by decide)
        by_cases b : k=2
        · rw [b] at k3; contradiction
        omega⟩ h
      omega
    by_cases e : q=5
    · have v := s.double w
      rw [e] at np v
      omega
    · omega
  have lower := s.longGrowth w np big
  have h₁ : 7*(a-1)<a*a := by
    have := Nat.mul_le_mul_right a (show 8≤a from h)
    omega
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (show 0<a-1 by omega)
  rw [Nat.mul_left_comm (a-1) 7] at h₂
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h₂ lower)

theorem oddRatio (big : 3≤q) : ∃ p, (a-1)*a≤3*p ∧ F.Gain l p := by
  obtain ⟨p,_,np,_,_,_,gain⟩ := s.factor w
  exact ⟨p,s.oddGrowth w np big,gain⟩

end Split
end Cadence.Uniform
