import UniformPacking

/-! The spacing theorem conditional only on two properties of digit layers.
These conditions supply the exceptional-case exclusion and the width bound. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 3800000
variable {a g d m' q n p t j l : Nat} {m : Int}

namespace Flow
variable (F : Flow a g d m)
def Good (l : Nat) : Prop :=
  (∀ r, 0 < r → F.Kills l r → (a-1)^l ≤ r) ∧
  (0 < l → ∀ i, ¬ m ∣ F.x l i)

def Before (l : Nat) := ∀ j, j<l → F.Good j
def Spread (j t : Nat) :=
  ∀ r i v : Nat, ((a:Int)-1)*(F.x j (r+t*i)-F.x j (r+t*v)) ≤ m

structure Borders : Prop where
  even : 2∣a
  exception : ∀ {l j t q n}, F.Before l → Split F l j t q n → n≠q
  narrow : ∀ {l j t q n}, F.Before l → Split F l j t q n →
    (∀ i, ¬m ∣ F.x l i) → F.Spread (j+1) t

end Flow

theorem seriesProduct (pa : 1<a) (t : Nat) : span a t = (a-1)*series a t := by
  apply Int.ofNat_inj.mp
  rw [spanInt pa, power,Int.natCast_mul,Int.natCast_sub (by omega),Int.natCast_one]

namespace Split
variable {F : Flow a g d m} (s : Split F (l+1) j t q n)
include s
theorem improve (bd : F.Borders) (before : F.Before (l+1)) :
    ∃ p, a-1 < p ∧ F.Gain l p := by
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
  have aligned := bd.narrow before s (F.nonzero dl gain vl)
  have bound := s.spacing eq qv aligned
  have ne : a-1 ≠ v := by
    intro he
    rw [seriesProduct F.base,he] at cop
    have h := Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right ..) cop
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at h
    omega
  exact ⟨v,by omega,gain⟩
end Split

namespace Flow
variable (F : Flow a g d m)

theorem next (bd : F.Borders) (dl : l<d) (before : F.Before (l+1)) :
    ∃ p, a-1 ≤ p ∧ F.Gain l p ∧ (p=a-1 → F.Turn (l+1) 1) := by
  by_cases h : F.Turn (l+1) 1
  · exact ⟨a-1,Nat.le_refl _,F.constant dl h,fun _ => h⟩
  obtain ⟨k,t,q,n,s⟩ := F.split dl h
  obtain ⟨p,pp,gain⟩ := s.improve bd before
  exact ⟨p,by omega,gain,by intro e; omega⟩

theorem good (bd : F.Borders) (le : l ≤ d) : F.Good l := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    cases l with
    | zero =>
      refine ⟨fun n pos _ => ?_,by omega⟩
      simp; omega
    | succ l =>
      have before : F.Before (l+1) := fun j h => ih j h (by omega)
      obtain ⟨p,pl,gain,_⟩ := F.next bd le before
      refine ⟨?_,fun _ => F.nonzero le gain (by have := F.large; omega)⟩
      intro n pos kill
      obtain ⟨r,den⟩ := denominator F.pos (F.x l)
      have low := (before l (by omega)).1 r den.pos den.kill
      rw [Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul low pl) (Nat.le_of_dvd pos (F.ratio le gain den kill))

theorem powerGap (bd : F.Borders) : (a-1)^d ≤ m.toNat :=
  (F.good bd (Nat.le_refl _)).1 _ (by have := F.pos; omega) (by
    intro i
    rw [Int.toNat_of_nonneg (by have := F.pos; omega)]
    exact Int.dvd_mul_right ..)

theorem more (bd : F.Borders) (le : l<d) (change : ¬F.Turn (l+1) 1)
    (pos : 0<n) (kill : F.Kills (l+1) n) : (a-1)^l*a ≤ n := by
  have before : F.Before (l+1) := fun j h => F.good bd (by omega)
  obtain ⟨p,hp,gain,no⟩ := F.next bd le before
  have ne : p≠a-1 := fun h => change (no h)
  obtain ⟨r,den⟩ := denominator F.pos (F.x l)
  have low := (before l (by omega)).1 r den.pos den.kill
  exact Nat.le_trans (Nat.mul_le_mul low (show a≤p by omega))
    (Nat.le_of_dvd pos (F.ratio le gain den kill))
end Flow
end Cadence.Uniform
