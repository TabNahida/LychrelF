import UniformTheorem

/-! Every successive reduced denominator gains a factor of at
least a−1. Equality is equivalent to agreement modulo one at
delay one through that layer. -/
namespace Cadence.Uniform
set_option maxHeartbeats 4000000
variable {g d j t r n a : Nat} {m : Int} {F : Flow a g d m}

namespace Flow
variable (F : Flow a g d m)

theorem exact (bd : F.Borders) (dep : j≤d) (den : Den m (F.x j) n)
    (turn : F.Turn j 1) : n=(a-1)^j := by
  have up := den.least _ (F.length dep turn)
  rw [span,Nat.pow_one] at up
  exact Nat.le_antisymm
    (Nat.le_of_dvd (Nat.pow_pos (by have := F.large; omega)) up)
    ((F.good bd dep).1 n den.pos den.kill)

theorem increasing (bd : F.Borders) (dep : j<d)
    (pr : Den m (F.x j) r) (now : Den m (F.x (j+1)) n) :
    (F.Turn (j+1) 1 ∧ n=r*(a-1)) ∨ (¬F.Turn (j+1) 1 ∧ r*(a+1)≤n) := by
  by_cases fixed : F.Turn (j+1) 1
  · left
    refine ⟨fixed,?_⟩
    rw [F.exact bd dep now fixed,
      F.exact bd (by omega) pr (fun h i p => fixed h i (by omega)),Nat.pow_succ]
  right
  refine ⟨fixed,?_⟩
  have before : F.Before (j+1) := fun h k => F.good bd (by omega)
  obtain ⟨p,le,gain,test⟩ := F.next bd dep before
  have dvd := F.ratio dep gain pr now.kill
  have ne : p≠a-1 := fun e => fixed (test e)
  have neq : p≠a := by
    intro e
    subst p
    have h := (F.unit dep now).coprime_dvd_left (Nat.dvd_trans (Nat.dvd_mul_left ..) dvd)
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at h
    have := F.large
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left r (show a+1≤p by omega)) (Nat.le_of_dvd now.pos dvd)

theorem divisible (den : Den m (F.x j) n) : n ∣ m.toNat :=
  den.least _ (by
    intro i
    rw [Int.toNat_of_nonneg (Int.le_of_lt F.pos)]
    exact Int.dvd_mul_right ..)

theorem threshold (bd : F.Borders) (dep : j<d) (change : ¬F.Turn (j+1) 1) :
    (a-1)^j*(a+1)≤m.toNat := by
  obtain ⟨r,pr⟩ := denominator F.pos (F.x j)
  obtain ⟨n,now⟩ := denominator F.pos (F.x (j+1))
  have h := (F.increasing bd dep pr now).resolve_left (fun e => change e.1)
  exact Nat.le_trans (Nat.mul_le_mul_right _ ((F.good bd (by omega : j≤d)).1 _ pr.pos pr.kill))
    (Nat.le_trans h.2 (Nat.le_of_dvd (by have := F.pos; omega) (F.divisible now)))

end Flow

namespace Rail
variable (v : Rail F)
theorem repeats (dep : j≤d) (turn : F.Turn j t) : v.Repeats j t :=
  v.copy dep (fun _ pos le => (F.good v.borders (Nat.le_trans le dep)).2 pos) turn

theorem bits (dep : j<d) (turn : F.Turn (j+1) t) : Cyclic t (v.f j) :=
  v.recoverF dep ((F.good v.borders dep).2 (by omega))
    (v.repeats (by omega) (fun h i e => turn h i (by omega))) (v.repeats dep turn).x

end Rail
end Cadence.Uniform
