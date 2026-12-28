import PhaseFirstChange

/-! For round counts prime to six any change before the final
layer is strictly more expensive than moving it to that layer. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

namespace Rail
variable (v : Rail F)

include v in
theorem extend (dep : l≤d) (jl : j≤l) (den : Den m (F.x j) r)
    (last : Den m (F.x l) n) : r*(a-1)^(l-j) ≤ n := by
  induction l generalizing n with
  | zero =>
    have h := Nat.le_of_dvd last.pos (den.least n (by rw [show j=0 by omega]; exact last.kill))
    simpa
  | succ l ih =>
    by_cases e : j=l+1
    · subst j
      simpa using Nat.le_of_dvd last.pos (den.least n last.kill)
    obtain ⟨p,hp⟩ := denominator F.pos (F.x l)
    have u := ih (by omega) (by omega) hp
    have w : p*(a-1)≤n := by
      rcases F.increasing v.borders dep hp last with z|z
      · exact Nat.le_of_eq z.2.symm
      · exact Nat.le_trans (Nat.mul_le_mul_left p (by omega)) z.2
    rw [show l.succ-j=l-j+1 by omega,Nat.pow_succ,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ u) w

include v in
theorem jump (dep : j<d) (change : ¬F.Turn (j+1) 1)
    (large : a=4 ∨ 8≤a) (odd : ¬2∣g) (third : ¬3∣g)
    (prior : Den m (F.x j) r) (last : Den m (F.x (j+1)) n) :
    r*((a-1)*(a-1)) < n := by
  obtain ⟨k,t,q,k',s⟩ := F.split dep change
  have qg := s.divides v
  have big : 5≤q := by
    have := s.prime.1
    by_cases h : 2∣q
    · exact False.elim (odd (Nat.dvd_trans h qg))
    by_cases e : q=3
    · rw [e] at qg; contradiction
    omega
  obtain ⟨p,le,gain⟩ := s.jump v big large
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left le prior.pos)
    (Nat.le_of_dvd last.pos (F.ratio dep gain prior last.kill))

theorem firstVariation (change : ¬F.Turn d 1) :
    ∃ j, 0<j ∧ j<d ∧ F.Turn j 1 ∧ ¬F.Turn (j+1) 1 ∧ Varies g (v.f j) ∧
      Den m (F.x (j+1)) (wordGap a g j (v.f j)) := by
  obtain ⟨l,hit⟩ := Uniform.first (f:=fun k => ¬F.Turn k 1) F.depth change
  have dl := hit.least d F.depth change
  have pos := hit.pos
  have no := hit.hit
  cases l with
  | zero => omega
  | succ j =>
    have p : 0<j := by
      by_cases e : j=0
      · subst j; exact False.elim (no (F.initial 1))
      omega
    have earlier : F.Turn j 1 := by
      apply Classical.byContradiction
      intro u
      have := hit.least j p u
      omega
    exact ⟨j,p,dl,earlier,no,v.wordChanges dl earlier no,v.wordDen dl p earlier⟩

theorem moveIn (pos : 0<j) (early : j+1<d) (turn : F.Turn j 1) (next : ¬F.Turn (j+1) 1)
    (large : a=4 ∨ 8≤a) (odd : ¬2∣g) (third : ¬3∣g) :
    wordGap a g (d-1) (v.f j)<m.toNat := by
  have den := v.wordDen (by omega : j<d) pos turn
  obtain ⟨p,hp⟩ := denominator F.pos (F.x (j+1+1))
  have no : ¬F.Turn (j+1+1) 1 := fun e => next (fun u i h => e u i (by omega))
  have h := v.jump early no large odd third den hp
  obtain ⟨n,hn⟩ := denominator F.pos (F.x d)
  have upper := Nat.le_trans (v.extend (Nat.le_refl _) early hp hn)
    (Nat.le_of_dvd (by have := F.pos; omega) (F.divisible hn))
  let D := a-1
  have pd : 0<D := by unfold D; have := F.large; omega
  have cost := Nat.le_of_dvd (Nat.mul_pos pd (wordRatioPos F.base F.groups j (v.f j)))
    (later F.base F.groups (show j≤d-1 by omega) (v.f j))
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (D^(d-1)) cost) ?_
  apply Nat.lt_of_lt_of_le _ upper
  have he : D^(d-1)*(D*wordRatio a g j (v.f j)) =
      wordGap a g j (v.f j)*(D*D)*D^(d-(j+1+1)) := by
    unfold wordGap D
    rw [show d-1=j+1+(d-(j+1+1)) by omega,Nat.pow_add,Nat.pow_succ]
    ac_rfl
  rw [he]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos pd)

end Rail
end Cadence.Uniform
