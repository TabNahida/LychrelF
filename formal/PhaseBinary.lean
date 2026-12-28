import PhaseTransfer

/-! For g prime to six the search for a changing carry record
reduces to nonconstant binary words of length g. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n r : Nat} {m : Int} {F : Flow a g d m}

namespace Rail
variable (v : Rail F)

theorem binaryBound (change : ¬F.Turn d 1)
    (large : a=4 ∨ 8≤a) (odd : ¬2∣g) (third : ¬3∣g) :
    ∃ j, 0<j ∧ j<d ∧ F.Turn j 1 ∧ Varies g (v.f j) ∧
      wordGap a g (d-1) (v.f j) ≤ m.toNat ∧
      (wordGap a g (d-1) (v.f j) = m.toNat → j+1=d) := by
  obtain ⟨j,hj,le,turn,next,bits,den⟩ := v.firstVariation change
  refine ⟨j,hj,le,turn,bits,?_⟩
  by_cases e : j+1=d
  · have dvd := F.divisible den
    rw [show d-1=j by omega]
    exact ⟨Nat.le_of_dvd (by have := F.pos; omega) dvd,fun _ => e⟩
  · have lt := v.moveIn hj (by omega) turn next large odd third
    exact ⟨Nat.le_of_lt lt,by omega⟩

end Rail
namespace Actual
variable {s : Nat} {H : Rhythm g} {u v : Sheet H} {b B : Int}
variable (p : Actual u B d) (q : Actual v b d)
include p q

theorem binaryBound (lt : b<B) (same : Fixed H s) (eq : Same u v d)
    (change : ¬KPeriod u d 1) (odd : ¬2∣g) (third : ¬3∣g) :
    ∃ j, 0<j ∧ j<d ∧ KPeriod u j 1 ∧ Varies g (u.f j) ∧
      wordGap (2^s) g (d-1) (u.f j) ≤ (B-b).toNat ∧
      (wordGap (2^s) g (d-1) (u.f j) = (B-b).toNat → j+1=d) := by
  let r := p.share q eq
  have large : 2^s=4 ∨ 8≤2^s := by
    by_cases h : s=2
    · left; rw [h]
    · right
      exact Nat.pow_le_pow_right (by decide : 0<2) (show 3≤s by have := same.two; omega)
  obtain ⟨j,hj,le,turn,z⟩ := (p.rails r lt same).binaryBound
    (fun h => change (p.fromTurn r lt same (Nat.le_refl _) h)) large odd third
  exact ⟨j,hj,le,p.fromTurn r lt same (Nat.le_of_lt le) turn,z⟩

theorem optimalLayer (lt : b<B) (same : Fixed H s) (eq : Same u v d)
    (change : ¬KPeriod u d 1) (odd : ¬2∣g) (third : ¬3∣g)
    (tight : ∀ f, Varies g f → (B-b).toNat≤wordGap (2^s) g (d-1) f) :
    KPeriod u (d-1) 1 ∧ Varies g (u.f (d-1)) ∧
    (B-b).toNat=wordGap (2^s) g (d-1) (u.f (d-1)) := by
  obtain ⟨j,_,_,old,bits,low,final⟩ := p.binaryBound q lt same eq change odd third
  have e := Nat.le_antisymm low (tight _ bits)
  have := final e
  rw [show d-1=j by omega] at e ⊢
  exact ⟨old,bits,e.symm⟩

end Actual
end Cadence.Uniform
