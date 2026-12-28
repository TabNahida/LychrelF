import UniformOdd

/-! Sharp lower bound for a common weighted record in any number
of rounds with a fixed number s ≥ 2 of ordinary rows. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3700000
variable {g d j s : Nat} {H : Rhythm g} {u v : Sheet H} {b B : Int}

namespace Actual
variable (p : Actual u B d) (r : Actual u b d)

theorem K (same : Fixed H s) (j i : Nat) :
    u.K j i=((2^s:Nat):Int)*(u.e j i+u.f j i)+low u j i+high u (j+1) i := by
  rw [Sheet.K,splitDigits,same.equal,Int.add_assoc]
  rfl

include p in
theorem L (same : Fixed H s) (j i : Nat) :
    u.record.L j i=((2^s:Nat):Int)*(u.e (j+1) i-u.f j i)+low u (j+1) i+high u j i+u.f j (i+1) := by
  rw [sumL p.toColumns,same.equal]
  omega

def rails (lt : b<B) (same : Fixed H s) : Rail (p.flow r lt same) where
  even := same.even
  B := B
  upper := by have := r.size; omega
  z := p.z
  f := u.f
  e := u.e
  R := high u
  C := low u
  start i := by
    obtain ⟨z,e,f⟩ := p.root i
    obtain ⟨c,h⟩ := root p.toColumns i
    exact ⟨z,f,e,h,c⟩
  wrap j _ := p.cycle j
  outer := p.carryCycle
  bounds j i dep := by
    obtain ⟨lo,hi,e⟩ := p.zBound dep i
    have y := highRange p.toColumns dep i
    have w := lowRange p.toColumns dep i
    rw [same.equal] at y w
    exact ⟨lo,hi,e,y.1,y.2,w⟩
  grows j i dep := (p.grow j i dep).2.2.1
  offset j i dep := by
    rw [p.toColumns.transport j i dep,same.equal,K same,p.L same]
  change j i dep := by
    simp only [flow]
    rw [p.transport r dep i,same.equal,p.L same]
  badGrowth _ _ dep h := p.growPoint r dep h
  badRow _ i dep h := p.ordinaryPoint r lt same dep i h

variable (q : Actual v b d)
include p q in
theorem bound (lt : b<B) (same : Fixed H s) (eq : Same u v d) :
    (2^s-1)^d ≤ (B-b).toNat := (p.rails (p.share q eq) lt same).gap

end Actual
end Cadence.Uniform
