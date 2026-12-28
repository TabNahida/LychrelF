import UniformRecords

/-! The bounds on the two digits at each end. The sum columns are
those of CadenceColumns, now with all four output inequalities. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3400000
variable {g d j s n : Nat} {H : Rhythm g} {u v : Sheet H} {b B : Int}

structure Actual (u : Sheet H) (b : Int) (d : Nat) extends Columns u b d where
  carryCycle : ∀ j, j<d → Cyclic g (u.f j) ∧ Cyclic g (u.e (j+1))
  digit : ∀ j i, j<d → z (j+1) i<b ∧
    0≤z (j+1) i+b*u.f j i+u.e j i-b*u.e (j+1) i ∧
    z (j+1) i+b*u.f j i+u.e j i-b*u.e (j+1) i<b
  slots : ∀ j i t, j<d → t<H.s i →
    q j i t+u.c j i t-b*u.c (j+1) i t<b ∧
    0≤q j i t+u.r (j+1) i t-b*u.r j i t

namespace Actual
variable (p : Actual u B d) (r : Actual v b d)

def share (eq : Same u v d) : Actual u b d where
  size := r.size
  pos := r.pos
  z := r.z
  q := r.q
  cycle := r.cycle
  root i := ⟨(r.root i).1,(p.root i).2⟩
  ordinary := p.ordinary
  grow j i h := by
    rw [(eq.flags p.toColumns r.toColumns (by omega : j≤d)).e i,
      (eq.flags p.toColumns r.toColumns h).e i,eq.f p.toColumns r.toColumns h i]
    exact r.grow j i h
  plain j i t h k := by
    rw [eq.c p.toColumns r.toColumns (by omega : j≤d) i t k,
      eq.c p.toColumns r.toColumns h i t k,
      eq.highEq p.toColumns r.toColumns h i t k,
      eq.highEq p.toColumns r.toColumns (by omega : j≤d) i t k]
    exact r.plain j i t h k
  close j i h := by
    rw [eq.f p.toColumns r.toColumns h (i+1)]
    exact r.close j i h
  carryCycle := p.carryCycle
  digit j i h := by
    rw [(eq.flags p.toColumns r.toColumns (by omega : j≤d)).e i,
      (eq.flags p.toColumns r.toColumns h).e i,eq.f p.toColumns r.toColumns h i]
    exact r.digit j i h
  slots j i t h k := by
    rw [eq.c p.toColumns r.toColumns (by omega : j≤d) i t k,
      eq.c p.toColumns r.toColumns h i t k,
      eq.highEq p.toColumns r.toColumns h i t k,
      eq.highEq p.toColumns r.toColumns (by omega : j≤d) i t k]
    exact r.slots j i t h k

theorem zBound (dep : j≤d) (i : Nat) :
    -1≤p.z j i ∧ p.z j i<B ∧ bit (u.e j i) := by
  cases j with
  | zero =>
    rw [(p.root i).1,(p.root i).2.1]
    have := p.size
    unfold bit
    omega
  | succ j =>
    have e := p.grow j i dep
    exact ⟨e.2.2.2.1,(p.digit j i dep).1,e.2.1⟩

theorem rim (dep : j<d) {i t : Nat} (k : t<H.s i) (bad : u.c (j+1) i t≠u.r j i t) :
    p.q j i t=B-1 := by
  have f := highBit p.toColumns (by omega : j≤d) i t k
  obtain ⟨l,w⟩ := p.slots j i t dep k
  obtain ⟨c,e,r,lo,hi,_⟩ := p.plain j i t dep k
  unfold bit at c e r f
  by_cases h : u.c (j+1) i t=0
  · have v : u.r j i t=1 := by omega
    rw [h,Int.mul_zero] at l
    rw [v,Int.mul_one] at w
    omega
  · have v : u.r j i t=0 := by omega
    rw [show u.c (j+1) i t=1 by omega,Int.mul_one] at lo
    rw [v,Int.mul_zero] at hi
    omega

theorem shifted (dep : j<d) {i : Nat} (bad : u.e (j+1) i≠u.f j i) :
    p.z (j+1) i=B*u.e (j+1) i-1 := by
  obtain ⟨top,lo,hi⟩ := p.digit j i dep
  obtain ⟨e,f,w,k,_⟩ := p.grow j i dep
  unfold bit at e f w
  by_cases h : u.e (j+1) i=0
  · have v : u.f j i=1 := by omega
    rw [h,v,Int.mul_one,Int.mul_zero] at hi
    rw [h,Int.mul_zero]
    omega
  · have v : u.f j i=0 := by omega
    have y : u.e (j+1) i=1 := by omega
    rw [y,v,Int.mul_one,Int.mul_zero] at lo
    rw [y,Int.mul_one]
    omega
end Actual
end Cadence.Uniform
