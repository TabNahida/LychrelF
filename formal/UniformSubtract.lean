import UniformDigits

/-! Build the scaled recurrence by subtracting the actual digit columns. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3700000
variable {g d j s n : Nat} {H : Rhythm g} {u : Sheet H} {b B : Int}

def Fixed (H : Rhythm g) (s : Nat) := ∀ i, H.s i=s

namespace Fixed
variable (same : Fixed H s)
include same

theorem two : 2≤s := by
  obtain ⟨i,h⟩ := H.longer
  rwa [same i] at h

theorem large : 4≤2^s := Nat.pow_le_pow_right (by decide : 0<2) same.two

theorem even : 2∣2^s := by
  have := same.two
  cases s with
  | zero => omega
  | succ n => rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..

theorem equal (i : Nat) : H.a i=((2^s : Nat):Int) := by
  simp [Rhythm.a,same i]
end Fixed

namespace Actual
variable (p : Actual u B d) (r : Actual u b d) (lt : b<B) (same : Fixed H s)

def diff (j i : Nat) := p.z j i-r.z j i

theorem transport (dep : j<d) (i : Nat) :
    p.diff r (j+1) (i+1) = H.a i*(p.diff r (j+1) i+p.diff r j i) -
      (B-b)*u.record.L j i := by
  unfold diff
  rw [p.toColumns.transport j i dep,r.toColumns.transport j i dep]
  grind

theorem wraps (j : Nat) : Cyclic g (p.diff r j) := by
  intro i
  rw [diff,diff,p.cycle,r.cycle]

include same in
theorem first (i : Nat) : (((2^s:Nat):Int)-1)*p.diff r 1 i=B-b := by
  have pos : 0<((2^s:Nat):Int)-1 := by have := same.large; omega
  have left (k : Nat) : p.diff r 1 (k+1)=((2^s:Nat):Int)*p.diff r 1 k-(B-b) := by
    have w := p.transport r p.pos k
    have e : p.diff r 0 k=0 := by rw [diff,(p.root k).1,(r.root k).1,Int.sub_self]
    rw [same.equal,u.record.first,e,Int.add_zero,Int.mul_one] at w
    exact w
  apply Int.le_antisymm
  · obtain ⟨k,h⟩ := (p.wraps r 1).high H.pos
    have := Int.mul_le_mul_of_nonneg_left (h i) (Int.le_of_lt pos)
    have := h (k+1)
    rw [left] at this
    grind
  · obtain ⟨k,h⟩ := (p.wraps r 1).low H.pos
    have := Int.mul_le_mul_of_nonneg_left (h i) (Int.le_of_lt pos)
    have := h (k+1)
    rw [left] at this
    grind

def flow (lt : b<B) (same : Fixed H s) : Flow (2^s) g d (B-b) where
  pos := Int.sub_pos_of_lt lt
  large := same.large
  groups := H.pos
  depth := p.pos
  x := p.diff r
  empty i := by rw [diff,(p.root i).1,(r.root i).1,Int.sub_self]
  first := p.first r same
  cyclic j i _ := p.wraps r j i
  step j i dep := by
    rw [p.transport r dep,same.equal]
    exact ⟨-u.record.L j i,by grind⟩

def delta (j i t : Nat) := p.q j i t-r.q j i t

theorem entry (dep : j<d) (i : Nat) :
    p.delta r j i 0=p.diff r (j+1) i+p.diff r j i+(B-b)*(u.f j i-u.e (j+1) i) := by
  unfold delta diff
  rw [(p.grow j i dep).2.2.2.2,(r.grow j i dep).2.2.2.2]
  grind

theorem next (dep : j<d) (i : Nat) {t : Nat} (h : t<H.s i) :
    p.delta r j i (t+1)=2*p.delta r j i t-(B-b)*(u.c (j+1) i t+u.r j i t) := by
  unfold delta
  rw [(p.plain j i t dep h).2.2.2.2.2,(r.plain j i t dep h).2.2.2.2.2]
  grind

theorem exit (dep : j<d) (i : Nat) :
    p.delta r j i (H.s i)=p.diff r (j+1) (i+1)+(B-b)*u.f j (i+1) := by
  rw [delta,diff,p.close j i dep,r.close j i dep]
  grind

theorem growPoint (dep : j<d) {i : Nat} (bad : u.e (j+1) i≠u.f j i) :
    B-b ∣ p.diff r (j+1) i := by
  rw [diff,p.shifted dep bad,r.shifted dep bad]
  exact ⟨u.e (j+1) i,by grind⟩

theorem point (dep : j<d) {i t : Nat} (h : t<H.s i) (bad : u.c (j+1) i t≠u.r j i t) :
    p.delta r j i t=B-b := by
  rw [delta,p.rim dep h bad,r.rim dep h bad]
  omega

end Actual
end Cadence.Uniform
