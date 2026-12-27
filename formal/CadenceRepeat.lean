import CadenceRoot

/-! A common repeat of the buffered offsets fixes the radix. -/
namespace Cadence
set_option maxHeartbeats 2400000
variable {g d : Nat} {R : Rhythm g} {m : Int}

/-- A linear combination that vanishes in every group still vanishes
after removing its last inward step. -/
theorem retreat {i : Nat} {w x y : Int}
    (e : Vanish m (w-R.a i*(x+y))) (a : Vanish m w) (b : Vanish m x) :
    Vanish m y := by
  have h := a.sub e
  rw [Int.sub_sub_self] at h
  have p : Vanish m (x+y) := Vanish.clear h
  have f := p.sub b
  rwa [show x+y-x=y by omega] at f

namespace Contrast
variable (z : Contrast R m d)

theorem start : ¬ ∀ i, Vanish m (z.x 1 i) := by
  obtain ⟨i,p,q⟩ := z.small
  intro h
  have a := z.whole i 1 (by simpa using h i)
  rw [Int.one_mul] at a
  exact (Int.not_le.mpr q) (Int.le_of_dvd p a)

theorem nonzero {j : Nat} (h : j+1 ≤ d) : ¬ ∀ i, Vanish m (z.x (j+1) i) := by
  induction j with
  | zero => exact z.start
  | succ j ih =>
    intro u
    apply ih (by omega)
    intro i
    exact retreat (Vanish.of_dvd (z.advance (j+1) i (by omega))) (u _) (u _)

theorem apart {s t : Nat} (a : s < t) (b : t ≤ d) :
    ¬ ∀ i, Vanish m (z.x t i - z.x s i) := by
  induction s generalizing t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      intro h
      apply z.nonzero b
      exact fun i => by simpa [z.root] using h i
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      intro h
      apply ih (t:=t) (by omega) (by omega)
      intro i
      apply retreat (R:=R) (i:=i) _ (h (i+1)) (h i)
      apply Vanish.of_dvd
      have e := Int.dvd_sub (z.advance t i (by omega)) (z.advance s i (by omega))
      rw [show z.x (t+1) (i+1) - z.x (s+1) (i+1) -
            R.a i * (z.x (t+1) i - z.x (s+1) i + (z.x t i - z.x s i)) =
            z.x (t+1) (i+1)-R.a i*(z.x (t+1) i+z.x t i) -
            (z.x (s+1) (i+1)-R.a i*(z.x (s+1) i+z.x s i)) by
              simp only [Int.mul_add,Int.mul_sub]; omega]
      exact e

end Contrast

/-- At a single inward step, K and L are the two weighted carry sums
coming from the record. The root value of L is one. -/
structure Record (R : Rhythm g) where
  K : Nat → Nat → Int
  L : Nat → Nat → Int
  first : ∀ i, L 0 i = 1

structure Readout (u : Record R) (b : Int) (d : Nat) where
  z : Nat → Nat → Int
  cycle : ∀ j i, z j (i+g) = z j i
  root : ∀ i, z 0 i = 0
  step : ∀ j i, j < d →
    z (j+1) (i+1) = R.a i*(z (j+1) i+z j i) + u.K j i - b*u.L j i

namespace Readout
variable {u : Record R} {b c : Int} (p : Readout u b d) (q : Readout u c d)

def diff (lt : c < b) (pos : 0 < d) : Contrast R (b-c) d where
  gap := by omega
  depth := pos
  x j i := p.z j i - q.z j i
  cycle j i := by rw [p.cycle,q.cycle]
  root i := by simp [p.root,q.root]
  first i := by
    rw [p.step 0 i pos, q.step 0 i pos, u.first, p.root, q.root]
    simp only [Int.add_zero,Int.mul_one,Int.mul_sub,Nat.reduceAdd]
    omega
  advance j i h := by
    refine ⟨-u.L j i,?_⟩
    rw [p.step j i h, q.step j i h]
    simp only [Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_neg]
    omega

def Repeat (s t : Nat) := ∀ i, p.z s i = p.z t i

theorem rule {s t : Nat} (a : s < t) (h : t ≤ d) (x : p.Repeat s t) (y : q.Repeat s t) :
    b = c := by
  have deny {v w : Int} (l : Readout u v d) (r : Readout u w d)
      (pl : l.Repeat s t) (pr : r.Repeat s t) (lt : w < v) : False := by
    apply (l.diff r lt (by omega)).apart a h
    intro i
    change Vanish _ (l.z t i - r.z t i - (l.z s i - r.z s i))
    rw [pl,pr,Int.sub_self]
    exact Vanish.zero
  exact Int.le_antisymm (Int.le_of_not_gt (deny p q x y)) (Int.le_of_not_gt (deny q p y x))

end Readout
end Cadence
