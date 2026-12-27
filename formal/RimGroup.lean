/-! Two successive rows of an alternating exterior.
The indices of a panel increase inwards and forwards in time. -/
namespace Rim
set_option maxHeartbeats 4800000

structure Side where
  c : Int
  r : Int
  e : Int
  z : Int

def Side.ok (a : Side) (b : Int) : Prop :=
  0 ≤ a.c ∧ a.c ≤ 1 ∧ 0 ≤ a.r ∧ a.r ≤ 1 ∧ 0 ≤ a.e ∧ a.e ≤ 1 ∧
  -1 ≤ a.z ∧ a.z < b

def empty : Side := ⟨0,0,0,0⟩

def cost (b v : Int) := if v = 0 then 0 else b

/-- The ordinary output has sum s. The next temporal group receives
the low digit of the overflowing output and the buffered high digit. -/
def Group (b : Int) (a d : Side) (q s f u : Int) : Prop :=
  a.ok b ∧ d.ok b ∧ 0 ≤ f ∧ f ≤ 1 ∧ 0 ≤ q ∧ q ≤ 2*b-2 ∧
  0 ≤ q+a.c-cost b d.c ∧ q+a.c-cost b d.c < b ∧
  0 ≤ q+d.r-cost b a.r ∧ q+d.r-cost b a.r < b ∧
  s = q+a.c-cost b d.c+(q+d.r-cost b a.r) ∧
  0 ≤ s+a.e-cost b d.e ∧ s+a.e-cost b d.e < b ∧
  0 ≤ a.z+f ∧ a.z+f < b ∧
  u = s+a.e-cost b d.e+(a.z+f) ∧ d.z = s-cost b f

/-- A finite path of radial layers. Only the first needs leading ones.
Closed walks can always be extended around their cycle to depth four. -/
structure Panel (b : Int) (g : Nat) where
  size : 5 ≤ b
  len : Nat
  depth : 4 ≤ len
  count : 0 < g
  a : Nat → Nat → Side
  q : Nat → Nat → Int
  s : Nat → Nat → Int
  f : Nat → Nat → Int
  step : ∀ j i, j < len → Group b (a j i) (a (j+1) i) (q j i) (s j i) (f j i) (q j (i+1))
  start : ∀ i, a 0 i = empty
  lead : ∀ i, f 0 i = 1
  seam : ∀ j, a j g = a j 0
  cycle : ∀ j, q j g = q j 0

variable {b q s f u : Int} {a d : Side} {g : Nat}

theorem Group.bounds (h : Group b a d q s f u) :
    a.ok b ∧ d.ok b ∧ 0 ≤ f ∧ f ≤ 1 ∧ 0 ≤ q ∧ q ≤ 2*b-2 ∧
    (a.r = 0 → q < b) ∧ (a.r = 1 → b-1 ≤ q) := by
  unfold Group Side.ok at h
  unfold cost at h
  unfold Side.ok
  omega

theorem Group.split (h : Group b a d q s f u) (hb : 5 ≤ b) :
    (f-d.e = 1 → a.e = 0 ∧ d.z = -1 ∧ u = b+a.z) ∧
    (f-d.e = -1 → a.e = 1 ∧ d.z = b-1 ∧ u = a.z) ∧
    (d.z = -1 → d.e = 0 → f-d.e = 1) ∧ (d.z = b-1 → d.e = 1 → f-d.e = -1) := by
  unfold Group Side.ok cost at h
  split at h <;> split at h <;> split at h <;> split at h <;> omega

theorem Group.beginning (h : Group b empty d q s 1 u) (_hb : 5 ≤ b) (hu : u < b) :
    q ≤ b-1 ∧ u = 2*q+d.r-(b-1) ∧ d.c = 0 ∧ d.e = 1 ∧ d.z = u-1 := by
  unfold Group Side.ok empty cost at h
  simp only [ite_eq_left] at h
  split at h <;> split at h <;> omega

theorem Group.noHigh (h : Group b a d q s f u) (hb : 5 ≤ b)
    (z : a.z = b-2) (c : a.c = 0) (r : a.r = 0) (e : a.e = 1) (prev : b-2 ≤ q) (low : u < b) :
    False := by
  unfold Group Side.ok cost at h
  simp only [r, ite_eq_left] at h
  split at h <;> split at h <;> split at h <;> omega

theorem Group.after (h : Group b a d q s f u) (_hb : 5 ≤ b)
    (z : a.z = b-3) (c : a.c = 0) (r : a.r = 1) (e : a.e = 1) (hi : b-1 ≤ u) :
    d.c = 1 ∧ f = d.e ∧ 0 ≤ d.z ∧ d.z < b-1 := by
  unfold Group Side.ok cost at h
  simp only [r, ite_eq_right (by decide : (1:Int) ≠ 0)] at h
  split at h <;> split at h <;> split at h <;> omega

end Rim
