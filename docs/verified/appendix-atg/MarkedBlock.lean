/-!
A marked closed-walk flattening. Separate the rows and columns by
the ordered pair of vertices at the two seams. Within one block the
entry is one just when at least one half contains a marked occurrence.
-/
namespace Marked

structure Block where
  p : Bool  -- plain left path
  q : Bool  -- marked left path
  x : Bool  -- plain right path
  y : Bool  -- marked right path

namespace Block
def left (a : Block) (i : Bool) := if i then a.q else a.p
def right (a : Block) (j : Bool) := if j then a.y else a.x
def positive (a : Block) := (a.p && a.y) || (a.q && (a.x || a.y))
def full (a : Block) := a.p && a.q && a.x && a.y
def rank (a : Block) := a.positive.toNat + a.full.toNat

/-- Keep a marked row whenever it is nonzero. Keep a plain row if it
    contributes an additional row type. -/
def plain (a : Block) := a.p && a.y && (!a.q || a.x)
def marked (a : Block) := a.q && (a.x || a.y)
def keep (a : Block) (i : Bool) := if i then a.marked else a.plain
def rep (a : Block) (i : Bool) := i || (!a.plain && a.marked)

theorem count (a : Block) :
    a.plain.toNat + a.marked.toNat = a.rank := by
  obtain ⟨p,q,x,y⟩ := a
  cases p <;> cases q <;> cases x <;> cases y <;> decide +kernel

theorem origin (a : Block) (i : Bool) (h : a.keep i = true) : a.left i = true := by
  cases i <;> simp [keep,marked,plain,left] at * <;> grind

theorem cover (a : Block) (i : Bool) (h : a.left i = true) :
    (∀ j, a.right j = true → (i || j) = false) ∨
    (a.keep (a.rep i) = true ∧ ∀ j, a.right j = true → (i || j) = (a.rep i || j)) := by
  obtain ⟨p,q,x,y⟩ := a
  cases p <;> cases q <;> cases x <;> cases y <;> cases i <;>
    simp [keep,left,right,rep,marked,plain,Bool.forall_bool] at *

theorem paired (a : Block) (h : a.plain = true) (g : a.marked = true) :
    a.x = true ∧ a.y = true := by
  simp [plain,marked] at h g
  grind

/-- Outer products of two independent 0/1 row types can be tested
using addition and zero alone. This also covers characteristic two. -/
def evaluate {K : Type} (a : Block) (z : K) (add : K → K → K) (c : Bool → K) (j : Bool) :=
  let tail := if a.marked then add (c true) z else z
  if a.plain && j then add (c false) tail else tail

theorem independent {K : Type} (a : Block) (z : K) (add : K → K → K)
    (zero : ∀ u, add u z = u) (c : Bool → K)
    (vanish : ∀ j, a.right j = true → a.evaluate z add c j = z) :
    ∀ i, a.keep i = true → c i = z := by
  have m : a.marked = true → c true = z := by
    intro h
    by_cases e : a.x = true
    · have u := vanish false e
      simpa [evaluate,h,zero] using u
    have y : a.y = true := by have := h; simp [marked,e] at this; exact this.2
    have no : a.plain = false := Bool.eq_false_iff.mpr (fun v => e (a.paired v h).1)
    have u := vanish true y
    simpa [evaluate,h,no,zero] using u
  intro i s
  cases i with
  | true => exact m s
  | false =>
    change a.plain = true at s
    have y : a.y = true := by have := s; simp [plain] at this; grind
    have u := vanish true y
    by_cases h : a.marked = true
    · simpa [evaluate,h,s,m h,zero] using u
    · simpa [evaluate,h,s,zero] using u

#print axioms Marked.Block.count
#print axioms Marked.Block.cover
#print axioms Marked.Block.independent
end Block
end Marked
