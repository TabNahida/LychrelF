import RadixShift

/-!
A strip consists of gaps g and intervening heights h. Heights at both
ends are 1. The pair in the center may have height zero. A zero gap
between two zero heights is the only excluded adjacency.
-/
namespace PowerCuts

inductive Strip where
  | tip (g : Nat)
  | add (g h : Nat) (tail : Strip)
  deriving Repr, DecidableEq

namespace Strip

def span : Strip → Nat
  | tip g => g
  | add g h s => g + h + 3 + s.span

def even : Strip → Bool
  | tip _ => false
  | add _ _ s => !s.even

def put (h g : Nat) : Strip → Strip
  | tip a => add a h (tip g)
  | add a d s => add a d (s.put h g)

def flip : Strip → Strip
  | tip g => tip g
  | add g h s => s.flip.put h g

def good (p q : Nat) : Strip → Prop
  | tip g => 0 < p+q+g
  | add g h s => 0 < p+h+g ∧ s.good h q

def fall : Nat → Nat
  | 0 => 1
  | h+1 => h

def gain : Nat → Nat
  | 0 => 0
  | _+1 => 1

def move (p h g : Nat) := g + gain p + gain h - 1

def advance (p q : Nat) : Strip → Strip
  | tip g => tip (move p q g)
  | add g h s => add (move p h g) (fall h) (s.advance h q)

theorem putEven (h g : Nat) (s : Strip) : (s.put h g).even = !s.even := by
  induction s <;> simp_all [put,even]

theorem flipPut (h g : Nat) (s : Strip) : (s.put h g).flip = add g h s.flip := by
  induction s <;> simp_all [put,flip]

theorem flipFlip (s : Strip) : s.flip.flip = s := by
  induction s <;> simp_all [flip,flipPut]

theorem flipEven (s : Strip) : s.flip.even = s.even := by
  induction s <;> simp_all [flip,even,putEven]

theorem moveSwap (p h g : Nat) : move p h g = move h p g := by
  unfold move
  omega

theorem advancePut (p q h g : Nat) (s : Strip) :
    (s.put h g).advance p q = (s.advance p h).put (fall h) (move h q g) := by
  induction s generalizing p <;> simp_all [put,advance]

theorem flipAdvance (p q : Nat) (s : Strip) :
    (s.advance p q).flip = s.flip.advance q p := by
  induction s generalizing p with
  | tip g => simp [advance,flip,moveSwap p q]
  | add g h s ih => simp [advance,flip,ih,advancePut,moveSwap p h]

theorem evenAdvance (p q : Nat) (s : Strip) :
    (s.advance p q).even = s.even := by
  induction s generalizing p <;> simp_all [advance,even]

theorem nextGap (g p h : Nat) :
    0 < fall p + fall h + move p h g := by
  cases p <;> cases h <;> simp [fall,move,gain] <;> omega

theorem nextGood (p q : Nat) (s : Strip) :
    (s.advance p q).good (fall p) (fall q) := by
  induction s generalizing p with
  | tip g => exact nextGap g p q
  | add g h s ih => exact ⟨nextGap g p h,ih h⟩

theorem spanAdvance {p : Nat} {s : Strip} (h : s.good p 1) :
    (s.advance p 1).span = s.span + gain p := by
  induction s generalizing p with
  | tip g =>
    simp [advance,span,move,gain]
  | add g a s ih =>
    rw [advance,span,span,ih h.2]
    have pos := h.1
    cases p <;> cases a <;> simp [move,gain,fall] <;> omega

structure Valid (s : Strip) : Prop where
  mirror : s.flip = s
  pairs : s.even = true
  ok : s.good 1 1

theorem next {s : Strip} (v : s.Valid) : (s.advance 1 1).Valid := by
  refine ⟨by rw [flipAdvance,v.mirror], by rw [evenAdvance,v.pairs], ?_⟩
  have relax (t : Strip) {p q a b : Nat} (l : p ≤ a) (r : q ≤ b) (h : t.good p q) :
      t.good a b := by
    induction t generalizing p a with
    | tip g => simp only [good] at *; omega
    | add g j t ih => exact ⟨by have := h.1; omega,ih (Nat.le_refl _) h.2⟩
  exact relax _ (show fall 1 ≤ 1 by decide) (show fall 1 ≤ 1 by decide) (nextGood _ _ _)

end Strip
end PowerCuts
