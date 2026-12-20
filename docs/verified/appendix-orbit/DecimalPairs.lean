import DecimalExtremal

/-! If a return attains 2g=p, then the middle digit cannot alternate
    between 3 and 6. Two layers immediately outside the middle suffice. -/
namespace FourPhase
namespace Pairs

structure Side where
  c : Nat
  h : Nat
  b : Nat
  w : Nat

def Alt (u : Nat) : Prop := u = 3 ∨ u = 6
def Near (i : Side) (u : Nat) : Prop :=
  i.c = u/5 ∧ i.h = u/5 ∧ i.b ≤ 1 ∧ i.w+i.b = u+1
def Stable (i : Side) (u : Nat) : Prop :=
  Near i u ∧ i.b + u/5 = 1
def Step (o i : Side) (q s : Nat) : Prop :=
  ∃ t, Same o.c o.h i.c i.h q t ∧ Last o.b o.w i.b i.w t s

theorem predecessor {o i : Side} {q s u : Nat} (a : Alt u)
    (z : Stable i u) (v : Step o i q s) :
    q = 2*u ∧ (s = 2*u → Near o u) := by
  obtain ⟨t,⟨_,_,_,x,y,_,_,_,_,_⟩,⟨_,_,h,l,r,_,_,_,_,_,_,_⟩⟩ := v
  unfold Stable Near at z
  unfold Near
  rcases a with rfl|rfl <;> omega

theorem previous {o i : Side} {q s u : Nat} (a : Alt u)
    (z : Near i u) (v : Step o i q s) : u ≤ s+1 ∧ s ≤ u+10 := by
  obtain ⟨n,_,⟨_,_,h,l,r,_,_,_,_,_,_,_⟩⟩ := v
  unfold Near at z
  have : h = i.b := by rcases a with h|h <;> omega
  omega

theorem pin {o i w v : Side} {q s t u : Nat} (a : Alt u)
    (prev : Near w u) (now : Near i u) (left : Step v w q s)
    (right : Step o i s t) : Stable i u := by
  refine ⟨now,?_⟩
  have bounds := previous a prev left
  clear left prev
  obtain ⟨n,⟨_,_,_,x,y,_,_,_,_,_⟩,⟨_,_,k,p,z,_,_,_,_,_,_,_⟩⟩ := right
  unfold Near at now
  have h : k = i.b := by rcases a with h|h <;> omega
  have f : o.h = i.c := by rcases a with h|h <;> omega
  rcases a with h|h <;> omega

end Pairs
namespace Tape
open Pairs
variable (r : Tape) (t : Int) {p g : Nat}

def side (t : Int) (j : Nat) : Side :=
  ⟨r.c t j,r.h t j,r.c (t+1) j,r.y (t+2) j+1-r.h (t+1) j⟩

def pinned (j : Nat) : Prop := ∀ t, r.bit t = 0 → Stable (r.side t j) (r.d t)
def near (j : Nat) : Prop := ∀ t, r.bit t = 0 → Near (r.side t j) (r.d t)

theorem pair_step (z : r.Cycle p g) (eq : 2*g = p) (j : Nat) (b : r.bit t = 0) :
    Step (r.side t j) (r.side t (j+1)) (r.q t j) (r.q (t+2) j) := by
  have a := r.ordinary t j b
  have f := r.flip t z eq
  have c := r.overflow (t+1) j (by omega)
  rw [show t+1+1 = t+2 by omega] at c
  exact ⟨_,a,c⟩

theorem pair_period (z : r.Cycle p g) (eq : 2*g = p) (a : Alt (r.d t)) :
    r.d (t+2) = r.d t ∧ r.bit (t+2) = r.bit t := by
  have h := r.advance t
  have k := r.advance (t+1)
  have b := r.flip t z eq
  have c := r.flip (t+1) z eq
  rw [show t+1+1=t+2 by omega] at k c
  rcases a with h|h <;> omega

theorem bulk_pair (a : ∀ t, Alt (r.d t)) : r.pinned r.K := by
  intro u _
  have b := r.advance u
  have c := r.advance (u+1)
  rw [show u+1+1=u+2 by omega] at c
  have := r.steady u (Nat.le_refl _)
  have := r.steady (u+1) (Nat.le_refl _)
  have := (r.middle (u+2) r.K (by unfold K; omega)).2
  unfold Stable Near side
  dsimp
  rcases a u with h|h <;> omega

theorem beside (z : r.Cycle p g) (eq : 2*g = p) (a : ∀ t, Alt (r.d t))
    {j : Nat} (w : r.pinned (j+1)) : r.near j := by
  intro u b
  have v := r.pair_period u z eq (a u)
  have b' : r.bit (u+2) = 0 := v.2.trans b
  have next := (predecessor (a _) (w _ b') (r.pair_step _ z eq j b')).1
  exact (predecessor (a u) (w u b) (r.pair_step _ z eq j b)).2 (by rw [next,v.1])

theorem fix (z : r.Cycle p g) (eq : 2*g = p) (a : ∀ t, Alt (r.d t))
    {j : Nat} (w : r.near (j+1)) : r.pinned (j+1) := by
  intro u b
  have v := r.pair_period (u-2) z eq (a _)
  rw [show u-2+2=u by omega] at v
  have c : r.bit (u-2) = 0 := v.2.symm.trans b
  have left := r.pair_step _ z eq j c
  rw [show u-2+2=u by omega] at left
  have prev := w _ c
  rw [←v.1] at prev
  exact pin (a u) prev (w _ b) left (r.pair_step _ z eq j b)

theorem forbid (z : r.Cycle p g) (eq : 2*g = p) (a : ∀ t, Alt (r.d t)) (j : Nat) :
    ¬ r.near j := by
  induction j with
  | zero =>
    intro n
    have b : ∃ u, r.bit u = 0 := by
      have h := r.flip 0 z eq
      by_cases k : r.bit 0 = 0
      · exact ⟨0,k⟩
      · exact ⟨0+1,by omega⟩
    obtain ⟨u,b⟩ := b
    have h := n u b
    have := r.flip u z eq
    have k := r.inserted (u+1) (show r.bit (u+1) = 1 by omega)
    rw [show u+1+1=u+2 by omega] at k
    have := (r.first (u+1)).1
    unfold Near side at h
    dsimp at h
    rcases (a u) with p|p <;> omega
  | succ i ih =>
    intro n
    exact ih (r.beside z eq a (r.fix z eq a n))

theorem no_alternation (z : r.Cycle p g) (eq : 2*g = p) :
    ¬ (∀ t, Alt (r.d t)) := by
  intro a
  exact r.forbid z eq a r.K (fun t b => (r.bulk_pair a t b).1)

theorem maximal (z : r.Cycle p g) (eq : 2*g = p) : 72 ∣ p ∧ 36 ∣ g := by
  have h := r.divides_eight z eq
  have k : 6 ∣ p ∧ 9 ∣ g := by
    apply Classical.byContradiction
    intro n
    apply r.no_alternation z eq
    intro u
    rcases (r.periodic_digit u z).2.2 with l|l|l
    · exact Or.inl l
    · exact Or.inr l
    · exact False.elim (n l)
  omega

end Tape

theorem Ends.maximal {s : Ends} {p g : Nat} (z : s.Returns p g) :
    2*g ≤ p ∧ (2*g = p → 72 ∣ p ∧ 36 ∣ g) := by
  obtain ⟨r,c⟩ := Ends.necessary z
  exact ⟨r.upper c,r.maximal c⟩

theorem Shape.maximal (s : Shape) {p g : Nat} (z : s.Returns p g) :
    2*g ≤ p ∧ (2*g = p → 72 ∣ p ∧ 36 ∣ g) := Ends.maximal (s.to_ends z)

/-- The only three total growth values left to the finite temporal search. -/
theorem Shape.forty_eight (s : Shape) {g : Nat} (z : s.Returns 48 g) :
    g = 15 ∨ g = 18 ∨ g = 21 := by
  obtain ⟨r,c⟩ := Ends.necessary (s.to_ends z)
  have := (r.periodic_digit 0 c).2.1 (by decide)
  have := r.upper c
  have := r.lower_growth c
  have := r.maximal c
  have := s.no_48
  by_cases v : g = 12
  · exact False.elim (this (v ▸ z))
  omega

#print axioms FourPhase.Pairs.predecessor
#print axioms FourPhase.Pairs.pin
#print axioms FourPhase.Tape.no_alternation
#print axioms FourPhase.Tape.maximal
#print axioms FourPhase.Ends.maximal
#print axioms FourPhase.Shape.maximal
#print axioms FourPhase.Shape.forty_eight
end FourPhase
