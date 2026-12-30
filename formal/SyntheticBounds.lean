import SyntheticClosure

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable {L cut : Int → R} {len mahler : Int → Int → R} {a b : Int} {n : Nat}

/-- Only algebraic properties of a logarithm enter the comparison. -/
structure LogLaw (L : Int → R) : Prop where
  mono : ∀ a b, 0<a → a<b → L a<L b
  mul : ∀ a b, 0<a → 0<b → L (a*b)=L a+L b

theorem LogLaw.power (h : LogLaw L) (r : 0<a) (n : Nat) :
    L (a^n)=(n:R)*L a := by
  induction n with
  | zero =>
    have u := h.mul 1 1 (by decide) (by decide)
    rw [Int.one_mul] at u
    rw [Int.pow_zero,Semiring.natCast_zero]
    grind
  | succ n ih =>
    rw [Int.pow_succ,h.mul _ _ (Int.pow_pos r) r,ih,Semiring.natCast_succ]
    grind

def diagonalRank (m : Int) := m*m/m

theorem diagonal_rank (p : 0<a) : diagonalRank a=a :=
  Int.mul_ediv_cancel _ (Int.ne_of_gt p)

/-- External input 1. The two-site diagonal case at unit distance,
including the conversion from bits to natural units. -/
def Gaussian (L cut : Int → R) :=
  ∀ m : Int, 0<m → cut m*L 2=L (diagonalRank m)

/-- External input 2. Rank-one, one-axis length for a-bz. -/
def SAC (len mahler : Int → Int → R) :=
  ∀ a b : Int, 0<b → 0<a → len a b=mahler a b

/-- External input 3. The elementary binomial integral, kept separate. -/
def Jensen (L : Int → R) (mahler : Int → Int → R) :=
  ∀ a b : Int, 0<b → b<a → mahler a b=L a

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem gaussian_value (g : Gaussian L cut) (p : 0<a) :
    cut a*L 2=L a := by rw [g _ p,diagonal_rank p]

theorem lengths (l : LogLaw L) (s : SAC len mahler) (j : Jensen L mahler) :
    len A B=L A ∧ len (C*A) (C*B)=(21:R)*L 2+len A B := by
  have h := s A B (by decide) (by decide)
  rw [j A B (by decide) (by decide)] at h
  refine ⟨h,?_⟩
  rw [s _ _ (by decide) (by decide),j _ _ (by decide) (by decide),
    l.mul _ _ (by decide) (by decide),h,C,l.power (by decide)]
  grind

theorem narrow (l : LogLaw L) (p : 0<n) :
    L (N n)<(n:R)*L A ∧ (n:R)*L A<L (K n) ∧ L (K n)-L (N n)<L 2 := by
  obtain ⟨x,y,z,t⟩ := Term.bracket p
  have h := l.mono _ _ x y
  have k := l.mono _ _ (by omega) z
  have r := l.mono _ _ (by omega) t
  rw [l.power (by decide)] at h k
  rw [l.mul _ _ (by decide) x] at r
  grind

theorem compare_cuts (g : Gaussian L cut) (l : LogLaw L)
    (s : SAC len mahler) (j : Jensen L mahler) (p : 0<n) :
    cut (N n)*L 2<(n:R)*len A B ∧ (n:R)*len A B<cut (K n)*L 2 ∧
    cut (K n)*L 2-cut (N n)*L 2<L 2 := by
  have h := Term.bracket p
  rw [gaussian_value g h.1,gaussian_value g (show 0<K n by omega),(lengths l s j).1]
  exact narrow l p

end DecimalSynthetic
