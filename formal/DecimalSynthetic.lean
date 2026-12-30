import SyntheticBounds

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable {L cut : Int → R} {len mahler : Int → Int → R} {a b : Int} {n : Nat}

theorem pos (p : 0<n) : 0<(n:R) := by
  cases n with
  | zero => omega
  | succ n => rw [Semiring.natCast_succ];grind

theorem remove_pos {a b x : R} (p : 0<x) (h : x*a<x*b) : a<b := by
  apply Classical.byContradiction
  intro e
  have z := OrderedRing.mul_le_mul_of_nonneg_left (show b≤a by grind) (show 0≤x by grind)
  grind

theorem divide_sandwich {x y r z : R} (p : 0<z)
    (h : x<z*r) (t : z*r<y) {e : R} (w : y-x<e) :
    x/z<r ∧ r<y/z ∧ y/z-x/z<e/z := by
  have f := Field.mul_inv_cancel (a:=z) (by grind)
  have k (v : R) : z*(v/z)=v := by rw [Field.div_eq_mul_inv];grind
  refine ⟨remove_pos p ?_,remove_pos p ?_,remove_pos p ?_⟩
  · rw [k];exact h
  · rw [k];exact t
  rw [show z*(y/z-x/z)=z*(y/z)-z*(x/z) by grind,k,k,k]
  exact w

def normalized (L cut : Int → R) (n : Nat) (m : Int) := cut m*L 2/(n:R)

theorem quantitative (g : Gaussian L cut) (l : LogLaw L)
    (s : SAC len mahler) (j : Jensen L mahler) (p : 0<n) :
    normalized L cut n (N n)<len A B ∧ len A B<normalized L cut n (K n) ∧
    normalized L cut n (K n)-normalized L cut n (N n)<L 2/(n:R) := by
  obtain ⟨x,y,w⟩ := compare_cuts g l s j p
  exact divide_sandwich (pos p) x y w

def Unbounded (R : Type) [Field R] [LT R] :=
  ∀ r e : R, 0<e → ∃ k : Nat, r<(k:R)*e

theorem eventually_small (ar : Unbounded R) (x e : R) (p : 0<e) :
    ∃ m : Nat, 0<m ∧ ∀ n : Nat, m≤n → x/(n:R)<e := by
  obtain ⟨k,r⟩ := ar x e p
  refine ⟨k+1,by omega,?_⟩
  intro n h
  have q : (0:R)<(n:R) := pos (by omega)
  apply remove_pos q
  have t := Field.mul_inv_cancel (a:=(n:R)) (by grind)
  have d : (k:R)≤(n:R) := by
    conv => rhs; rw [show n=k+(n-k) by omega,Semiring.natCast_add]
    grind
  have b := OrderedRing.mul_le_mul_of_nonneg_right d (show 0≤e by grind)
  rw [Field.div_eq_mul_inv,show (n:R)*(x*(n:R)⁻¹)=x by grind]
  grind

/-- A conditional comparison with explicit external hypotheses. No
analytic or categorical result has been added as a Lean axiom. -/
theorem limit (g : Gaussian L cut) (l : LogLaw L)
    (s : SAC len mahler) (j : Jensen L mahler) (ar : Unbounded R) :
    ∀ e : R, 0<e → ∃ m : Nat, 0<m ∧ ∀ n : Nat, m≤n →
      len A B-e<normalized L cut n (N n) ∧ normalized L cut n (N n)<len A B ∧
      len A B<normalized L cut n (K n) ∧ normalized L cut n (K n)<len A B+e := by
  intro e p
  obtain ⟨m,h,r⟩ := eventually_small ar (L 2) e p
  refine ⟨m,h,?_⟩
  intro n w
  have := r n w
  have := quantitative g l s j (show 0<n by omega)
  grind

/-- The orders are proved in the Laurent quotient before applying
the comparison. Each sign yields its own cyclic residue system. -/
theorem bridge (g : Gaussian L cut) (l : LogLaw L)
    (s : SAC len mahler) (j : Jensen L mahler) (p : 0<n) :
    Term.Index (Term.root^n-1) (N n) ∧ Term.Index (Term.root^n+1) (K n) ∧
    normalized L cut n (N n)<len A B ∧ len A B<normalized L cut n (K n) ∧
    normalized L cut n (K n)-normalized L cut n (N n)<L 2/(n:R) :=
  ⟨Term.periodic p,Term.antiperiodic p,quantitative g l s j p⟩

end DecimalSynthetic
