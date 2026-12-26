import EndStep

/-!
Check whole loops. For any finite number of rounds, growing the initial
padding suffices to keep the same specified number of digits on both
ends throughout all returns, including the intermediate returns.
-/
namespace EndFrames
open Coded

deriving instance DecidableEq for Row

structure Action where
  g : Nat
  r : Nat
  d : Nat
  next : Row

structure Change extends Action where
  gap : W

def chain (first : Row) : Row → List Action → Bool
  | p,[] => decide (p = first)
  | p,e::es => decide (free p e.next e.g e.r e.d) && chain first e.next es

def check (first : Row) (target : W) : Row → W → List Change → Bool
  | p,x,[] => decide (p = first ∧ x = target)
  | p,x,e::es =>
    decide (link p e.next e.g e.r e.d) &&
    decide (middle x e.gap e.g e.r e.d) && check first target e.next e.gap es

def Loop (p : Row) (h : Nat) : Prop :=
  ∀ k z, ∃ y, iterate ten (num p (k+h) z) h = num p k y

variable {first p : Row} {h : Nat}

theorem run {es : List Action} (path : chain first p es = true) (k : Nat) (z : W) :
    ∃ y, iterate ten (num p (k+es.length) z) es.length = num first k y := by
  induction es generalizing p z with
  | nil =>
    simp only [chain,decide_eq_true_eq] at path
    subst p
    exact ⟨z,rfl⟩
  | cons a es ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
    obtain ⟨z',eq⟩ := freeStep path.1 (k+es.length) z
    rw [List.length_cons,Nat.add_succ,iterate,eq]
    exact ih path.2 z'

theorem period {es : List Action} (path : chain p p es = true) :
    Loop p es.length := run path

theorem times (hp : Loop p h) (k n : Nat) (z : W) :
    ∃ y, iterate ten (num p (k+n*h) z) (n*h) = num p k y := by
  induction n generalizing z with
  | zero => exact ⟨z,by simp [iterate]⟩
  | succ n ih =>
    obtain ⟨x,e⟩ := hp (k+n*h) z
    rw [Nat.succ_mul,← Nat.add_assoc,
      show n*h+h = h+n*h by omega,iterate_sum,e]
    exact ih x

theorem many (leg : p.good) (hp : Loop p h) (k n : Nat) (z : W) :
    let x := num p (k+n*h) z
    0 < x ∧ ∀ j, j ≤ n → Agree k x (Ordinary.orbit 10 x (j*h)) := by
  refine ⟨(actual leg _ _).1,?_⟩
  intro j hj
  have eq : k+n*h = k+(n-j)*h+j*h := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right h hj
    omega
  obtain ⟨u,e⟩ := times hp (k+(n-j)*h) j z
  rw [← eq] at e
  rw [Ordinary.orbit_eq ten,e]
  obtain ⟨x,a⟩ := more p k (n*h) z
  obtain ⟨y,b⟩ := more p k ((n-j)*h) u
  change Agree k (value (word ..)) (value (word ..))
  rw [a,b]
  exact agreement leg k 0 x y

theorem follow {es : List Change} {x y : W} (path : check first y p x es = true)
    (k : Nat) : iterate ten (num p k x) es.length = num first k y := by
  induction es generalizing p x with
  | nil =>
    simp only [check,decide_eq_true_eq] at path
    rw [path.1,path.2]; rfl
  | cons e es ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at path
    rw [List.length_cons,iterate,transition path.1.1 path.1.2]
    exact ih path.2

theorem fixed {es : List Change} {x y : W} (leg : p.good)
    (path : check p y p x es = true) (k : Nat) :
    0 < num p k x ∧ Agree k (num p k x) (Ordinary.orbit 10 (num p k x) es.length) := by
  rw [Ordinary.orbit_eq ten,follow path]
  exact ⟨(actual leg _ _).1,agreement leg k 0 _ _⟩

end EndFrames
