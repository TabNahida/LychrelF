import MomentSum

/-! Three independent paths read the same string of opposite sums. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

abbrev Triple := Nat × Nat × Nat
abbrev Move := Nat → Nat → List Nat

def cart (xs ys zs : List Nat) :=
  xs.flatMap fun i => ys.flatMap fun j => zs.map fun k => (i,j,k)

def advance (m : Move) (u : Triple) (q : Nat) :=
  cart (m u.1 q) (m u.2.1 q) (m u.2.2 q)

def mul3 (f : Nat → Nat) (u : Triple) := f u.1 * (f u.2.1 * f u.2.2)

def paths (m : Move) : List Nat → Nat → Nat
  | [], _ => 1
  | q::qs, i => add (m i q) (paths m qs)

def mass3 (m : Move) (qs : List Nat) (u : Triple) :=
  bill qs * mul3 (paths m qs) u

theorem tensor (f : Nat → Nat) (xs ys zs : List Nat) :
    add (cart xs ys zs) (mul3 f)=add xs f * (add ys f * add zs f) := by
  simp only [cart,nest,add_map,mul3,left,right]

theorem push3 (m : Move) (u : Triple) (q : Nat) (qs : List Nat) :
    mass3 m (q::qs) u=fee q * add (advance m u q) (mass3 m qs) := by
  change bill (q::qs) * _ =
    fee q * add (advance m u q) (fun t => bill qs * mul3 (paths m qs) t)
  rw [bill,Nat.mul_assoc,left,advance,tensor]
  rfl

def stage (m : Move) (n : Nat) (u : Triple) := add (profiles n) (fun qs => mass3 m qs u)

def act (m : Move) (u : Triple) (f : Triple → Nat) :=
  add alphabet fun q => fee q * add (advance m u q) f

theorem recurse (m : Move) (n : Nat) (u : Triple) :
    stage m (n+1) u=act m u (stage m n) := by
  rw [stage,profiles,nest,act]
  apply add_eq
  intro q _
  simp only [add_map,push3,left]
  exact congrArg (fee q * ·) (swap _ _ (mass3 m))

def valid (m : Move) (ok : Triple → Bool) (v : Triple → Nat) (u : Triple) :=
  decide (1≤v u) && (alphabet.all fun q => (advance m u q).all ok) &&
    decide (act m u v ≤ charge*v u)

def verified (m : Move) (ok : Triple → Bool) (v : Triple → Nat) :=
  ∀ u, ok u=true → valid m ok v u=true

theorem controlled {m : Move} {ok : Triple → Bool} {v : Triple → Nat}
    (proof : verified m ok v) (n : Nat) (u : Triple) (h : ok u=true) :
    stage m n u≤charge^n * v u := by
  induction n generalizing u with
  | zero =>
    have pos := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (proof u h)).1
    rw [Nat.pow_zero,Nat.one_mul]
    exact (of_decide_eq_true pos.1 : 1≤v u)
  | succ n ih =>
    have k := proof u h
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at k
    rw [recurse,Nat.pow_succ,Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ k.2)
    rw [act,act,← left]
    apply add_le
    intro q e
    rw [Nat.mul_left_comm (charge^n),← left _ _ (charge^n)]
    exact Nat.mul_le_mul_left _ (add_le (fun t l => ih t (k.1.2 q e t l)))

theorem cubic {m : Move} {ok : Triple → Bool} {v : Triple → Nat}
    (proof : verified m ok v) (n i : Nat) (h : ok (i,i,i)=true) :
    add (profiles n) (fun qs => bill qs * paths m qs i^3) ≤ charge^n * v (i,i,i) := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (controlled proof n _ h)
  apply add_eq
  intro qs _
  simp [mass3,mul3,Nat.pow_succ,Nat.mul_assoc]

#print axioms cubic
end DecimalMoment
