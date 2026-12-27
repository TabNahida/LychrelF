import DyadicGap

/-!
Exact two-sided columns through four opposite pairs. Each lane keeps
the two carry words entering the pair and the two leaving the pair.
A block ends at the first increase in length.
-/
namespace FourPair
open EndpointGrowth DyadicGap
set_option maxHeartbeats 1800000
variable {b t A F H D k l j m i n h o x y z : Nat}

def Out (b s c : Nat) : Prop :=
  (c=0 ∧ s<b) ∨ (c=1 ∧ b≤s)

def Gate (b x k l j m : Nat) : Prop :=
  x+1<2*b ∧ l≤1 ∧ j≤1 ∧ Out b (x+j) k ∧ Out b (x+l) m

/-- k is sent to the next high column. l comes from the previous low
column. j comes from the interior and m goes to the interior. -/
def Cell (b x y k l j m : Nat) : Prop :=
  Gate b x k l j m ∧ y+b*k+b*m=2*x+j+l

theorem Gate.bits (a : Gate b x k l j m) :
    k≤1 ∧ l≤1 ∧ j≤1 ∧ m≤1 := by unfold Gate Out at a;omega

theorem Cell.bits (a : Cell b x y k l j m) :
    k≤1 ∧ l≤1 ∧ j≤1 ∧ m≤1 := a.1.bits

theorem Cell.below (a : Cell b x y k l j m) :
    2*x ≤ y+2*b ∧ y≤2*x+2 := by
  have := a.bits
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
    simp only [Cell,Nat.mul_zero,Nat.mul_one] at a <;> omega

theorem Cell.valid (a : Cell b x y k l j m) : y+1<2*b := by
  have := a.bits
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
    simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at a <;> omega

inductive Lane (b : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (x : Nat) : Lane b x x 0 0 0 0 0
  | snoc {x y z t A F H D k l j m : Nat} :
      Lane b x y t A F H D → Cell b y z k l j m →
      Lane b x z (t+1) (2*A+k) (2*F+l) (2*H+j) (2*D+m)

theorem Lane.bounds (w : Lane b x y t A F H D) :
    A<2^t ∧ F<2^t ∧ H<2^t ∧ D<2^t := by
  induction w with
  | nil => simp
  | snoc _ e ih =>
    have := e.bits
    rw [Nat.pow_succ]
    omega

theorem Lane.last (w : Lane b x z (t+1) A F H D) :
    ∃ y a f h d k l j m, Lane b x y t a f h d ∧ Cell b y z k l j m ∧
      A=2*a+k ∧ F=2*f+l ∧ H=2*h+j ∧ D=2*d+m := by
  cases w with
  | snoc r e => exact ⟨_,_,_,_,_,_,_,_,_,r,e,rfl,rfl,rfl,rfl⟩

theorem Lane.deficit (w : Lane b x y t A F H D) : 2*b ≤ y+(2*b-x)*2^t := by
  induction w with
  | nil => simp;omega
  | snoc _ e ih =>
    have := e.below
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

structure Rim extends Ends where
  u : Nat
  v : Nat

def Valid (b : Nat) (x : Rim) :=
  0<x.s ∧ x.s+1<2*b ∧ x.q+1<2*b ∧ x.u+1<2*b ∧ x.v+1<2*b

variable {X Y Z W : Rim}

inductive Stable (b : Nat) (X Y : Rim) : Prop
  | make (k j l i m h n : Nat) (valid : Valid b X) (next : Valid b Y)
      (flat : Flat b X.toEnds Y.toEnds) (outer : Y.s=2*X.s+k)
      (second : Cell b X.q Y.q k 0 j l)
      (third : Cell b X.u Y.u j l i m)
      (fourth : Cell b X.v Y.v i m h n)

inductive Increase (b : Nat) (X Y : Rim) : Prop
  | make (k j l i m h n o : Nat) (valid : Valid b X) (next : Valid b Y)
      (rise : Rise b X.toEnds Y.toEnds)
      (lo : Out b X.s o)
      (second : Gate b X.q k o j l)
      (third : Gate b X.u j l i m)
      (fourth : Gate b X.v i m h n)
      (u : Y.u+b*k+b*m=X.q+j+(X.u+l))
      (v : Y.v+b*j+b*n=X.u+i+(X.v+m))
      (carry : b≤X.s+k) (outer : Y.s+b*o=1+X.s)
      (inner : Y.q+b+b*l=X.s+k+(X.q+o))

inductive Strip (b : Nat) (X Z : Rim) (t : Nat) : Prop
  | make (A H D I J K M : Nat) (start : Valid b X) (finish : Valid b Z)
      (run : Run b X.toEnds Z.toEnds t)
      (outer : Z.s=X.s*2^t+A)
      (second : Lane b X.q Z.q t A 0 H D)
      (third : Lane b X.u Z.u t H D I J)
      (fourth : Lane b X.v Z.v t I J K M)

theorem Strip.empty (v : Valid b X) : Strip b X X 0 :=
  .make 0 0 0 0 0 0 0 v v (.done _) (by simp) (.nil _) (.nil _) (.nil _)

theorem Run.snoc {a u v : Ends} (w : Run b a u t) (e : Flat b u v) :
    Run b a v (t+1) := by
  induction w with
  | done => exact .step e (.done _)
  | step first _ ih => exact .step first (ih e)

theorem Strip.snoc (w : Strip b X Y t) (e : Stable b Y Z) :
    Strip b X Z (t+1) := by
  cases w with
  | make A H D I J K M v _ r s q u d =>
    cases e with
    | make k j l i m h n _ valid f p q' u' d' =>
      refine .make (2*A+k) _ _ _ _ _ _ v valid (Run.snoc r f) ?_
        (q.snoc q') (u.snoc u') (d.snoc d')
      rw [Nat.pow_succ]
      grind

theorem Strip.gap (w : Strip b X Z t) : Run b X.toEnds Z.toEnds t := by
  cases w;assumption

theorem Increase.rise (e : Increase b X Y) : Rise b X.toEnds Y.toEnds := by
  cases e;assumption

def Block (b : Nat) (X Y : Rim) (t : Nat) : Prop :=
  ∃ Z, Strip b X Z t ∧ Increase b Z Y

theorem Block.ends (w : Block b X Y t) :
    Valid b X ∧ Valid b Y ∧ Y.q<b+Y.s := by
  obtain ⟨Z,g,e⟩ := w
  have := e.rise.1.2.2.1
  cases g;cases e;exact ⟨by assumption,by assumption,this⟩

end FourPair
