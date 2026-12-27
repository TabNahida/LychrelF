import BitInterior

/-! At an alternating low word, mark the state 3 at low zero
or state 0 at low one. In a four-copy walk the total number of
marks across successive columns is exactly one. -/
namespace Ribbon.Binary
open Overlap Farey
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
variable {u v w m i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

def tag (x s : Nat) : Nat := if x=0 then (if s=3 then 1 else 0) else (if s=0 then 1 else 0)

theorem tagRule : ∀ x y : Fin 2,∀ a b : State,delta a b≠0 → go x y a<4 → go x y b<4 →
    tag x a+tag x b+(tag (1-x.val) (go x y a)+tag (1-x.val) (go x y b))=
      if x=y then 1 else 0 := by decide +kernel

theorem endRule : ∀ x y : Fin 2,∀ a b c : State,
    delta a b≠0 → delta b c=delta a b → go x y a<4 → go x y b<4 → go x y c<4 →
    tag x a=tag x c := by decide +kernel

theorem twiceFirst (t : Twice X Y S w) (pos : 0<w) (z : Reads X Y S (w+w+1)) :
    go (X 0) (Y 0) (S 0)<4 ∧ go (X 0) (Y 0) (S w)<4 ∧ go (X 0) (Y 0) (S (w+w))<4 := by
  obtain ⟨a,b⟩ := t.double 0 (by omega)
  have k := z (w+w) (by omega)
  rw [t.px w,t.py w] at k
  have x : X w=X 0 := by simpa using t.px 0
  have y : Y w=Y 0 := by simpa using t.py 0
  rw [x,y] at k;rw [Nat.zero_add] at b
  rw [a,b,k];exact ⟨Fin.isLt _,Fin.isLt _,Fin.isLt _⟩

theorem alternatingStep (p : Primitive X 2) (dx : Digits 2 X)
    (i : Nat) (odd : v%2=1) : X (i+v)=1-X i := by
  have a := cycleTwo p.1 i
  have b := cycleTwo p.1 (i+v)
  have e := unequalTwo p
  have := dx 0;have := dx 1
  by_cases k : i%2=0
  · rw [a,b,k,show (i+v)%2=1 by omega];omega
  rw [a,b,show i%2=1 by omega,show (i+v)%2=0 by omega];omega

def markAt (X : Word) (S : Nat → State) (i : Nat) := tag (X i) (S i)

def weight (X : Word) (S : Nat → State) (w i : Nat) :=
  markAt X S i+markAt X S (i+w)

theorem twoMarks (p : Primitive X 2) (t : Twice X Y S w) (d : diff S w 0≠0) (l : i<w) :
    weight X S w i+weight X S w (i+1)=if X i=Y i then 1 else 0 := by
  obtain ⟨a,b⟩ := t.double i (by omega)
  have e := tagRule ⟨_,t.dx i⟩ ⟨_,t.dy i⟩ _ _ (t.separate d i (by omega))
    (by rw [a];exact Fin.isLt _) (by rw [b];exact Fin.isLt _)
  rw [a,b] at e
  unfold weight markAt
  rw [t.px i,t.px (i+1),alternatingStep p t.dx i (by decide : 1%2=1)]
  simpa using e

def count4 (X : Word) (S : Nat → State) (v i : Nat) :=
  weight X S (2*v) i+weight X S (2*v) (i+v)

theorem markStep (odd : v%2=1) (p : Primitive X 2) (q : Period Y v)
    (t : Twice X Y S (2*v)) (d : diff S (2*v) 0≠0) (l : i<v) :
    count4 X S v i+count4 X S v (i+1)=1 := by
  have a := twoMarks p t d (by omega : i<2*v)
  have b := twoMarks p t d (by omega : i+v<2*v)
  rw [q,alternatingStep p t.dx i odd,show i+v+1=i+1+v by omega] at b
  have := t.dx i;have := t.dy i
  unfold count4
  split at a <;> split at b <;> omega

theorem oddWalk (odd : v%2=1) (p : Primitive X 2) (q : Period Y v)
    (t : Twice X Y S (2*v)) (d : diff S (2*v) 0≠0)
    (extra : Reads X Y S (2*v+2*v+1)) : False := by
  have e := t.shift (2*v) (by omega)
  rw [sig,ite_eq_left (by omega : (2*v)%2=0)] at e
  have d0 := d
  simp only [diff,Nat.zero_add] at d0 e
  obtain ⟨a,b,c⟩ := twiceFirst t (by omega) extra
  have z := endRule ⟨_,t.dx 0⟩ ⟨_,t.dy 0⟩ _ _ _ d0 e a b c
  dsimp only at z
  have same : count4 X S v 0=count4 X S v v := by
    have x : X (2*v)=X 0 := by simpa using t.px 0
    unfold count4 weight markAt
    simp only [Nat.zero_add,show v+v=2*v by omega,t.px (2*v),x]
    omega
  have val (i) (l : i≤v) :
      if i%2=0 then count4 X S v i=count4 X S v 0
      else count4 X S v i+count4 X S v 0=1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have g := markStep odd p q t d (by omega : i<v)
      have j := ih (by omega)
      split at j <;> split <;> omega
  have h := val v (by omega)
  rw [ite_eq_right (by omega)] at h;omega

#print axioms oddWalk
end Ribbon.Binary
