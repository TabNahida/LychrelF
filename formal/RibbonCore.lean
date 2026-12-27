import Overlap

/-! Paired periodic output strips. The second word is digit-complemented
so that both ends have the same special digit zero in the extreme case. -/
namespace Ribbon
open Overlap
set_option maxHeartbeats 10000000

abbrev State := Fin 4
def down (p : State) := p.val%2
def up (p : State) := p.val/2

/-- x is the high output digit and y is the complement of the low output.
The high outgoing carry is 1-up(p). The low incoming one is down(p).
The two inequalities put the common input sum in [0, 2b-2]. -/
def Line (b x y : Nat) (p r : State) :=
  x+y+down p+up r=b*(up p+down r) ∧
  y+down p≤b-1+b*down r ∧ b*down r≤b-1+y+down p

def Fit (b : Nat) (X Y : Word) :=
  ∃ c : Nat → State, ∀ i, Line b (X i) (Y i) (c i) (c (i+1))

def Free (b : Nat) (X Y : Word) := ∀ s t, Fit b (Shift X s) (Shift Y t)

def FlatWord (X : Word) := ∀ i, X i=X 0

def bar (b : Nat) (X : Word) : Word := fun i => b-1-X i

variable {b u v i j x y : Nat} {p r : State} {X Y : Word}

theorem upBit (p : State) : up p≤1 := by unfold up; omega
theorem downBit (p : State) : down p≤1 := by unfold down; omega

theorem code (p : State) : p.val=2*up p+down p := by unfold up down; omega

theorem bar_digits (hb : 0<b) (bX : Word) : Digits b (bar b bX) := by
  intro i;unfold bar;omega

theorem bar_period (b : Nat) (px : Period X u) : Period (bar b X) u := by
  intro i;unfold bar;rw [px]

theorem bar_var (dx : Digits b X) (nx : ¬FlatWord X) : ¬FlatWord (bar b X) := by
  intro h
  apply nx
  intro i
  have e := h i
  unfold bar at e
  have := dx i
  have := dx 0
  omega

def opposite (p : State) : State := ⟨3-p.val,by omega⟩

theorem Line.bar' (hb : 2≤b) (dx : x<b) (dy : y<b) (h : Line b x y p r) :
    Line b (b-1-x) (b-1-y) (opposite p) (opposite r) := by
  have d (p : State) : down (opposite p)=1-down p := by unfold down opposite;dsimp;omega
  have e (p : State) : up (opposite p)=1-up p := by unfold up opposite;dsimp;omega
  unfold Line
  rw [d,e,e,d,Nat.mul_add]
  obtain ⟨f,g,k⟩ := h
  rw [Nat.mul_add] at f
  have := upBit p
  have := downBit r
  have := upBit r
  have := downBit p
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one]
  rcases show up p=0 ∨ up p=1 by omega with a|a <;>
    rcases show down r=0 ∨ down r=1 by omega with l|l <;>
    simp only [a,l,Nat.mul_zero,Nat.mul_one] at * <;> omega

theorem Free.bar' (hb : 2≤b) (dx : Digits b X) (dy : Digits b Y) (h : Free b X Y) :
    Free b (bar b X) (bar b Y) := by
  intro s t
  obtain ⟨c,w⟩ := h s t
  exact ⟨fun i => opposite (c i), fun i => (w i).bar' hb (dx _) (dy _)⟩

theorem free (hv : 0<v) (cop : Nat.Coprime v u)
    (px : Period X u) (py : Period Y v) (h : Fit b X Y) : Free b X Y := by
  intro s
  let Q := fun t => Fit b (Shift X s) (Shift Y t)
  have per (t) : Q (t+v) ↔ Q t := by
    have eq : Shift Y (t+v)=Shift Y t := by
      funext i
      unfold Shift
      rw [show t+v+i=t+i+v by omega,py]
    unfold Q
    rw [eq]
  apply cover hv cop per s
  · obtain ⟨w,g⟩ := h
    exact ⟨fun i => w (s+i),fun i => g (s+i)⟩
  · intro t g
    obtain ⟨w,z⟩ := g
    refine ⟨fun i => w (u+i),fun i => ?_⟩
    have a := z (u+i)
    unfold Shift at a ⊢
    rwa [show s+(u+i)=s+i+u by omega,px,show t+(u+i)=t+u+i by omega] at a

def state (c d : Bool) : State := ⟨2*(1-d.toNat)+c.toNat,by cases c <;> cases d <;> decide⟩

theorem Line.of_column (hb : 2≤b) (dx : x<b) {c d C D : Bool}
    (e : Column b x y c d C D)
    (q : c.toNat≤x+b*C.toNat ∧ x+b*C.toNat≤2*(b-1)+c.toNat) :
    Line b y (b-1-x) (state c d) (state C D) := by
  have U (c d) : up (state c d)=1-d.toNat := by cases c <;> cases d <;> decide
  have V (c d) : down (state c d)=c.toNat := by cases c <;> cases d <;> decide
  unfold Line
  rw [U,U,V,V,Nat.mul_add]
  cases c <;> cases d <;> cases C <;> cases D <;>
    simp [Column] at * <;> omega

theorem Line.to_column (_hb : 2≤b) (dy : y<b) (e : Line b x y p r) :
    Column b (b-1-y) x (decide (down p=1)) (decide (up p=0))
      (decide (down r=1)) (decide (up r=0)) := by
  have f := e.1
  rw [Nat.mul_add] at f
  have bits (s : State) : (up s=0 ∨ up s=1) ∧ (down s=0 ∨ down s=1) :=
    by have := upBit s; have := downBit s;omega
  rcases bits p with ⟨a|a,h|h⟩ <;> rcases bits r with ⟨l|l,k|k⟩ <;>
    simp [Column,a,h,l,k] at * <;> omega

theorem Free.out (hb : 2≤b) (dy : Digits b Y) (h : Free b X Y) :
    Outside b (bar b Y) X := by
  intro s t
  obtain ⟨w,f⟩ := h t s
  exact ⟨fun i => decide (down (w i)=1),fun i => decide (up (w i)=0),
    fun i => (f i).to_column hb (dy _)⟩

theorem zero_exit (hu : 0<u) (px : Period X u) (nx : ¬FlatWord X)
    (z : ∃ i, X i=0) : ∃ i, X i=0 ∧ X (i+1)≠0 := by
  obtain ⟨i,hi⟩ := z
  apply Classical.byContradiction
  intro f
  have only (i : Nat) (z : X i=0) : X (i+1)=0 :=
    Classical.byContradiction (fun a => f ⟨i,z,a⟩)
  have a (j) : X (i+j)=0 := by
    induction j with
    | zero => exact hi
    | succ j ih => exact only _ ih
  have b (j) : X j=0 := by
    have g (k) : X (j+u*k)=X j := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,px,ih]
    have l : i≤u*i := by simpa using Nat.mul_le_mul_right i hu
    rw [← g i,show j+u*i=i+(j+u*i-i) by omega]
    exact a _
  exact nx (fun j => (b j).trans (b 0).symm)

end Ribbon
