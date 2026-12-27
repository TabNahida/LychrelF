import BitAnchor

/-! Run all three phases of 001 simultaneously. Every edge
that preserves rank reads and rotates the indicated six-bit mask. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {u v : Nat} {X Y : Word}

def raw (p : State) : State :=
  ⟨2*down p+(1-up p),by have := downBit p;omega⟩

/-- Low bit, high bit, and initial 2c+d. The sentinel 4 is illegal. -/
def go (x y p : Nat) : Nat :=
  let row := if x=0 then (if y=0 then [0,2,4,3] else [1,3,2,4])
             else (if y=0 then [4,1,0,2] else [0,4,1,3])
  row[p]?.getD 4

theorem oneAt : ∀ x y : Fin 2,∀ p q : State,
    Line 2 y (1-x.val) p q → go x y (raw p)=(raw q).val := by
  unfold Line;decide +kernel

def index (i j k : Nat) := 16*i+4*j+k

def grade (p : Nat) : Nat :=
  [33,51,18,0,33,31,19,1,2,3,4,5,21,22,23,6,
   33,26,33,7,37,38,43,46,33,8,37,50,50,30,50,44,
   9,10,11,12,52,13,29,49,33,14,34,50,25,15,35,32,
   50,48,28,16,50,45,40,24,20,17,36,27,47,41,42,39][p]?.getD 0

def bits (p : Nat) : Nat :=
  [36,0,0,0,36,0,0,0,0,0,0,0,0,0,0,0,
   18,0,18,0,42,0,0,0,9,0,21,9,18,0,18,0,
   0,0,0,0,0,0,0,0,9,0,0,9,0,0,0,0,
   36,0,0,0,36,0,0,0,0,0,0,0,0,0,0,0][p]?.getD 0

def rot (n : Nat) := n/2+32*(n%2)

def Edge (x p t : Nat) :=
  grade t≤grade p ∧ (grade t=grade p → x=bits p%2 ∧ bits t=rot (bits p) ∧ bits p<64)

theorem gradeCheck : ∀ i j k : State,∀ x : Fin 2,
    go x 0 i<4 → go x 0 j<4 → go x 1 k<4 →
    Edge x (index i j k) (index (go x 1 k) (go x 0 i) (go x 0 j)) := by
  unfold Edge
  decide +kernel

theorem six (hu : 0<u) (px : Period X u) (S : Nat → Nat)
    (e : ∀ i,Edge (X i) (S i) (S (i+1))) : Period X 6 := by
  obtain ⟨m,f⟩ := stable (fun j => grade (S j)) (fun j => (e j).1)
  have h (j : Nat) (l : m≤j) := (e j).2 ((f (j+1) (by omega)).trans (f j l).symm)
  apply fromTail (n:=m) hu px
  intro i l
  have turn (j) (c : m≤j) := (h j c).2.1
  rw [(h (i+6) (by omega)).1,(h i l).1,turn (i+5) (by omega),turn (i+4) (by omega),
    turn (i+3) (by omega),turn (i+2) (by omega),turn (i+1) (by omega),turn i l]
  exact congrArg (·%2) ((show ∀ n : Fin 64,
    rot (rot (rot (rot (rot (rot n.val)))))=n.val by decide +kernel) ⟨_,(h i l).2.2⟩)

theorem tripleHigh (hu : 0<u) (px : Period X u) (py : Period Y 3)
    (dx : Digits 2 X) (dy : Digits 2 Y)
    (h : Free 2 Y (bar 2 X)) (j : Nat)
    (e : Y j=0) (f : Y (j+1)=0) (g : Y (j+2)=1) : Period X 6 := by
  have run (a : Nat) : ∃ P : Nat → State,∀ i,Line 2 (Y (j+a+i)) (1-X i) (P i) (P (i+1)) := by
    simpa [Fit,Shift,bar] using h (j+a) 0
  let P (a) := Classical.choose (run a)
  let F (k i : Nat) := raw (P ((k+2*i)%3) i)
  have step (k i) : go (X i) (Y (j+k)) (F k i)=(F (k+1) (i+1)).val := by
    have eq : (k+1+2*(i+1))%3=(k+2*i)%3 := by omega
    have z : Y (j+(k+2*i)%3+i)=Y (j+k) := by
      rw [←periodic_mod py (j+_+i),←periodic_mod py (j+k),
        show (j+(k+2*i)%3+i)%3=(j+k)%3 by omega]
    have w := Classical.choose_spec (run ((k+2*i)%3)) i
    rw [z] at w
    unfold F;rw [eq]
    exact oneAt ⟨_,dx i⟩ ⟨_,dy (j+k)⟩ _ _ w
  apply six hu px (fun i => index (F 0 i) (F 1 i) (F 2 i))
  intro i
  have l := step 0 i
  have m := step 1 i
  have n := step 2 i
  have a : F 3 (i+1)=F 0 (i+1) := by
    unfold F;rw [show (3+2*(i+1))%3=(0+2*(i+1))%3 by omega]
  rw [Nat.add_zero,e] at l;rw [f] at m;rw [g,a] at n
  have d := gradeCheck (F 0 i) (F 1 i) (F 2 i) ⟨_,dx i⟩
    (by rw [l];exact Fin.isLt _) (by rw [m];exact Fin.isLt _) (by rw [n];exact Fin.isLt _)
  dsimp only at d
  rwa [l,m,n] at d

#print axioms tripleHigh
end Ribbon.Binary
