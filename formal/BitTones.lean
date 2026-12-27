import FareyActual

/-! The binary carry equations modulo three. Write the two
output digits as sums of successive potentials modulo three.
The difference of the potentials records the two carries. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

abbrev Hue := Fin 3
abbrev Shade := Nat → Hue

def num (x : Nat) : Hue := ⟨x%3,Nat.mod_lt _ (by decide)⟩

def Tone (X : Word) (A : Shade) := ∀ i,A (i+1)=num (X i)-A i
def Returns (A : Shade) (n : Nat) := ∀ i,A (i+n)=A i

def Allowed (x y : Nat) (a b : Hue) :=
  ¬(x=0 ∧ y=0 ∧ b-a=2) ∧ ¬(x=1 ∧ y=1 ∧ b-a=1)

instance (x y : Nat) (a b : Hue) : Decidable (Allowed x y a b) := by
  unfold Allowed;infer_instance

def carry (c d : Bool) := num (2*c.toNat+d.toNat)

def Step (x y : Nat) (c d C D : Bool) :=
  Column 2 x y c d C D ∧
  c.toNat ≤ x+2*C.toNat ∧ x+2*C.toNat ≤ 2+c.toNat

theorem table : ∀ x y : Fin 2,∀ c d C D : Bool,∀ b : Hue,
    Step x y c d C D →
    num y-b-carry C D=num x-(b-carry c d) ∧ Allowed x y (b-carry c d) b := by
  unfold Step Column
  decide +kernel

variable {X Y : Word} {A B : Shade} {c d : Nat → Bool} {u v : Nat}

theorem extract (dx : Digits 2 X) (dy : Digits 2 Y) (t : Tone Y B)
    (h : ∀ i,Step (X i) (Y i) (c i) (d i) (c (i+1)) (d (i+1))) :
    ∃ A,Tone X A ∧ ∀ i,Allowed (X i) (Y i) (A i) (B i) := by
  have e (i) := table ⟨_,dx i⟩ ⟨_,dy i⟩ _ _ _ _ (B i) (h i)
  refine ⟨fun i => B i-carry (c i) (d i),?_,fun i => (e i).2⟩
  intro i;dsimp only;rw [t];exact (e i).1

def path (X : Word) (a : Hue) : Shade
  | 0 => a
  | i+1 => num (X i)-path X a i

def sig (i : Nat) (a : Hue) := if i%2=0 then a else 0-a

theorem plusSub : ∀ a b c : Hue,a-(b+c)=(a-b)+(0-c) := by decide
theorem opposite : ∀ a : Hue,0-(0-a)=a := by decide
theorem cancel : ∀ a b : Hue,a+(b-a)=b := by decide
theorem shiftSig (i : Nat) (a : Hue) : sig (i+1) a=0-sig i a := by
  unfold sig;split <;> split <;> first | omega | rfl | exact (opposite a).symm

theorem compare (h : Tone X A) (t : Tone X B) (i : Nat) :
    A i=B i+sig i (A 0-B 0) := by
  induction i with
  | zero => exact (cancel (B 0) (A 0)).symm
  | succ i ih => rw [h i,t i,ih,shiftSig,plusSub]

theorem pathTone (X : Word) (a : Hue) : Tone X (path X a) := fun _ => rfl

theorem travel (h : Tone X A) (p : Period X u) (i : Nat) :
    A (i+u)=A i+sig i (A u-A 0) := by
  have t : Tone X (fun i => A (i+u)) := by
    intro i;dsimp only;rw [show i+1+u=i+u+1 by omega,h,p]
  simpa only [Nat.zero_add] using compare t h i

theorem zeroMove (h : Tone X A) (p : Period X u) (e : A u=A 0) : Returns A u := by
  intro i
  rw [travel h p i,e]
  unfold sig;split
  · exact (show ∀ a b : Hue,b+(a-a)=b by decide) _ _
  exact (show ∀ a b : Hue,b+(0-(a-a))=b by decide) _ _

theorem oddReturn (p : Period Y v) (odd : v%2=1) : ∃ B,Tone Y B ∧ Returns B v := by
  let a := 0-path Y 0 v
  refine ⟨path Y a,pathTone _ _,zeroMove (pathTone _ _) p ?_⟩
  have s := compare (pathTone Y a) (pathTone Y 0) v
  rw [s,sig,ite_eq_right (by omega)]
  exact (show ∀ b : Hue,b+(0-((0-b)-0))=0-b by decide) (path Y 0 v)

theorem twiceReturn (h : Tone X A) (p : Period X u) (odd : u%2=1) : Returns A (2*u) := by
  apply zeroMove h (by intro i;rw [Nat.two_mul,←Nat.add_assoc,p,p])
  rw [Nat.two_mul,travel h p u,sig,ite_eq_right (by omega)]
  exact (show ∀ a b : Hue,b+(0-(b-a))=a by decide) _ _

theorem tripleReturn (h : Tone X A) (p : Period X u) : Returns A (3*(2*u)) := by
  have q : Period X (2*u) := by intro i;rw [Nat.two_mul,←Nat.add_assoc,p,p]
  apply zeroMove h (by
    intro i;rw [show i+3*(2*u)=i+2*u+2*u+2*u by omega,q,q,q])
  rw [show 3*(2*u)=2*u+2*u+2*u by omega,travel h q (2*u+2*u),travel h q (2*u)]
  simp only [sig,show (2*u+2*u)%2=0 by omega,show (2*u)%2=0 by omega,ite_true]
  exact (show ∀ a b : Hue,b+(b-a)+(b-a)=a by decide) _ _

#print axioms tripleReturn
end Ribbon.Binary
