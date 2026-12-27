import BitStair

/-! Read four consecutive v-blocks at once. Store the two pairs
in low-bit order, reversing both pairs at every step. Only 22
quadruples are incident to an edge on the nonclosing branch. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

abbrev Q := State × State × State × State

def ok (a : Q) (x : Nat) : Prop :=
  go 0 x a.1<4 ∧ go 1 x a.2.1<4 ∧ go 0 x a.2.2.1<4 ∧ go 1 x a.2.2.2<4

def inc (z : Nat) : State := ⟨z%4,Nat.mod_lt _ (by decide)⟩

def hop (a : Q) (x : Nat) : Q :=
  (inc (go 1 x a.2.1),inc (go 0 x a.1),inc (go 1 x a.2.2.2),inc (go 0 x a.2.2.1))

def Good (a : Q) : Prop :=
  delta a.1 a.2.2.1≠0 ∧ delta a.2.1 a.2.2.2=0-delta a.1 a.2.2.1

def color (a : Q) : Nat :=
  match 64*a.1.val+16*a.2.1.val+4*a.2.2.1.val+a.2.2.2.val with
  | 6 => 3
  | 23 => 4
  | 37 => 2
  | 40 => 1
  | 43 => 4
  | 54 => 0
  | 74 => 5
  | 82 => 2
  | 94 => 5
  | 96 => 3
  | 99 => 0
  | 111 => 3
  | 113 => 4
  | 122 => 2
  | 125 => 1
  | 130 => 1
  | 164 => 5
  | 167 => 2
  | 178 => 4
  | 215 => 1
  | 229 => 5
  | 246 => 3
  | _ => 6

theorem edge : ∀ a b c d : State,∀ x : Fin 2,
    let q : Q := (a,b,c,d)
    Good q → ok q x → Good (hop q x) ∧ color q<6 ∧ color (hop q x)=(color q+1)%6 := by
  unfold Good ok;decide +kernel

set_option synthInstance.maxSize 4096 in
theorem ends : ∀ a b c d e : State,
    let l : Q := (a,b,c,d)
    let r : Q := (c,b,e,d)
    color l<6 → color r<6 →
    (color r=(color l+5)%6 → l=(3,3,1,2) ∧ r=(1,3,2,2)) ∧
    (color r=(color l+1)%6 → l=(2,2,1,3) ∧ r=(1,2,3,3)) := by
  decide +kernel

def Path (q : Q) : List Nat → Q → Prop
  | [], r => q=r
  | x::xs, r => x<2 ∧ ok q x ∧ Path (hop q x) xs r

variable {l r z : Q} {xs ys : List Nat}

theorem advance (g : Good l) (p : Path l xs r) :
    color r=(color l+xs.length)%6 ∧ (0<xs.length → color l<6) ∨ xs=[] := by
  induction xs generalizing l with
  | nil => exact .inr rfl
  | cons x xs ih =>
    obtain ⟨h,f,k⟩ := p
    obtain ⟨a,b,c⟩ := edge l.1 l.2.1 l.2.2.1 l.2.2.2 ⟨_,h⟩ g f
    left
    refine ⟨?_,fun _ => b⟩
    rcases ih a k with e|e
    · rw [e.1,List.length_cons,c,Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm 1]
    subst xs;change hop l x=r at k;subst r;exact c

theorem boundaries {a b c d e : State} (g : Good (a,b,c,d))
    (p : Path (a,b,c,d) xs (c,b,e,d)) (f : xs.length%6=5 ∨ xs.length%6=1) :
    (xs.length%6=5 ∧ (a,b,c,d)=(3,3,1,2) ∧ (c,b,e,d)=(1,3,2,2)) ∨
    (xs.length%6=1 ∧ (a,b,c,d)=(2,2,1,3) ∧ (c,b,e,d)=(1,2,3,3)) := by
  rcases advance g p with ⟨j,k⟩|h
  · have m := ends a b c d e (k (by omega)) (by rw [j];omega)
    rcases f with y|y
    · exact .inl ⟨y,m.1 (by rw [j,←Nat.add_mod_mod,y])⟩
    exact .inr ⟨y,m.2 (by rw [j,←Nat.add_mod_mod,y])⟩
  subst xs;cases f <;> contradiction

#print axioms boundaries
end Ribbon.Binary.Four
