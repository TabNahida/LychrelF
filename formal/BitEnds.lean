import BitTrim

/-! Four branches, with v equal to 4, 6, 8 or 9 plus a multiple of
six. The upper positions have to agree with the stipulated stripe
for all but two, four or six digits. -/
namespace Ribbon.Binary.Limit
open Overlap Four Loop
set_option maxHeartbeats 47000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

abbrev Shape := Fin 4

def core (j : Shape) := if j=0 then 2 else if j=3 then 3 else 4
def size (j : Shape) := if j.val<2 then 2 else if j=2 then 4 else 6
def sign (j : Shape) := if j=3 then 0 else 1
def width (j : Shape) (k : Nat) := core j+6*k
def high (j : Shape) (k : Nat) := width j k+size j
def peak (j : Shape) (k : Nat) := 2*high j k+width j k

def endings (j : Shape) : List (List Nat) :=
  if j.val<2 then [[0,1]] else if j=2 then [[0,1,0,1]]
  else [[0,1,0,1,0,0],[0,1,1,0,1,0]]

def Maximal (j : Shape) (k : Nat) (xs : List Nat) :=
  ∃ ys,ys ∈ endings j ∧ stripe (sign j) (width j k)++ys=xs

theorem shape : ∀ j : Shape,2≤core j ∧ core j≤4 ∧ 2≤size j ∧ size j≤6 ∧
    sign j<2 ∧ ((core j+size j)%2=0 ∨ ((core j+size j)%6=3 ∧ sign j=0)) := by
  decide +kernel

def pieces : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,p => p%2::pieces n (p/2)

theorem digits (b : BinaryWord n xs) : ∃ w,w<2^n ∧ pieces n w=xs := by
  induction xs generalizing n with
  | nil =>
    have e := b.1
    simp at e
    subst n;exact ⟨0,by decide,rfl⟩
  | cons x w ih =>
    obtain ⟨r,t⟩ := b
    rw [List.forall_mem_cons] at t
    subst n
    obtain ⟨z,l,h⟩ := ih (show BinaryWord w.length w from ⟨rfl,t.2⟩)
    refine ⟨2*z+x,?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ];omega
    rw [List.length_cons,pieces,show (2*z+x)%2=x by omega,
        show (2*z+x)/2=z by omega,h]

theorem parity (e : n%2=v%2) : frontier n xs ys=frontier v xs ys := by
  have z : once n (xs++ys)=once v (xs++ys) := by
    funext p;unfold once after;rw [e]
  unfold frontier loop
  rw [z];unfold after;rw [e]

theorem tails : ∀ j : Shape,∀ x : Fin 2,∀ w : Fin 64,
    (j=3 → x.val=0) → w.val<2^size j →
    (frontier (core j+size j) (stripe x (core j)) (pieces (size j) w)=true ↔
      x.val=sign j ∧ pieces (size j) w ∈ endings j) := by decide +kernel

theorem terminal (j : Shape) (k : Nat) (l : x<2) (eq : j=3 → x=0)
    (b : BinaryWord (size j) ys) :
    frontier (high j k) (stripe x (width j k)) ys=true ↔ x=sign j ∧ ys ∈ endings j := by
  obtain ⟨t,_,_,_,_,_⟩ := shape j
  have bound : ∀ j : Shape,2^size j≤64 := by decide
  obtain ⟨w,u,rfl⟩ := digits b
  unfold width
  rw [cut l (by omega : 0<core j),parity (show high j k%2=(core j+size j)%2 by
    unfold high width;omega)]
  exact tails j ⟨x,l⟩ ⟨w,Nat.lt_of_lt_of_le u (bound j)⟩ eq u

#print axioms terminal
end Ribbon.Binary.Limit
