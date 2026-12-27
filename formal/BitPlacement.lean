import BitCases

/-! Every prescribed pair of output words fits, with its
orientation intact. One extra guard makes room for a low carry
of one without creating a new leading bit in the sum. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

open Middle

def consHead {α : Type} (x : α) (w : Nat → α) : Nat → α
  | 0 => x
  | i+1 => w i

theorem place (dx : Digits 2 X) (dy : Digits 2 Y) (seg : Segment 2 X Y c d n) :
    ∃ t,0<t ∧ width (b:=2) (by decide) t=2*n+8 ∧ upper (b:=2) (by decide) t 0=0 ∧
      ∀ i,i<n → Middle.low (b:=2) (by decide) (Middle.next 2 t) (3+i)=X i ∧
        Middle.high (b:=2) (by decide) (Middle.next 2 t) (3+i)=Y i := by
  let U := consHead 0 X
  let V := consHead (d 0).toNat Y
  let C := consHead false c
  let D := consHead (c 0) d
  have dx' : Digits 2 U := by
    intro i;cases i with
    | zero => change 0<2;decide
    | succ i => exact dx i
  have dy' : Digits 2 V := by
    intro i;cases i with
    | zero => change (d 0).toNat<2;cases d 0 <;> decide
    | succ i => exact dy i
  have h : Segment 2 U V C D (n+1) := by
    intro i hi
    cases i with
    | zero =>
      change Step 0 (d 0).toNat false (c 0) (c 0) (d 0)
      cases c 0 <;> cases d 0 <;> unfold Step Column <;> decide
    | succ i => exact seg i (by omega)
  have fit : 1+(C 0).toNat<2 := by change 1+0<2;decide
  have h1 : 1<2 := by decide
  obtain ⟨t,p,len,e⟩ := Embed.actual h1 dx' dy' h fit
  change width h1 t=2*(n+1)+6 at len
  have w : Middle.next 2 t=Coded.add h1 t := by rw [Middle.next,Ordinary.reversal h1];rfl
  rw [← w] at e
  have lo := congrArg List.reverse e
  rw [List.reverse_reverse] at lo
  have len' : width h1 (Middle.next 2 t)=2*(n+1)+6 := by
    unfold width
    rw [lo];simp [Embed.output,Embed.text,Embed.size];omega
  have zero : upper h1 t 0=0 := by have := (grows h1 t p).1;omega
  refine ⟨t,p,by omega,zero,?_⟩
  intro i hi
  rw [show 3+i=2+(i+1) by omega]
  constructor
  · unfold Middle.low
    rw [lo]
    simp only [Embed.output,Embed.text,List.reverse_append,List.reverse_reverse,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc]
    exact prefixDigit dx' _ _ _ (by omega : i+1<n+1)
  unfold Middle.high
  rw [e]
  simp only [Embed.output,Embed.text,List.nil_append,List.cons_append,List.append_assoc]
  exact prefixDigit dy' _ _ _ (by omega : i+1<n+1)

#print axioms place
end Ribbon.Binary.Four
