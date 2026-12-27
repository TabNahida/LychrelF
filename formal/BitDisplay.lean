import BitCoprime

/-! Every binary match can be placed two pairs from the ends
of a positive integer with no overflow, complementing if needed. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
open Farey Middle
variable {u v b m : Nat}

theorem fitWindow (h : Can 2 u v m) :
    ∃ X Y c d, Digits 2 X ∧ Digits 2 Y ∧ Primitive X u ∧ Primitive Y v ∧
      Segment 2 X Y c d m ∧ 1+(c 0).toNat<2 := by
  obtain ⟨X,Y,c,d,dx,dy,px,py,seg⟩ := h
  cases e : c 0 with
  | false => exact ⟨_,_,_,_,dx,dy,px,py,seg,by rw [e];decide⟩
  | true =>
    exact ⟨_,_,_,_,bar_digits (by decide) _,bar_digits (by decide) _,
      barPrim dx px,barPrim dy py,complement (by decide) dx dy seg,by simp [e]⟩

theorem display (h : Can 2 u v m) :
    ∃ n, width (b:=2) (by decide) n=2*m+6 ∧ upper (b:=2) (by decide) n 0=0 ∧
      Displays (b:=2) (by decide) u v n 2 m := by
  obtain ⟨X,Y,c,d,dx,dy,px,py,seg,fit⟩ := fitWindow h
  have h1 : 1<2 := by decide
  obtain ⟨n,p,len,e⟩ := Embed.actual h1 dx dy seg fit
  change width h1 n=2*m+6 at len
  have w : Middle.next 2 n=Coded.add h1 n := by rw [Middle.next,Ordinary.reversal h1];rfl
  rw [← w] at e
  have lo := congrArg List.reverse e
  rw [List.reverse_reverse] at lo
  have len' : width h1 (Middle.next 2 n)=2*m+6 := by
    unfold width
    rw [lo];simp [Embed.output,Embed.text,Embed.size];omega
  have zero : upper h1 n 0=0 := by have := (grows h1 n p).1;omega
  refine ⟨n,len,zero,p,by omega,X,Y,dx,dy,px,py,?_⟩
  intro i hi
  constructor
  · unfold Middle.low
    rw [lo]
    simp only [Embed.output,Embed.text,List.reverse_append,List.reverse_reverse,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.append_assoc]
    exact prefixDigit dx _ _ _ hi
  · unfold Middle.high
    rw [zero,Nat.add_zero,e]
    simp only [Embed.output,Embed.text,List.nil_append,List.cons_append,
      List.append_assoc]
    exact prefixDigit dy _ _ _ hi

theorem anyLength (hb : 1<b) (hu : 0<u) (hv : 0<v) :
    (∀ m,∃ n j,Displays hb u v n j m) ↔ Realizable b u v := by
  constructor
  · intro h
    obtain ⟨n,j,r⟩ := h (4*(u*v))
    exact loop hu hv (readDigits _ r)
  intro h m
  by_cases e : b=2
  · subst b;obtain ⟨n,_,_,d⟩ := display (take h m);exact ⟨n,2,d⟩
  obtain ⟨n,_,_,d⟩ := writeDigits (by omega : 3≤b) (take h m)
  exact ⟨n,2,d⟩

theorem onlyBinary (hb : 1<b) (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v) :
    (∀ m,∃ n j,Displays hb u v n j m) ↔ b=2 ∧ Exceptional u v := by
  rw [anyLength hb (by omega) (by omega)]
  by_cases e : b=2
  · subst b;simpa using binaryRule hu hv cop
  rw [characterize (by omega : 3≤b) hu hv,Nat.coprime_iff_gcd_eq_one.mp cop]
  simp [e]

#print axioms onlyBinary
end Ribbon.Binary
