import FareyExact
import MiddleDigits

/-! Opposed output digits of one ordinary reverse addition. Positions
refer to the input width, so the high index skips any overflow.
Both extremal words fit at depth two without any overflow. -/
namespace Ribbon.Farey
open Overlap Middle
set_option maxHeartbeats 4000000
variable {b u v n j m i : Nat} {L H : Overlap.Word}

def Displays (hb : 1<b) (u v n j m : Nat) :=
  0<n ∧ 2*(j+m)≤width hb n ∧
  ∃ L H, Digits b L ∧ Digits b H ∧ Primitive L u ∧ Primitive H v ∧
    ∀ i, i<m → low hb (Middle.next b n) (j+i) = L i ∧
      high hb (Middle.next b n) (j+i+upper hb n 0) = H i

theorem readDigits (hb : 1<b) (h : Displays hb u v n j m) : Can b u v m := by
  obtain ⟨_,fit,X,Y,dx,dy,px,py,e⟩ := h
  let c := fun i => decide (lower hb n (j+i)=1)
  let d := fun i => decide (upper hb n (j+i)=1)
  have lc (i) : (c i).toNat=lower hb n (j+i) := by
    have f : lower hb n (j+i)≤1 := bit_bound hb _ _
    by_cases t : lower hb n (j+i)=1
    · simp [c,t]
    · simp [c,show lower hb n (j+i)=0 by omega]
  have hd (i) : (d i).toNat=upper hb n (j+i) := by
    have f : upper hb n (j+i)≤1 := bit_bound hb _ _
    by_cases t : upper hb n (j+i)=1
    · simp [d,t]
    · simp [d,show upper hb n (j+i)=0 by omega]
  refine ⟨X,Y,c,d,dx,dy,px,py,?_⟩
  intro i hi
  have a : Middle.pair hb n (j+i)+lower hb n (j+i)=
      b*lower hb n (j+i+1)+low hb (Middle.next b n) (j+i) := column hb n (j+i)
  have z := high_column hb n (j+i) (by omega)
  have r : Middle.pair hb n (j+i)≤2*(b-1) := by
    unfold Middle.pair low high
    have := Middle.small hb (Coded.digits hb n) (j+i)
    have := Middle.small hb (Coded.digits hb n).reverse (j+i)
    omega
  obtain ⟨x,y⟩ := e i hi
  simp only [Column,lc,hd,← Nat.add_assoc]
  omega

theorem getSlice (dx : Digits b L) (s i m : Nat) (lt : i<m) :
    atPos (Embed.slice dx s m) i=L (s+i) := by
  induction m generalizing s i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [Embed.slice,atPos]
    | succ i =>
      simpa only [Embed.slice,atPos,List.getElem?_cons_succ,
        show s+(i+1)=s+1+i by omega] using ih (s+1) i (by omega)

theorem prefixDigit (dx : Digits b L) (a z : Fin b) (w : Coded.Word b)
    (h : i<m) :
    atPos (a::z::(Embed.slice dx 0 m ++ w)) (2+i)=L i := by
  rw [show 2+i=i+1+1 by omega]
  have e := getSlice dx 0 i m h
  simp only [atPos,List.getElem?_cons_succ,
    List.getElem?_append_left (show i < (Embed.slice dx 0 m).length by
      rw [Embed.size];exact h)]
  simpa only [Nat.zero_add,atPos] using e

theorem writeDigits (hb : 3≤b) (h : Can b u v m) :
    ∃ n, width (b:=b) (by omega) n=2*m+6 ∧ upper (b:=b) (by omega) n 0=0 ∧
      Displays (b:=b) (by omega) u v n 2 m := by
  obtain ⟨X,Y,c,d,dx,dy,px,py,seg⟩ := h
  have fit : 1+(c 0).toNat<b := by cases c 0 <;> simp <;> omega
  have h1 : 1<b := by omega
  obtain ⟨n,p,len,e⟩ := Embed.actual h1 dx dy seg fit
  change width h1 n=2*m+6 at len
  have w : Middle.next b n=Coded.add h1 n := by rw [Middle.next,Ordinary.reversal h1];rfl
  rw [← w] at e
  have lo := congrArg List.reverse e
  rw [List.reverse_reverse] at lo
  have len' : width h1 (Middle.next b n)=2*m+6 := by
    unfold width
    rw [lo];simp [Embed.output,Embed.text,Embed.size];omega
  have zero : upper h1 n 0=0 := by have := (grows h1 n p).1;omega
  refine ⟨n,len,zero,p,by omega,X,Y,dx,dy,px,py,?_⟩
  intro i hi
  constructor
  · unfold low
    rw [lo]
    simp only [Embed.output,Embed.text,List.reverse_append,List.reverse_reverse,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.append_assoc]
    exact prefixDigit dx _ _ _ hi
  · unfold high
    rw [zero,Nat.add_zero,e]
    simp only [Embed.output,Embed.text,List.nil_append,List.cons_append,
      List.append_assoc]
    exact prefixDigit dy _ _ _ hi

theorem integerRule (hb : 3≤b) (hu : 2≤u) (hv : 2≤v) :
    (∃ n j, Displays (b:=b) (by omega) u v n j m) ↔
      1<Nat.gcd u v ∨ m≤limit b u v := by
  rw [←exactLength hb hu hv]
  constructor
  · rintro ⟨n,j,h⟩
    exact readDigits (by omega) h
  · intro h
    obtain ⟨n,_,_,d⟩ := writeDigits hb h
    exact ⟨n,2,d⟩

#print axioms integerRule
end Ribbon.Farey
