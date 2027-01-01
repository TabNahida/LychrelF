import PellMiddle
import PellCases

/-! Removing equal numbers of digits from the two ends. -/
namespace PellCut
open Coded (Word digits value fromLow lead mirrorSum)
open Guard.Budget (ten)
open PellFront (T W)
open PellMiddle (D pad scale)
open Middle (high low atPos width)
open DecimalDelay (block seen)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {x k n m : Nat}

def hi : List Nat → Nat
  | [] => 0
  | j::q => j*10^q.length+hi q

def lo : List Nat → Nat
  | [] => 0
  | j::q => j+10*lo q

def sums (w : Word 10) (i : Nat) := atPos w.reverse i + atPos w i

theorem unpad (w : Word 10) (h : 2 ≤ w.length) : ∃ i j z, w = pad i j z := by
  cases w with
  | nil => simp at h
  | cons i u =>
    have s : u.reverse ≠ [] := by intro e; simp at e; simp [e] at h
    generalize e : u.reverse = v at s
    cases v with
    | nil => contradiction
    | cons j v =>
      refine ⟨i,j,v.reverse,?_⟩
      have t := congrArg List.reverse e
      simp only [List.reverse_reverse,List.reverse_cons] at t
      rw [t]; rfl

theorem peel (i j : D) (v : Word 10) (k : Nat) (fit : k ≤ v.length) :
    block (sums (pad i j v)) 0 (k+1) = (i.val+j.val)::block (sums v) 0 k := by
  have cut (p l : Nat) (u : p+l ≤ v.length) :
      block (sums (pad i j v)) (p+1) l = block (sums v) p l := by
    induction l generalizing p with
    | zero => rfl
    | succ l ih =>
      rw [block,block,ih (p+1) (by omega)]
      have h : p < v.length := by omega
      simp only [sums,pad,List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,
        List.cons_append,atPos,List.getElem?_cons_succ,List.getElem?_append_left h,
        List.getElem?_append_left (by simpa using h : p < v.reverse.length)]
  rw [block, cut 0 k (by omega)]
  simp [sums,pad,atPos,Nat.add_comm]
  rfl

def center : Nat → Word 10 → Word 10
  | 0, v => v
  | k+1, v => center k v.tail.reverse.tail.reverse

@[simp] theorem middle (i j : D) (z : Word 10) (k : Nat) :
    center (k+1) (pad i j z) = center k z := by simp [center,pad]

theorem remove (v : Word 10) (d : Nat) (fit : 2*d ≤ v.length) :
    let w := center d v
    w.length+2*d = v.length ∧
      mirrorSum v = (hi (block (sums v) 0 d)*scale w+mirrorSum w)*10^d+
        lo (block (sums v) 0 d) := by
  dsimp only
  induction d generalizing v with
  | zero => simp [center,block,hi,lo]
  | succ d ih =>
    obtain ⟨i,j,z,rfl⟩ := unpad v (by omega)
    simp only [PellMiddle.length] at fit
    rw [middle]
    obtain ⟨len,eq⟩ := ih z (by omega)
    refine ⟨by rw [PellMiddle.length]; omega,?_⟩
    rw [PellMiddle.both,eq,peel i j z d (by omega),hi,lo,DecimalDelay.length]
    have val : scale z = scale (center d z)*10^d*10^d := by
      simp only [scale,← len,show 2*d=d+d by omega,Nat.pow_add,Nat.mul_assoc]
    rw [val,Nat.pow_succ]
    grind

def Section (x k n : Nat) (w : Word 10) : Prop :=
  W x = 2*k+n ∧ w.length = n ∧
    T x = (hi (seen x k)*scale w+mirrorSum w)*10^k+lo (seen x k)

theorem actual (e : W x = 2*k+n) : Section x k n (center k (digits ten x).reverse) := by
  let v := (digits ten x).reverse
  have len : v.length = 2*k+n := by simpa [v,W,width] using e
  obtain ⟨r,h⟩ := remove v k (by omega)
  have s : sums v = Middle.pair ten x := by
    funext i
    simp only [v,sums,List.reverse_reverse,Middle.pair,low,high]
  rw [s] at h
  refine ⟨e,by change (center k v).length=n; omega,?_⟩
  have a : value v = x := by
    rw [value,show v.reverse = digits ten x by simp [v]]
    exact (EndpointGrowth.standard_form ten x).1
  have b : value v.reverse = Ordinary.rev 10 x := by
    rw [show v.reverse = digits ten x by simp [v],Ordinary.reversal ten]
  rw [mirrorSum,a,b] at h
  exact h

private theorem headValue (w : Word 10) (k : Nat) (s : k ≤ w.length) :
    value (w.take k) = hi (block (atPos w) 0 k) := by
  induction k generalizing w with
  | zero => simp [value,fromLow,hi,block]
  | succ k ih =>
    cases w with
    | nil => simp at s
    | cons i v =>
      have t : k ≤ v.length := by simpa using s
      have eq (p l : Nat) :
          block (atPos (i::v)) (p+1) l = block (atPos v) p l := by
        induction l generalizing p with
        | zero => rfl
        | succ l h => rw [block,block,h (p+1)]; rfl
      rw [List.take_succ_cons,show i::v.take k = [i] ++ v.take k by rfl,
          Coded.value_append,ih v t,List.length_take,Nat.min_eq_left t,
          block,eq 0 k,hi,DecimalDelay.length]
      rfl

theorem leading {r : List Nat} (sz : W x = k+m)
    (h : block (high ten x) 0 k = r) :
    hi r*10^m ≤ x ∧ x < hi r*10^m+10^m := by
  let w := (digits ten x).reverse
  have len : w.length = k+m := by simpa [w,W,width] using sz
  have val : value w = x := by
    rw [value,show w.reverse = digits ten x by simp [w]]
    exact (EndpointGrowth.standard_form ten x).1
  have right : (w.drop k).length = m := by rw [List.length_drop,len]; omega
  have bound := EndpointGrowth.word_bound ten (w.drop k)
  have eq : value (w.take k) = hi r := by rw [← h]; exact headValue _ _ (by omega)
  have a := Coded.value_append (w.take k) (w.drop k)
  rw [List.take_append_drop,val,right,eq] at a
  rw [right] at bound
  omega

end PellCut
