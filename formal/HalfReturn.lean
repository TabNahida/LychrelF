import HalfFixed
import HalfData

/-! Closing up a finite repeated state by adding compensating pads. -/
namespace Half
open Coded Shift Slow Middle RunShell
set_option maxHeartbeats 3500000
variable {w : Nat → Bits} {n i k : Nat}

theorem size (p : ∀ j, Step (w j) (w (j+1))) (i j : Nat) :
    (w (i+j)).length=(w i).length+j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc i,(p (i+j)).size,ih,Nat.add_assoc]

theorem collapse (p : ∀ j, Step (w j) (w (j+1))) (d : 0<k)
    (ret : w (i+2*k)=pads (w i) k) : w (i+2)=pad (w i) := by
  let Y j := pads (w (i+2*j)) (k-j)
  let X j := Y (j%k)
  have zero : Y 0=pads (w i) k := by simp [Y]
  have full : Y k=Y 0 := by simp [Y,ret,pads]
  have per : Period k X := by intro j;unfold X;rw [Nat.add_mod_right]
  have next (j : Nat) : X (j+1)=Y (j%k+1) := by
    unfold X
    rw [← Nat.mod_add_mod]
    have t := Nat.mod_lt j d
    by_cases e : j%k+1=k
    · rw [e,Nat.mod_self,full]
    rw [Nat.mod_eq_of_lt (by omega : j%k+1<k)]
  have len (j : Nat) : (X j).length=(w i).length+2*k := by
    unfold X Y
    rw [padsLen,size p]
    have := Nat.mod_lt j d
    omega
  have layer (j : Nat) : pad (X (j+1))=pads (w (i+2*(j%k)+2)) (k-j%k) := by
    rw [next]
    have h := Nat.mod_lt j d
    unfold Y
    rw [show i+2*(j%k+1)=i+2*(j%k)+2 by omega]
    exact congrArg (pads _) (show k-(j%k+1)+1=k-j%k by omega)
  have run (j : Nat) : Window root root (X j) (pad (X (j+1))) := by
    rw [layer]
    exact ⟨_,(p (i+2*(j%k))).lift (k-j%k),(p (i+2*(j%k)+1)).lift (k-j%k)⟩
  have t := congrArg pad (closed Data.good d per len run 0)
  have start : X 0=pads (w i) k := by simp [X,zero]
  rw [start,layer,Nat.zero_mod,Nat.mul_zero,Nat.add_zero,Nat.sub_zero] at t
  apply padsInj (i:=k)
  rw [show pad (w i)=pads (w i) 1 from rfl,padsAdd,Nat.add_comm 1]
  exact t.symm

theorem slicePads (x : Bits) (j : Nat) :
    slice (pads x j)=(tile 2 0).copies 2 (slice x) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pads,PairBlock.copies,←ih]
    have aux (y : Bits) : slice (pad y)=(tile 2 0).wrap 2 (slice y) := by
      have e : (pad y).reverse=frame 0 y.reverse 1 := by simp [pad,frame]
      rw [slice,e,pad,frameLen,frameVal,frameVal,List.length_reverse]
      change Slice.mk (y.length+2) _ _=Slice.mk (1+y.length+1) _ _
      rw [show y.length+2=1+y.length+1 by omega]
      rfl
    exact aux _

theorem padMatch (x : Bits) (j : Nat) : Match 2 (width base (num 0 x)-2) j
    (num 0 x) (num 0 (pads x j)) := by
  have e : num 0 (pads x j)=(expand 2 0 (slice x) j).val := by
    unfold num expand
    rw [slicePads]
  rw [e];exact (view 0 (by decide) x).formula base j

theorem hit (p : ∀ j, Step (w j) (w (j+1))) (d : 0<k)
    (ret : w (i+2*k)=pads (w i) k) : Test base 1 1 (num 0 (w i)) := by
  have m := p (i+1)
  rw [collapse p d ret] at m
  exact two (p i) m

theorem iffOne (d : 0<k) : Test base 1 k n ↔ Test base 1 1 n := by
  constructor
  · intro t
    obtain ⟨w,v,p⟩ := track (t.regime (by decide))
    have a : n=num 0 (w 0) := v 0
    have b := t.2.2
    change Match 2 (width base n-2) k n (sample 2 1 n (2*k)) at b
    rw [v,a] at b
    have m := padMatch (w 0) k
    have eq : w (0+2*k)=pads (w 0) k := by
      apply numUnique
      rw [Nat.zero_add]
      unfold Match at m b
      exact Nat.add_right_cancel (b.trans m.symm)
    rw [a]
    exact hit p d eq
  · intro t
    simpa only [Nat.mul_one] using (t.repeat (by decide) d)

theorem found (r : Regime base 1 n) :
    ∃ i, i+2≤2^(width base n-2) ∧ Test base 1 1 (sample 2 1 n i) := by
  obtain ⟨w,v,p⟩ := track r
  obtain ⟨i,k,d,b,t⟩ := collision p
  refine ⟨i,?_,by rw [v];exact hit p d t⟩
  have a : n=num 0 (w 0) := v 0
  rw [a,widthNum _ (by decide),show (w 0).length+4-2=(w 0).length+2 by omega];omega

#print axioms iffOne
#print axioms found
end Half
