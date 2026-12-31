import EchoBuild

namespace DecimalEcho
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalRead (A B C T O H L W G Same at_pos pos gain)
open Ordinary (rev)

theorem zero_middle (p : 0<x) (k : Nat) :
    ∃ n, 0<n ∧ Double n x k := by
  obtain ⟨n,pn,w,h,z⟩ := make p 0 k (fun _ => 0) (by intro; decide)
  simp only [Nat.add_zero] at w z
  refine ⟨n,pn,⟨⟨p,?_,h.same,?_⟩,w⟩⟩
  · change W x+k ≤ W n; omega
  intro j lo hi
  change W x≤j at lo
  change j<W x+k at hi
  have v := z (j-W x) (by omega)
  rw [Nat.add_sub_of_le lo] at v
  rw [pair,v.1,v.2]

/-- All nines except for one eight at the low edge. -/
def bandDigit (j : Nat) := if j = 0 then 8 else 9

theorem nine_middle (p : 0<x) (k : Nat) (h : 2≤m) :
    ∃ n, 0<n ∧ W n=2*(W x+k)+m ∧ Guard.Copies ten n x k ∧ Packed n (W x+k) m := by
  obtain ⟨n,pn,w,c,z⟩ := make p k m bandDigit (by intro j; unfold bandDigit; split <;> decide)
  have eq (i : Nat) (lo : W x+k ≤ i) (hi : i ≤ W x+k+m-1) :
      low ten n i = bandDigit (i-(W x+k)) ∧
      high ten n i = bandDigit (W x+k+m-1-i) := by
    have e := z (i-(W x+k)) (by omega)
    rw [Nat.add_sub_of_le lo,show m-1-(i-(W x+k))=W x+k+m-1-i by omega] at e
    exact e
  refine ⟨n,pn,w,c,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · change _ < W n; omega
  · intro j lo hi
    have v := eq j lo hi
    rw [pair,v.1,v.2]
    unfold bandDigit
    split <;> split <;> omega
  · intro j lo hi
    have v := eq j (by omega) (by omega)
    rw [pair,v.1,v.2]
    unfold bandDigit
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have v := z 0 (by omega)
  rw [Nat.add_zero] at v
  rw [v.1,v.2,bandDigit,bandDigit,ite_eq_left rfl,ite_eq_right (by omega)]
  decide

def extra (t : Nat) := 2*((3*t+10)/5) + (3*t+10)/4+1

/-- Same initial width, identical subsequent widths and complete copies of the
reference at both ends. One realization duplicates all visits including step
zero. The other avoids all of them. -/
theorem two_runs (p : 0<x) (room : 2*W x+extra t ≤ w) :
    ∃ n y, 0<n ∧ 0<y ∧ W n=w ∧ W y=w ∧ Tracks n x t ∧ Tracks y x t ∧
      ∀ i, i≤t → W (O n i)=W (O y i) ∧
        (Pal (O n i) ↔ Pal (O x i)) ∧ ¬Pal (O y i) := by
  let k := (3*t+10)/5
  let m := w-2*(W x+k)
  unfold extra at room
  have len : 3*t+10<4*m := by unfold m k; omega
  have fit : 2*(W x+k)+m=w := by unfold m k; omega
  have d : t ≤ w-2*W x := by omega
  obtain ⟨n,pn,h⟩ := zero_middle p (w-2*W x)
  obtain ⟨y,py,wy,c,f⟩ := nine_middle p k (m:=m) (by omega)
  have wn : W n=w := by have := h.size; omega
  have a := h.tracks d
  have b := tracking c (t:=t) (Nat.le_refl _)
  refine ⟨n,y,pn,py,wn,wy.trans fit,a,b,?_⟩
  intro i hi
  obtain ⟨_,_,g⟩ := h.later (t:=i) (by omega)
  have e := a.lengths pn p hi
  have r := b.lengths py p hi
  exact ⟨by omega,g.transfer,safe f len i hi⟩

/-- The language of width increments through any finite horizon does
not shrink when avoidance is required, even including the initial term. -/
theorem remove_visits (p : 0<x) (t : Nat) :
    ∃ y, 0<y ∧ W y=2*W x+extra t ∧ Same G y x t ∧ ∀ i, i≤t → ¬Pal (O y i) := by
  obtain ⟨_,y,_,py,_,w,_,b,a⟩ := two_runs p (t:=t) (Nat.le_refl _)
  exact ⟨y,py,w,b.1,fun i hi => (a i hi).2.2⟩

end DecimalEcho
