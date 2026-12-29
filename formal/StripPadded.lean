import ResetEvent
import SignalMirror

/-! The decimal column equations across and beyond the last position.
    Extend the *sum array* by zero after calculating the ordinary digits.
    The reverse still uses exactly the input width. -/

namespace Middle
variable {b x j : Nat} (hb : 1 < b)

theorem past_zero {w : Coded.Word b} (h : w.length ≤ j) : atPos w j=0 := by
  simp only [atPos,List.getElem?_eq_none h]
  rfl

theorem pair_past (h : width hb x ≤ j) : pair hb x j=0 := by
  unfold pair low high
  rw [past_zero h,past_zero (by rw [List.length_reverse]; exact h)]

theorem upper_past (h : width hb x ≤ j) : upper hb x j=0 := by
  unfold upper
  rw [Nat.sub_eq_zero_of_le h,carry]

theorem full_high (p : 0<x) (j : Nat) :
    pair hb x j + upper hb x (j+1) =
      b*upper hb x j + high hb (next b x) (j+upper hb x 0) := by
  by_cases h : j<width hb x
  · exact high_column hb x j h
  have a : width hb x≤j := by omega
  have w := (grows hb x p).1
  have h' : high hb (next b x) (j+upper hb x 0)=0 := by
    apply past_zero
    rw [List.length_reverse]
    change width hb (next b x)≤_
    omega
  rw [pair_past hb a,upper_past hb (j:=j+1) (by omega),upper_past hb a,h']
  simp

end Middle

namespace DecimalStrip
open Middle (low high upper lower next pair)
variable {x y j k i d b : Nat}

theorem full_cell (p : 0<x) (j : Nat) :
    Cell (factor x) (cut x j) (cut x (j+1)) (pair ten x j)
      (high ten (next 10 x) j) (low ten (next 10 x) j) := by
  have h : high ten (next 10 x) j < 10 := Middle.small ten _ _
  have l : low ten (next 10 x) j < 10 := Middle.small ten _ _
  have h' : high ten x j < 10 := Middle.small ten _ _
  have l' : low ten x j < 10 := Middle.small ten _ _
  have q : pair ten x j ≤ 18 := by unfold pair; omega
  have a := Middle.low_column ten x j
  have z := Middle.full_high ten p j
  have c := Middle.bit ten (n:=x) (j:=j)
  have e := Middle.bit ten (n:=x) (j:=j+1)
  refine ⟨q,by omega,by omega,?_,?_⟩
  · unfold cut factor
    dsimp only
    rcases Middle.bit ten (n:=x) (j:=0) with g|g <;>
      simp only [g,Nat.zero_ne_one,↓reduceIte,Nat.add_zero] at z ⊢ <;> omega
  · change pair ten x j+lower ten x j = _ + 10*lower ten x (j+1)
    omega

theorem full_move (p : 0<x) (j : Nat) :
    Move (factor x) (cut x j) (cut x (j+1)) (cut x (j+2))
      (sums x j) (sums (next 10 x) j) := by
  refine ⟨valid _ _,valid _ _,valid _ _,_,_,_,_,
    full_cell p j,full_cell p (j+1),?_,?_⟩ <;>
    simp only [sums,pair,Nat.add_comm]

theorem full_track (p : 0<x) (q : 0<y)
    (h : observed (O x i) j=observed (O y i) k) :
    Track (D x) (X x j) (X y k) i := by
  have e := full_move (pos p i) j
  have f := full_move (pos q i) k
  simp only [observed,Prod.mk.injEq] at h
  rw [←h.1,←h.2.1,←h.2.2] at f
  exact ⟨factor_cases _,_,_,_,_,e,f⟩

theorem past_cut (p : 0<x) (h : W x<j) : cut x j=⟨1,0⟩ := by
  unfold W at h
  have u := Middle.upper_past ten (x:=x) (j:=j) (by omega)
  have w := (Middle.grows ten x p).1
  have s := Middle.bit ten (n:=x) (j:=0)
  have a : high ten (next 10 x) j=0 := by
    apply Middle.past_zero
    rw [List.length_reverse]
    change Middle.width ten (next 10 x)≤j; omega
  have z : lower ten x j=0 := by
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    have e := Middle.low_column ten x i
    have b := Middle.either ten (n:=x) (j:=i)
    rw [Middle.pair_past ten (by omega)] at e
    omega
  simp [cut,u,a,z]

end DecimalStrip

namespace DecimalSignal
open DecimalStrip (O W ten cut)
open Middle (pair next)
variable {x j i : Nat}

theorem within (p : 0<x) (a : At x j) : j≤W x := by
  by_cases e : W x < j
  · have h := warning a
    have c := DecimalStrip.past_cut p e
    exact False.elim (h (Or.inl (by rw [c]; exact ⟨rfl,rfl⟩)))
  omega

theorem full_warning (p : 0<x) (a : At x j) :
    next 10 x ≠ Ordinary.rev 10 (next 10 x) :=
  single p (within p a) a

theorem nine_inside (a : pair ten x j=9) : j<W x := by
  by_cases w : W x≤j
  · have z := Middle.pair_past ten w
    omega
  omega

end DecimalSignal

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
variable {d b i j x : Nat}

theorem full_step (p : 0<x) (s : Read x j i d b) :
    Step d b (Q x j i) (Q x (j+1) i) (Q x j (i+1)) (Q x (j+1) (i+1)) := by
  obtain ⟨u,v⟩ := s
  have h := DecimalStrip.full_move (DecimalStrip.pos p i) j
  unfold F at u
  unfold K at v
  rw [u,v] at h
  exact ⟨_,_,h.2.1,h.2.2.1,h.2.2.2⟩

theorem full_force (p : 0<x) (s : Trigger x j i) : Q x j (i+7)=9 := by
  obtain ⟨s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩ := s
  exact locked (full_step p s₀)
    (full_step p s₁) (full_step p s₂)
    (full_step p s₃) (full_step p s₄)
    (full_step p s₅) (full_step p s₆)
    (side (full_step p s₇) (DecimalStrip.factor_cases _))

end DecimalReset
