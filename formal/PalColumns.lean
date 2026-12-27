import PowerRoots
import ColumnTape

/-! Exactly when one addition lands on a palindrome. With growth the
    description in terms of opposite sums here assumes radix at least three. -/
namespace PalSteps
open Middle PowerRoots ColumnTape Ordinary
set_option maxHeartbeats 2500000
variable {b x j : Nat} (hb : 1<b)

theorem size (p : 0<x) : 0<width hb x := by
  have := within hb x
  by_cases h : width hb x=0
  · rw [h,Nat.pow_zero] at this;omega
  omega

theorem equalEnds (h : rev b x=x) (i : Nat) : high hb x i=low hb x i := by
  have w := (Ordinary.palindrome hb x).mp h.symm
  exact congrArg (fun t => atPos t i) w.symm

theorem fromEnds (h : ∀ i, i<width hb x → high hb x i=low hb x i) : rev b x=x := by
  rw [←opposite hb]
  exact (equal h).trans (represent hb x)

theorem blank {j : Nat} (s : width hb x≤j) : low hb x j=0 := by
  simp [low,atPos,List.getElem?_eq_none (show (Coded.digits hb x).length≤j from s)]

theorem reflectPair (h : j<width hb x) :
    pair hb x (width hb x-1-j)=pair hb x j := by
  have l : width hb x-1-j < (Coded.digits hb x).length := by change _<width hb x;omega
  unfold pair low high
  rw [reflected _ l,reflected _ h]
  rw [show (Coded.digits hb x).length-1-(width hb x-1-j)=j by
    change width hb x-1-(width hb x-1-j)=j;omega]
  exact Nat.add_comm _ _

theorem upZero (s : j≥width hb x) : upper hb x j=0 := by
  rw [upper,Nat.sub_eq_zero_of_le s];rfl

def Quiet (x : Nat) := ∀ i, i<width hb x → pair hb x i<b
def Mask (x : Nat) := ∀ i, i<width hb x → pair hb x i=0 ∨ pair hb x i=b+1

variable {hb}

theorem still (z : upper hb x 0=0) (h : rev b (next b x)=next b x) :
    ∀ i, i<width hb x → low hb (next b x) i=pair hb x i := by
  have allEnds := equalEnds hb h
  have f (i : Nat) (t : i<width hb x) :
      upper hb x (i+1)=0 ∧ lower hb x (i+1)=0 ∧ low hb (next b x) i=pair hb x i := by
    induction i with
    | zero =>
      have c := col hb t
      have h0 : lower hb x 0=0 := rfl
      simp only [z,allEnds,Nat.add_zero] at c
      unfold Col at c
      omega
    | succ i ih =>
      have u := ih (by omega)
      have c := col hb t
      simp only [z,allEnds,Nat.add_zero] at c
      unfold Col at c
      omega
  exact fun i t => (f i t).2.2

theorem jump (base : 2<b) (p : 0<x) (z : upper hb x 0=1)
    (h : rev b (next b x)=next b x) :
    Mask hb x ∧ ∀ i, i<width hb x →
      lower hb x (i+1)=upper hb x i ∧
      low hb (next b x) i=lower hb x i+upper hb x i ∧
      (pair hb x i=0 ↔ upper hb x i=0) := by
  have allEnds := equalEnds hb h
  have barrier (i : Nat) (t : i≤width hb x) :
      low hb (next b x) i=lower hb x i+upper hb x i := by
    induction i with
    | zero =>
      rw [←allEnds,(grows hb x p).2 z,z]
      rfl
    | succ i ih =>
      have c := col hb (show i<width hb x by omega)
      have w := ih (by omega)
      rw [z,allEnds] at c
      unfold Col at c
      omega
  have f (i : Nat) (t : i<width hb x) :
      (pair hb x i=0 ∨ pair hb x i=b+1) ∧ lower hb x (i+1)=upper hb x i ∧
      low hb (next b x) i=lower hb x i+upper hb x i ∧
      (pair hb x i=0 ↔ upper hb x i=0) := by
    have c := col hb t
    have w := barrier i (by omega)
    unfold Col at c
    omega
  exact ⟨fun i t => (f i t).1,fun i t => (f i t).2⟩

theorem transfer (h : Quiet hb x ∨ Mask hb x) (t : j<width hb x) :
    (lower hb x (j+1)=0 ∧ pair hb x j<b) ∨
    (lower hb x (j+1)=1 ∧ pair hb x j=b+1) := by
  have c := col hb t
  unfold Col at c
  rcases h with a|a
  · have f (i : Nat) (u : i<width hb x) : lower hb x (i+1)=0 := by
      induction i with
      | zero =>
        have k := col hb u
        have z : lower hb x 0=0 := rfl
        have := a _ u
        unfold Col at k;omega
      | succ i ih =>
        have k := col hb u
        have l := ih (by omega)
        have := a _ u
        unfold Col at k;omega
    exact .inl ⟨f _ t,a _ t⟩
  · have := a _ t;omega

theorem balanced (h : Quiet hb x ∨ Mask hb x) (t : j<width hb x) :
    lower hb x (j+1)=upper hb x j := by
  have p := transfer h t
  have u := transfer h (j:=width hb x-1-j) (by omega)
  rw [reflectPair hb t,show width hb x-1-j+1=width hb x-j by omega] at u
  change lower hb x (j+1)=lower hb x (width hb x-j)
  omega

theorem quietOK (p : 0<x) (h : Quiet hb x) :
    upper hb x 0=0 ∧ rev b (next b x)=next b x := by
  have f (j : Nat) (t : j<width hb x) : lower hb x (j+1)=0 := by
    have z := transfer (.inl h) t
    have := h j t
    omega
  have g (j : Nat) : upper hb x j=0 := by
    by_cases t : j<width hb x
    · rw [←balanced (.inl h) t,f _ t]
    exact upZero hb (by omega)
  refine ⟨g 0,fromEnds hb ?_⟩
  intro i t
  rw [(grows hb x p).1,g,Nat.add_zero] at t
  have l : lower hb x i=0 := by
    cases i with
    | zero => rfl
    | succ i => exact f i (by omega)
  have c := col hb t
  simp only [g,l,f i t,Nat.add_zero] at c
  unfold Col at c
  omega

theorem maskOK (p : 0<x) (h : Mask hb x) :
    upper hb x 0=1 ∧ rev b (next b x)=next b x := by
  have f := transfer (.inr h) (size hb p)
  have a := h 0 (size hb p)
  have g := leading hb p
  unfold pair at a f
  have z : upper hb x 0=1 := by
    rw [←balanced (.inr h) (size hb p)]
    omega
  refine ⟨z,fromEnds hb ?_⟩
  intro i t
  rw [(grows hb x p).1,z] at t
  have s (j : Nat) (u : j<width hb x) :
      low hb (next b x) j=lower hb x j+upper hb x j ∧
      high hb (next b x) (j+1)=upper hb x j+upper hb x (j+1) := by
    have d := transfer (.inr h) u
    have m := balanced (.inr h) u
    have e := h j u
    have c := col hb u
    rw [z] at c
    unfold Col at c
    omega
  cases i with
  | zero =>
    rw [(grows hb x p).2 z,(s 0 (size hb p)).1,z];rfl
  | succ i =>
    have r := s i (by omega)
    rw [r.2,←balanced (.inr h) (show i<width hb x by omega)]
    by_cases y : i+1<width hb x
    · exact (s (i+1) y).1.symm
    · have e : i+1=width hb x := by omega
      have k := (grows hb x p).1
      rw [upZero hb (by omega),Nat.add_zero,e]
      have j : low hb (next b x) (width hb x)=high hb (next b x) 0 := by
        rw [high,reflected _ (show 0<width hb (next b x) by omega)]
        rw [show (Coded.digits hb (next b x)).length-1-0=width hb x by
          change width hb (next b x)-1-0=width hb x;omega]
        rfl
      rw [j,(grows hb x p).2 z]
      simpa [upper,lower] using z

theorem landing (base : 2<b) (p : 0<x) :
    rev b (next b x)=next b x ↔ Quiet hb x ∨ Mask hb x := by
  constructor
  · intro h
    have u : upper hb x 0≤1 := bit_bound hb _ _
    by_cases z : upper hb x 0=0
    · left
      intro i t
      rw [←still z h i t]
      exact small hb _ _
    exact .inr (jump base p (hb:=hb) (by omega) h).1
  · rintro (w|w)
    · exact (quietOK p w).2
    · exact (maskOK p w).2

end PalSteps
