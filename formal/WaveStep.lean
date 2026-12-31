import WaveColumns

/-! A local check on suffixes after a carry reset. Arithmetic to the
left of the reset is determined by the verified column solution.
In particular, no assumption is made about the unobserved middle. -/
namespace DecimalRead.Wave
open Guard.Budget (ten highEq lowEq hiBound qBound)
open Middle (pair high low upper lower)
open Refinement (Word)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {t m j i k x : Nat}

/-- The first m opposite sums follow the stream. A set of alternatives
retains n more. Only the first n entries of a tail are inspected. -/
structure Frame where
  m : Nat
  n : Nat
  keep : Word → Prop

def Frame.stop (f : Frame) := f.m+f.n
def Frame.word (f : Frame) (t : Nat) (w : Word) (i : Nat) : Nat :=
  if i<f.m then q t i else w (i-f.m)
def Fits (t : Nat) (f : Frame) (x : Nat) : Prop :=
  ∃ w, f.keep w ∧ ∀ i, i<f.stop → pair ten x i = f.word t w i

def Known (t m x : Nat) := ∀ i, i<m → pair ten x i = q t i

theorem fits_known {f : Frame} (v : Fits t f x) : Known t f.m x := by
  obtain ⟨w,_,a⟩ := v
  intro i l
  rw [a i (by unfold Frame.stop; omega),Frame.word,ite_eq_left l]

theorem known_low (h : Known t m x) (l : i≤m) : lower ten x i = lo t i := by
  induction i with
  | zero => exact (head t).2.1.symm
  | succ i ih =>
    rw [(lowEq x i).1,h i l,ih (by omega),(good t i).2.2.1]

theorem reset_high (p : 0<x) (h : Known t m x) (a : j<m) (b : q t j ≠ 9)
    (l : i≤j) : upper ten x i = hi t i := by
  suffices ∀ k, ∀ u, u+k=j → upper ten x u = hi t u from
    this (j-i) i (Nat.add_sub_of_le l)
  intro k
  induction k with
  | zero =>
    intro u z
    have : u=j := by omega
    subst u
    rw [(highEq x j p).1,h j a,(good t j).2.1]
    have := hiBound x (j+1)
    have := (good t j).1
    have u : hi t (j+1)<2 := Nat.mod_lt _ (by decide)
    omega
  | succ k ih =>
    intro u z
    rw [(highEq x u p).1,h u (by omega),ih (u+1) (by omega),(good t u).2.1]

theorem columns (p : 0<x) (h : Known t m x) (a : j<m) (b : q t j ≠ 9)
    (l : i<j+e t) :
    low ten (T x) i = right t i ∧ high ten (T x) i = left t i := by
  have rise : upper ten x 0 = e t :=
    (reset_high p h a b (Nat.zero_le _)).trans (head t).1
  have small : e t<2 := Nat.mod_lt _ (by decide)
  constructor
  · rw [(lowEq x i).2,h i (by omega),known_low h (by omega)]
    rfl
  · unfold left
    split
    · next z =>
      have u := (Middle.grows ten x p).2 (by omega)
      rw [show i=0 by omega]
      exact u
    · next z =>
      have u := (highEq x (i-e t) p).2
      rw [rise,Nat.sub_add_cancel (by omega),h _ (by omega),
          reset_high p h a b (by omega)] at u
      exact u

theorem mismatch (p : 0<x) (h : Known t m x) (a : j<m) (b : q t j ≠ 9)
    (room : 0<j) : T x ≠ Ordinary.rev 10 (T x) := by
  intro pal
  obtain ⟨l,u⟩ := columns (i:=0) p h a b (by omega)
  have z : low ten (T x) 0 = high ten (T x) 0 :=
    congrArg (fun v => Middle.atPos v 0) ((Ordinary.palindrome ten _).mp pal)
  rw [u,l,(head t).2.2.1,(head t).2.2.2.1] at z
  split at z <;> contradiction

variable {f g : Frame}

/-- Only j..stop-1 is read by the suffix check. The final high bit
may be either 0 or 1. The recurrences uniquely determine the rest. -/
def Test (t : Nat) (f g : Frame) (j : Nat) : Prop :=
  ∀ w, f.keep w → ∀ a b : Word,
    a 0 = lo t j → b (f.stop-j)<2 →
    (∀ i, i<f.stop-j →
      a (i+1) = (f.word t w (j+i)+a i)/10 ∧
      b i = (f.word t w (j+i)+b (i+1))/10) →
    ∃ v, g.keep v ∧ ∀ i, i<g.stop-(j+e t) →
      (f.word t w (j+(i+e t))+a (i+e t))%10 +
      (f.word t w (j+i)+b (i+1))%10 = g.word (t+1) v (j+(i+e t))

structure Step (t : Nat) (f g : Frame) (j : Nat) : Prop where
  inside : 53≤j
  prior : j<f.m
  reset : q t j ≠ 9
  retained : j+e t ≤ g.m
  shrink : g.stop≤f.stop
  check : Test t f g j

theorem advance (p : 0<x) (h : Fits t f x) (s : Step t f g j) :
    T x ≠ Ordinary.rev 10 (T x) ∧ G x = e t ∧ Fits (t+1) g (T x) := by
  have known := fits_known h
  have r := s.prior
  have ind := s.inside
  refine ⟨mismatch p known r s.reset (by omega),
      (reset_high p known r s.reset (Nat.zero_le _)).trans (head t).1,?_⟩
  obtain ⟨w,u,a⟩ := h
  have eq : upper ten x 0 = e t :=
    (reset_high p known r s.reset (Nat.zero_le _)).trans (head t).1
  have b := s.check w u (fun k => lower ten x (j+k)) (fun k => upper ten x (j+k))
    (known_low known (by omega)) (hiBound _ _) (by
      intro i l
      rw [←a _ (by omega),←Nat.add_assoc]
      exact ⟨(lowEq x _).1,(highEq x _ p).1⟩)
  obtain ⟨v,goodv,out⟩ := b
  refine ⟨v,goodv,?_⟩
  intro i l
  by_cases d : i<j+e t
  · have hg := s.retained
    obtain ⟨o,k⟩ := columns p known r s.reset d
    rw [Frame.word,ite_eq_left (by omega),pair,o,k,(good t i).2.2.2.1]
  · let z := i-(j+e t)
    have form : j+(z+e t) = i := by unfold z; omega
    have lim := s.shrink
    have v := out z (by omega)
    have top := (highEq x (j+z) p).2
    rw [eq,Nat.add_assoc,form,a _ (by omega),Nat.add_assoc] at top
    rw [pair,(lowEq x i).2,a _ (by omega),top]
    rw [form] at v
    exact v

end DecimalRead.Wave
