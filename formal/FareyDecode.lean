import FareyLocal

/-! If a periodic binary-valued word has only odd distances between
successive zeros, each run of ones is made of adjacent pairs. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 4600000

variable {u v i j n k : Nat} {X A Y : Word}

structure Zeros (X : Word) (i n : Nat) : Prop where
  pos : 0<n
  start : X i=0
  stop : X (i+n)=0
  mid : ∀ j, 0<j → j<n → X (i+j)=1

def OddGaps (X : Word) := ∀ i n, Zeros X i n → n%2=1
def Reads (X A : Word) := ∀ i, X i=A i+A (i+1)

theorem Zeros.bound (hu : 0<u) (p : Period X u) (z : Zeros X i n) : n≤u := by
  by_cases e : u<n
  · have := z.mid u hu e
    rw [p,z.start] at this;omega
  omega

theorem zeroBit (dx : Digits 2 X) (nx : ¬FlatWord X) : ∃ i, X i=0 := by
  obtain ⟨i,e⟩ := differs nx
  by_cases a : X i=0
  · exact ⟨i,a⟩
  have := dx i;have := dx (i+1)
  exact ⟨i+1,by omega⟩

def Earliest (X : Word) (i n : Nat) :=
  X (i+n)=0 ∧ ∀ j, j<n → X (i+j)≠0

theorem Earliest.unique (a : Earliest X i n) (b : Earliest X i k) : n=k := by
  rcases Nat.lt_trichotomy n k with t|t|t
  · exact (b.2 n t a.1).elim
  · exact t
  exact (a.2 k t b.1).elim

theorem earliest (hu : 0<u) (p : Period X u) (dx : Digits 2 X) (nx : ¬FlatWord X)
    (i : Nat) : ∃ j, Earliest X i j := by
  obtain ⟨k,a⟩ := zeroBit dx nx
  have e : ∃ n, X (i+n)=0 := by
    have g := Nat.mul_le_mul_right i hu
    rw [Nat.one_mul] at g
    exact ⟨k+u*i-i,by rw [show i+(k+u*i-i)=k+u*i by omega,Window.congruent p,a]⟩
  obtain ⟨n,d⟩ := e
  clear a k
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases g : ∃ j, j<n ∧ X (i+j)=0
    · obtain ⟨j,l,w⟩ := g
      exact ih j l w
    exact ⟨n,d,fun j l s => g ⟨j,l,s⟩⟩

theorem decodeBits (hu : 0<u) (p : Period X u) (dx : Digits 2 X) (nx : ¬FlatWord X)
    (odd : OddGaps X) : ∃ A, Period A u ∧ Reads X A := by
  let t := fun i => Classical.choose (earliest hu p dx nx i)
  have w (i : Nat) : Earliest X i (t i) := Classical.choose_spec (earliest hu p dx nx i)
  have next (i : Nat) (hi : X i≠0) : t i=t (i+1)+1 := by
    apply (w i).unique
    constructor
    · rw [show i+(t (i+1)+1)=i+1+t (i+1) by omega];exact (w (i+1)).1
    intro j l
    cases j with
    | zero => exact hi
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega];exact (w (i+1)).2 _ (by omega)
  refine ⟨fun i => t i%2,?_,?_⟩
  · intro i
    have a : t (i+u)=t i := by
      apply (w (i+u)).unique
      constructor
      · rw [show i+u+t i=i+t i+u by omega,p];exact (w i).1
      intro j l;rw [show i+u+j=i+j+u by omega,p];exact (w i).2 j l
    dsimp only;rw [a]
  intro i
  dsimp only
  by_cases f : X i=0
  · have z : t i=0 := (w i).unique ⟨f,by omega⟩
    have g : Zeros X i (t (i+1)+1) := by
      refine ⟨by omega,f,?_,?_⟩
      · rw [show i+(t (i+1)+1)=i+1+t (i+1) by omega];exact (w (i+1)).1
      intro j j0 j1
      have a := (w (i+1)).2 (j-1) (by omega)
      rw [show i+1+(j-1)=i+j by omega] at a
      have := dx (i+j)
      omega
    have := odd _ _ g
    omega
  have := next i f;have := dx i;omega

theorem evenMass (p : Period A u) (r : Reads X A) : total X u=2*total A u := by
  have z : X=fun i => A i+Shift A 1 i := by
    funext i;unfold Shift;rw [Nat.add_comm 1];exact r i
  rw [z,sum_both,shift_sum p];omega

end Ribbon.Farey
