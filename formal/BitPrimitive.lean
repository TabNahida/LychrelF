import BitBlocks

/-! Convert a list path to a pair of least periods. A shorter
period of its high word would contradict the sharp bound already
proved for that proper divisor. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

variable {a b f g e : State} {l r : Q} {xs : List Nat}

theorem minimal (pos : 0<v) (q : Period Y v) :
    ∃ w,0<w ∧ Primitive Y w := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases h : ∃ u,0<u ∧ u<v ∧ Period Y u
    · obtain ⟨u,x,y,z⟩ := h;exact ih u y x z
    refine ⟨v,pos,q,?_⟩
    intro t k
    have s : Period Y (t%v) := by
      intro i
      rw [←Window.congruent q (i+t%v) (t/v),Nat.add_assoc,Nat.mod_add_div,k]
    by_cases f : t%v=0
    · exact Nat.dvd_of_mod_eq_zero f
    exact (h ⟨_,by omega,Nat.mod_lt _ pos,s⟩).elim

theorem least (hv : 3≤v) (kind : v%6=5 ∨ v%6=1) (dy : Digits 2 Y)
    (q : Period Y v) (different : Y 0≠Y 1) (walk : Reads first Y S (4*v)) :
    Primitive Y v := by
  obtain ⟨w,pos,t⟩ := minimal (by omega) q
  have divides := t.2 v q
  have small := Nat.le_of_dvd (by omega : 0<v) divides
  have odd : w%2=1 := by
    by_cases z : 2 ∣ w
    · have := Nat.dvd_trans z divides;omega
    omega
  have big : 3≤w := by
    by_cases z : w=1
    · subst w;exact (different (t.1 0).symm).elim
    omega
  have f : Can 2 2 w (4*v) := ⟨_,_,_,_,dig,dy,prim,t,toSegment dy walk⟩
  rcases (binaryTwo big odd).mp f with h|h
  · have := Nat.dvd_trans (show 3 ∣ w by omega) divides;omega
  rwa [show v=w by omega]

theorem bits (p : Path l xs r) (h : i<xs.length) : xs[i]<2 := by
  induction xs generalizing l i with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,_,b⟩ := p
    cases i with
    | zero => exact a
    | succ i => exact ih b (by simpa using h)

theorem letters (Y : Word) (j n i : Nat) (h : i<(sample Y j n).length) :
    (sample Y j n)[i]=Y (j+i) := by
  induction n generalizing i j with
  | zero => contradiction
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have e : i<(sample Y (j+1) n).length := by simp only [size] at h ⊢;omega
      have f := ih (j+1) i e
      rw [show j+1+i=j+(i+1) by omega] at f
      exact f

def repeatList (xs : List Nat) : Word := fun i => xs[i%xs.length]?.getD 0

theorem repeatSmall (h : i<xs.length) : repeatList xs i=xs[i] := by
  unfold repeatList;rw [Nat.mod_eq_of_lt h,List.getElem?_eq_getElem h];rfl

theorem materialize (hv : 3≤v) (w : words v l r xs) :
    Digits 2 (repeatList xs) ∧ Period (repeatList xs) v ∧ sample (repeatList xs) 0 v=xs := by
  obtain ⟨e,p⟩ := w
  have q : Period (repeatList xs) v := by
    intro j;unfold repeatList;rw [e,Nat.add_mod_right]
  refine ⟨?_,q,?_⟩
  · intro j
    rw [←periodic_mod q j,repeatSmall (by rw [e];exact Nat.mod_lt _ (by omega))]
    exact bits p _
  apply List.ext_getElem (by simp [e])
  intro i a b
  rw [letters,Nat.zero_add,repeatSmall b]

def Shown (v : Nat) (a : State) (xs : List Nat) :=
  ∃ Y c d,Digits 2 Y ∧ Primitive Y v ∧ Segment 2 first Y c d (4*v) ∧
    packed (c 0) (d 0)=a ∧ sample Y 0 v=xs

theorem showPath (hv : 3≤v) (kind : v%6=5 ∨ v%6=1)
    (w : words v (a,b,f,g) (f,b,e,g) xs)
    (ne : ∃ x y t,x≠y ∧ xs=x::y::t) : Shown v a xs := by
  obtain ⟨dy,q,z⟩ := materialize hv w
  obtain ⟨S,h,f0⟩ := restore (by omega : v%2=1) dy q (by rw [z];exact w.2)
  have diff : repeatList xs 0≠repeatList xs 1 := by
    obtain ⟨x,y,t,k,rfl⟩ := ne;exact k
  refine ⟨_,_,_,dy,least hv kind dy q diff h,toSegment dy h,?_,z⟩
  rw [f0]
  exact (show ∀ a : State, packed (low a) (high a)=a by decide) _

#print axioms showPath
end Ribbon.Binary.Four
