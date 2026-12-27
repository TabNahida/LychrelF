import CutClasses

/-! An exact count of trajectory classes at a fixed width, together with
representatives which cannot meet even at different iteration times. -/
namespace PowerCuts.Strip
open Ordinary Coded
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-- Number of labels with budget n through n+6, in increasing order. -/
def window : Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (1,1,1,1,1,1,1)
  | n+1 =>
    let (a,b,c,d,e,f,g) := window n
    (b,c,d,e,f,g,g+a)

def count (n : Nat) := (window n).1

theorem recurrence (n : Nat) : count (n+7) = count (n+6) + count n := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ : ∃ a b c d e f g, window n = (a,b,c,d,e,f,g) :=
    ⟨_,_,_,_,_,_,_,rfl⟩
  simp only [count,window,h]

def bump : List Nat → List Nat
  | [] => []
  | a::l => (a+1)::l

theorem bumpInj {x y : List Nat} (eq : bump x = bump y) : x=y := by
  cases x <;> cases y <;> simp_all [bump]

theorem separate {n : Nat} {x : List Nat} (v : Fits n x) (y : List Nat) :
    bump x ≠ 7 :: y := by
  cases x with
  | nil => simp [bump]
  | cons a l =>
    have := v.1 a (by simp)
    simp [bump]
    omega

theorem longer {n : Nat} {x : List Nat} (v : Fits n x) : Fits (n+1) (bump x) := by
  cases x <;> simp [Fits,bump] at v ⊢ <;> grind -verbose

structure Labels {m : Nat} (d : Nat) (f : Fin m → List Nat) : Prop where
  fit : ∀ i, Fits d (f i)
  inject : Function.Injective f
  all : ∀ l, Fits d l → ∃ i, f i = l

theorem extend {m n d : Nat} {f : Fin m → List Nat} {g : Fin n → List Nat}
    (pos : 1 ≤ d) (x : Labels (d+6) f) (y : Labels d g) :
    ∃ u : Fin (m+n) → List Nat, Labels (d+7) u := by
  let u := fun i : Fin (m+n) =>
    if h : i.val < m then bump (f ⟨i.val,h⟩)
    else 7::g ⟨i.val-m,by omega⟩
  refine ⟨u,⟨?_,?_,?_⟩⟩
  · intro i
    unfold u
    split
    · exact longer (x.fit _)
    · rename_i h
      have z := y.fit ⟨i.val-m,by omega⟩
      simp [Fits] at z ⊢
      exact ⟨z.1,by omega⟩
  · intro i j eq
    unfold u at eq
    split at eq <;> split at eq
    · have z := congrArg Fin.val (x.inject (bumpInj eq))
      exact Fin.ext z
    · exact False.elim (separate (x.fit _) _ eq)
    · exact False.elim (separate (x.fit _) _ eq.symm)
    · have z := congrArg Fin.val (y.inject (List.cons.inj eq).2)
      change i.val-m = j.val-m at z
      apply Fin.ext
      omega
  · have old (l : List Nat) (ok : Fits (d+6) l) : ∃ i, u i = bump l := by
      obtain ⟨i,rfl⟩ := x.all l ok
      exact ⟨⟨i.val,by omega⟩,by simp [u,i.isLt]⟩
    intro l v
    cases l with
    | nil =>
      exact old [] ⟨by simp,by simp; omega⟩
    | cons a l =>
      simp [Fits] at v
      obtain ⟨⟨h,good⟩,size⟩ := v
      by_cases c : a=7
      · subst a
        obtain ⟨i,eq⟩ := y.all l ⟨good,by omega⟩
        refine ⟨⟨m+i.val,by omega⟩,?_⟩
        simp [u,eq,show ¬m+i.val < m by omega]
      · obtain ⟨i,eq⟩ := old ((a-1)::l) (by simp [Fits]; exact ⟨⟨by omega,good⟩,by omega⟩)
        rw [bump,Nat.sub_add_cancel (by omega)] at eq
        exact ⟨i,eq⟩

theorem index (n : Nat) : ∃ u : Fin (count n) → List Nat, Labels (n+7) u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 7
    · have c : count n = 1 := by
        rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 by omega)
          with x|x|x|x|x|x|x <;> subst n <;> rfl
      rw [c]
      refine ⟨fun _ => [],⟨fun _ => by simp [Fits],fun i j _ => Fin.ext (by omega),?_⟩⟩
      intro l v
      cases l with
      | nil => exact ⟨0,rfl⟩
      | cons a l => simp [Fits] at v; omega
    obtain ⟨k,rfl⟩ : ∃ k, n=k+7 := ⟨n-7,by omega⟩
    obtain ⟨f,x⟩ := ih (k+6) (by omega)
    obtain ⟨g,y⟩ := ih k (by omega)
    rw [recurrence]
    rw [show k+6+7=k+7+6 by omega] at x
    exact extend (by omega) x y

theorem classes {b r : Nat} (hb : 1 < b) (power : 2^(r+1)=b) (n : Nat) :
    ∃ x : Fin (count n) → Nat,
      (∀ i, width b (x i) = n+7 ∧ Lychrel hb (x i)) ∧
      (∀ i j, (∃ k l, orbit b (x i) k = orbit b (x j) l) ↔ i=j) ∧
      (∀ i, ∃ s : Strip, s.Valid ∧ s.seed b = x i) ∧
      (∀ s : Strip, s.Valid → s.span+4 = n+7 →
        ∃ i k l, orbit b (s.seed b) k = orbit b (x i) l) := by
  obtain ⟨f,h⟩ := index n
  let z := fun i => Classical.choose (realize (h.fit i))
  have a (i) : (z i).Valid ∧ (z i).span+4=n+7 ∧ (z i).key=reflect (f i) :=
    Classical.choose_spec (realize (h.fit i))
  refine ⟨fun i => (z i).seed b,?_,?_,fun i => ⟨z i,(a i).1,rfl⟩,?_⟩
  · intro i
    exact ⟨(seedData hb _).2.1.trans (a i).2.1,strict hb power (a i).1⟩
  · intro i j
    rw [meet hb power (a i).1 (a j).1,(a i).2.2,(a j).2.2]
    exact ⟨fun e => h.inject (reflectInj e),by rintro rfl; rfl⟩
  · intro s v d
    obtain ⟨l,g,e⟩ := necessity v
    rw [d] at g
    obtain ⟨i,rfl⟩ := h.all l g
    exact ⟨i,(meet hb power v (a i).1).mpr (e.trans (a i).2.2.symm)⟩

theorem atTwoHundred : count 193 = 5247838801737110643 := by decide +kernel
theorem atOneThousand : count 993 =
    56494935502043317546733948611220759689628541662793030412744156347145204286070667350887831016999808 := by decide +kernel
#print axioms atOneThousand
#print axioms recurrence
#print axioms classes
end PowerCuts.Strip
