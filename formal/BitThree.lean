import BitFrozen

/-! In the absence of an infinite continuation, a prefix read on
the third lap of an even block has to carry three distinct states. -/
namespace Ribbon.Binary.Limit
open Overlap Four Loop
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

def Three (x s t i : Nat) (xs : List Nat) :=
  s≠t ∧ t≠i ∧ s≠i ∧ feed x s xs<4 ∧ feed x t xs<4 ∧ feed x i xs<4

theorem nextDigit : ∀ x y z : Fin 2,∀ s t i : State,s≠t → t≠i → s≠i →
    go x y s<4 → go x y t<4 → go x y i<4 →
    go (1-x.val) z (go x y s)<4 → go (1-x.val) z (go x y t)<4 →
    go (1-x.val) z (go x y i)<4 →
    go x y s≠go x y t ∧ go x y t≠go x y i ∧ go x y s≠go x y i ∧ z.val=1-y.val := by
  decide +kernel

theorem threeAlt {y : Nat} (b : ∀ u ∈ xs,u<2) (l : x<2) (h : Three x s t i xs) (r : xs=y::ys) :
    xs=stripe y xs.length := by
  induction xs generalizing x y ys s t i with
  | nil => contradiction
  | cons p w ih =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj r
    cases w with
    | nil => rfl
    | cons z w =>
      obtain ⟨st,ti,si,a,c,d⟩ := h
      have u := startOk a
      have v := startOk c
      have j := startOk d
      rw [feed] at a c d
      have q := startOk a
      have r := startOk c
      have f := startOk d
      have row := nextDigit ⟨_,l⟩ ⟨p,b _ (by simp)⟩ ⟨z,b _ (by simp)⟩
        ⟨_,u⟩ ⟨_,v⟩ ⟨_,j⟩ (fun k => st (congrArg Fin.val k))
        (fun k => ti (congrArg Fin.val k)) (fun k => si (congrArg Fin.val k))
        q r f (startOk a) (startOk c) (startOk d)
      dsimp only at row
      obtain ⟨e,g,o,eq⟩ := row
      have m := ih (fun k r => b k (by simp [r])) (by omega : 1-x<2)
          ⟨e,g,o,a,c,d⟩ rfl
      rw [List.length_cons,stripe,←eq]
      exact congrArg _ m

theorem failThird (hv : 0<v) (even : v%2=0) (b : BinaryWord v xs)
    (d : ¬Allows v xs) (p : State) : ¬feed 0 (after v p xs) xs<4 := by
  intro h
  apply d
  obtain ⟨dy,q,e⟩ := spell hv b
  refine ⟨_,dy,q,e,?_⟩
  apply (evenCriterion hv even dy q).mpr
  apply passRule.mpr
  refine ⟨p,?_⟩
  rw [←evenLap even dy q,show v*3=2*v+v by omega,beyond q,e]
  exact h

theorem evenFront (hv : 0<v) (even : v%2=0) (l : r≤v) (pos : 0<r)
    (h : Finite v (2*v+r) xs) : ∃ y,y<2 ∧ xs.take r=stripe y r := by
  obtain ⟨a,d⟩ := h
  obtain ⟨b,p,g⟩ := (fit hv l).mp a
  have j := failThird hv even b d p
  unfold after at g j
  rw [even] at g j
  let t := feed 0 p xs
  let u := feed 0 t xs
  have k : u<4 := startOk g
  have z : t<4 := startOk k
  have ne : (p : Nat)≠t ∧ t≠u ∧ (p : Nat)≠u := by
    change ¬feed 0 u xs<4 at j
    refine ⟨?_,?_,?_⟩
    · intro e
      have m : u=t := congrArg (fun s => feed 0 s xs) e.symm
      rw [m,←e] at j
      exact j z
    · intro e;rw [←e] at j;exact j k
    intro e;rw [←e] at j;exact j z
  have alivePrefix (s) (t : feed 0 s xs<4) : feed 0 s (xs.take r)<4 := by
    rw [←List.take_append_drop r xs,feedJoin _ _ _ _ (by decide)] at t
    exact startOk t
  have w : Three 0 p t u (xs.take r) :=
    ⟨ne.1,ne.2.1,ne.2.2,alivePrefix _ z,alivePrefix _ k,g⟩
  have len : (xs.take r).length=r := by rw [List.length_take,b.1,Nat.min_eq_left l]
  have letters : ∀ y ∈ xs.take r,y<2 := fun y e => b.2 y (List.mem_of_mem_take e)
  obtain ⟨y,ys,e⟩ := List.exists_cons_of_ne_nil (show xs.take r≠[] by
    intro a;rw [a] at len;simp at len;omega)
  have a := threeAlt letters (by decide) w e
  rw [len] at a
  exact ⟨y,letters y (by rw [e];simp),a⟩

#print axioms evenFront
end Ribbon.Binary.Limit
