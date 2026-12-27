import BitPrefix

/-! Close the pair graph modulo three. Two laps in an odd multiple
of three already determine whether a nonrepeating continuation has
to agree with the alternating low side. -/
namespace Ribbon.Binary.Limit
open Overlap Four Loop
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

def stripe (x : Nat) : Nat → List Nat
  | 0 => []
  | i+1 => x :: stripe (1-x) i

@[simp] theorem stripeLength (x n : Nat) : (stripe x n).length=n := by
  induction n generalizing x <;> simp [stripe, *]

theorem stripeDigits (l : x<2) (n : Nat) : ∀ y ∈ stripe x n,y<2 := by
  induction n generalizing x with
  | zero => simp [stripe]
  | succ n ih =>
    rw [stripe,List.forall_mem_cons];exact ⟨l,ih (by omega)⟩

theorem stripeAppend (l : x<2) (m n) :
    stripe x (m+n)=stripe x m++stripe ((x+m)%2) n := by
  induction m generalizing x with
  | zero => simp [stripe,Nat.mod_eq_of_lt l]
  | succ m ih =>
    rw [Nat.succ_add,stripe,ih (by omega),stripe,List.cons_append,
      show (1-x+m)%2=(x+(m+1))%2 by omega]

def shade (s : Nat) := (s%4+3-s/4)%3

theorem tintStep : ∀ s : Fin 16,∀ x : Fin 2,move s x<16 →
    shade (move s x)=(shade s+1)%3 := by decide +kernel

theorem tintRun (b : ∀ y ∈ xs,y<2) (e : run move s xs<16) :
    shade (run move s xs)=(shade s+xs.length)%3 := by
  induction xs generalizing s with
  | nil => simp [run,shade]
  | cons x w ih =>
    have z (a y) (l : 16≤a) : 16≤move a y := by rw [move,ite_eq_right (by omega)];omega
    have l := sink move 16 z e
    rw [run] at e
    have a := tintStep ⟨_,l⟩ ⟨x,b _ (by simp)⟩ (sink move 16 z e)
    dsimp only at a
    rw [run,ih (fun y p => b _ (by simp [p])) e,a,List.length_cons]
    omega

theorem mod3 (b : BinaryWord v xs) (odd : v%2=1) (third : v%3=0)
    (p : State) (c : after v p xs<4) : delta p (after v p xs)=0 := by
  let q := feed 0 p xs
  let f := after v p xs
  have lp := p.isLt
  have lq : q<4 := startOk c
  have lf : f<4 := c
  have u : run move (pair p q) xs=pair f q := by
    rw [tracks,ite_eq_right (by have := b.1;omega : ¬xs.length%2=0)]
    simp only [f,after,odd,q]
  have g : pair f q<16 := by unfold pair;split <;> omega
  have k := tintRun b.2 (u.symm ▸ g : run move (pair p q) xs<16)
  rw [u,b.1] at k
  have r : shade (pair f q)=shade (pair p q) := by unfold shade at *;omega
  exact (show ∀ a c d : State, shade (pair c d)=shade (pair a d) →
      delta a c=0 by decide +kernel) p ⟨_,lf⟩ ⟨_,lq⟩ r

theorem frozen (l : x<2) (b : ∀ y ∈ xs,y<2) (h : feed x s xs<4) (g : feed x t xs<4)
    (a : delta s t=0) (d : s≠t) : xs=stripe x xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y w ih =>
    have u := startOk h
    have v := startOk g
    rw [feed] at h g
    have k := nonUnique ⟨x,l⟩ ⟨y,b _ (by simp)⟩ ⟨_,u⟩ ⟨_,v⟩
      (startOk h) (startOk g) a (fun z => d (congrArg Fin.val z))
    dsimp only at k
    rw [k.2.1] at h;rw [k.2.2] at g
    rw [List.length_cons,stripe,←k.1];exact congrArg _ (ih (by omega) (fun t e => b t (by simp [e])) h g)

theorem oddFront (odd : v%2=1) (third : v%3=0) (l : r≤v)
    (h : Finite v (2*v+r) xs) : xs.take r=stripe 0 r := by
  obtain ⟨a,d⟩ := h
  obtain ⟨b,p,t⟩ := (fit (by omega : 0<v) l).mp a
  have c := startOk t
  have u : feed 0 p xs<4 := startOk c
  have ne : p.val≠after v p xs := by
    intro e
    apply d
    apply (oddTest odd).mpr
    refine ⟨b,p,⟨_,u⟩,rfl,?_⟩
    unfold after at e;rw [odd] at e;exact e.symm
  have z : feed 0 p (xs.take r)<4 := by
    rw [←List.take_append_drop r xs,feedJoin _ _ _ _ (by decide)] at u
    exact startOk u
  have eq := frozen (by decide : 0<2) (fun y e => b.2 y (List.mem_of_mem_take e)) z t
    (mod3 b odd third p c) ne
  rwa [List.length_take,b.1,Nat.min_eq_left l] at eq

#print axioms oddFront
end Ribbon.Binary.Limit
