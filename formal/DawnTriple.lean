import DawnFork

namespace DecimalRead.Back
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalDelay (seen guard)

theorem doubles (hx : 0<x) (u : ∀ i, pair ten x i<10) :
    G x=0 ∧ Visit x ∧ ∀ i, pair ten (T x) i=2*pair ten x i := by
  have c : Guard.Clear ten x := fun i _ => u i
  have g : G x=0 := Guard.no_carry ten c (Nat.sub_le _ _)
  have p : Visit x := Guard.clear_pal ten c hx
  refine ⟨g,p,fun i => ?_⟩
  rw [pal_pair p]
  by_cases a : i≤W x
  · rw [T,(lowEq _ _).2,Guard.no_carry ten c a,Nat.add_zero,Nat.mod_eq_of_lt (u i)]
  have z := Guard.Budget.zeros x i (by change W x≤i; omega)
  have v := Guard.Budget.zeros (T x) i (by change W (T x)≤i; rw [gain hx,g]; omega)
  rw [v.1,pair,z.1,z.2]

theorem begin (hx : 0<x) (h : Visit x) (d : G x=1) :
    G (T x)=0 ∧ Visit (T x) ∧ G (T (T x))=0 ∧ Visit (T (T x)) ∧
    ∀ i, pair ten (T (T (T x))) i = 8 * low ten (T x) i := by
  have a (i : Nat) : pair ten (T x) i ≤ 4 := by
    rw [pal_pair h]
    have := small_hit hx h d i
    omega
  obtain ⟨s,t,u⟩ := doubles (pos hx) (fun i => Nat.lt_of_le_of_lt (a i) (by decide))
  obtain ⟨b,c,r⟩ := doubles (pos (pos hx)) (fun i => by rw [u]; have := a i; omega)
  refine ⟨s,t,b,c,fun i => ?_⟩
  rw [r,u,pal_pair h]
  omega

theorem seventh (hx : 0<x) (h : Visit x) (d : G x=1) (e : pattern x) :
    low ten (T x) 6 = 0 ∨ low ten (T x) 6 = 1 := by
  have z : pair ten x 5=0 := e.2.2.2.2.2
  have l : lower ten x 6=0 := (Guard.low_zero ten z).1
  rw [T,(lowEq x 6).2,l]
  have a := special hx h d 6
  omega

theorem future (hx : 0<x) (h : Visit x) (d : G x=1) (e : pattern x) :
    bits x 35=18611475794 ∧ Visit (T x) ∧ Visit (T (T x)) ∧ guard (T (T (T x))) 22 := by
  obtain ⟨a,b,c,f,r⟩ := begin hx h d
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := suffixSix e
  have y := pos (pos (pos hx))
  have aux : bits (T (T (T x))) 32=1431606610 ∧ guard (T (T (T x))) 22 := by
    rcases seventh hx h d e with v|v
    · apply sub167 _ y
      simp [seen,DecimalDelay.block,r,p0,p1,p2,p3,p4,p5,v]
    · apply sub180 _ y
      simp [seen,DecimalDelay.block,r,p0,p1,p2,p3,p4,p5,v]
  refine ⟨?_,b,f,aux.2⟩
  rw [bits.eq_2 x 34,d,bits.eq_2 (T x) 33,a,bits.eq_2 (T (T x)) 32,c,aux.1]

end DecimalRead.Back
