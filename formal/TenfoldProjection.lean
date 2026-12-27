import TenfoldRead

/-! The restricted support at the natural middle cut is a permutation
matrix. These statements are independent of the coefficient field. -/
namespace Tenfold
open PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {s w : Strip} {p q : Mode} {d n e : Nat}

def orient (rev : Bool) (l : List Nat) := if rev then l.reverse else l

def head (p : Mode) (rev : Bool) := if rev then p.L.reverse else p.H

def tail (p : Mode) (rev : Bool) := if rev then p.H.reverse else p.L

theorem view (p : Mode) (rev : Bool) (sym : s.flip=s) :
    orient rev (p.input s) = emit (head p rev) (tail p rev) 9 0 (params s) := by
  rw [emitEq]
  cases rev with
  | false => rfl
  | true =>
    have z := Tenfold.reverse p.H p.L s
    rw [sym] at z
    exact z.symm

theorem sameMode (rev : Bool) (x : s.flip=s) (y : w.flip=w)
    (h : (p.input s).length=2*d+e) (_k : (q.input w).length=2*d+e)
    (eq : (orient rev (p.input s)).take d=(orient rev (q.input w)).take d)
    (small : e≤1) : p=q := by
  have pos : 2≤d := by
    rw [width] at h
    have a : 2≤p.part := by cases p <;> decide
    have b : 1≤(params s).length := by have := odd s; omega
    have c := Nat.mul_le_mul_left p.part b
    unfold cost at h
    omega
  have t := congrArg (List.take 2) eq
  rw [List.take_take,List.take_take,Nat.min_eq_left pos,view p rev x,view q rev y] at t
  have f (p : Mode) (s : Strip) :
      (emit (head p rev) (tail p rev) 9 0 (params s)).take 2 = (head p rev).take 2 := by
    cases p <;> cases rev <;> cases s <;> rfl
  rw [f,f] at t
  cases p <;> cases q <;> cases rev <;> first | rfl | contradiction

theorem middleRecovery (rev : Bool) (x : s.flip=s) (y : w.flip=w)
    (h : (p.input s).length=2*d+e) (k : (q.input w).length=2*d+e)
    (eq : (orient rev (p.input s)).take d=(orient rev (q.input w)).take d)
    (small : e≤1) : p=q ∧ s=w := by
  have z := sameMode rev x y h k eq small
  subst q
  refine ⟨rfl,?_⟩
  have enough : p.part≤d := by
    rw [width] at h
    have b : 1≤(params s).length := by have := odd s; omega
    have c := Nat.mul_le_mul_left p.part b
    unfold cost at h
    omega
  obtain ⟨n,rfl⟩ : ∃ n, d=p.part+n := ⟨d-p.part,by omega⟩
  obtain ⟨u,hu,eu⟩ := split small x h
  obtain ⟨v,hv,ev⟩ := split small y k
  have a : (head p rev).length=p.part := by cases p <;> cases rev <;> rfl
  have b : (tail p rev).length=p.part := by cases p <;> cases rev <;> rfl
  have ma : Marker 0 (head p rev) := by
    intro l
    cases p <;> cases rev <;> rfl
  have mb : Marker 9 (tail p rev) := by
    intro l
    cases p <;> cases rev <;> rfl
  rw [view p rev x,view p rev y,eu,ev,middle a b hu,middle a b hv] at eq
  rw [decodeFront ma mb eq,←ev] at eu
  simpa only [readId] using congrArg readParams eu

theorem projection {x y i j : Nat} (rev : Bool) (px : 0<x) (py : 0<y)
    (xhit : Ordinary.orbit 10 x i=10*x) (yhit : Ordinary.orbit 10 y j=10*y)
    (len : Ordinary.width 10 x=Ordinary.width 10 y)
    (eq : (orient rev ((Coded.digits ten x).reverse.map Fin.val)).take (Ordinary.width 10 x/2) =
      (orient rev ((Coded.digits ten y).reverse.map Fin.val)).take (Ordinary.width 10 y/2)) :
    i=j ∧ x=y := by
  obtain ⟨p,s,rfl,a,rfl⟩ := (Mode.classify px i).mp xhit
  obtain ⟨q,w,rfl,b,rfl⟩ := (Mode.classify py j).mp yhit
  obtain ⟨_,l,t⟩ := Mode.data p s
  obtain ⟨_,m,u⟩ := Mode.data q w
  rw [t,u,←len] at eq
  let D := Ordinary.width 10 (p.seed s)
  have h : (p.input s).length=2*(D/2)+D%2 := by unfold D; omega
  have k : (q.input w).length=2*(D/2)+D%2 := by unfold D; omega
  obtain ⟨rfl,rfl⟩ := middleRecovery rev a b h k eq (by omega)
  exact ⟨rfl,rfl⟩

#print axioms projection
end Tenfold
