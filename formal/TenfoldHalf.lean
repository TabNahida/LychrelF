import TenfoldCalc

/-! Length parameters read from one end. Symmetry makes the
choice of the first half unique, including the middle run. -/
namespace Tenfold
open PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {s t : Strip} {a n e : Nat} {u v : List Nat} {p : Mode}

def params : Strip → List Nat
  | tip g => [g]
  | add g h s => g::h::params s

def readParams : List Nat → Strip
  | [] => tip 0
  | [g] => tip g
  | g::h::u => add g h (readParams u)

theorem readId (s : Strip) : readParams (params s)=s := by
  induction s <;> simp_all [params,readParams]

theorem odd (s : Strip) : (params s).length%2=1 := by
  induction s <;> simp [params] <;> omega

theorem represented {u : List Nat} (l : u.length%2=1) : params (readParams u)=u := by
  match u with
  | [] => simp at l
  | [_] => rfl
  | a::b::u =>
    simp only [List.length_cons] at l
    rw [readParams,params,represented (u:=u) (by omega)]

theorem turn (s : Strip) : params s.flip=(params s).reverse := by
  have snoc (g h : Nat) (t : Strip) : params (t.put h g)=params t++[h,g] := by
    induction t <;> simp_all [params,put]
  induction s <;> simp_all [Strip.flip,params]

def cost (a : Nat) (u : List Nat) := u.sum+a*u.length
def complete (a n e : Nat) (u : List Nat) := u++(2*(n-cost a u)+e)::u.reverse

theorem consCost (a i : Nat) (u : List Nat) :
    cost a (i::u) = i+a+cost a u := by simp [cost,Nat.mul_add]; omega

def Mode.part (p : Mode) := p.H.length

theorem width (p : Mode) (s : Strip) :
    (p.input s).length=p.part+cost p.part (params s) := by
  have eqH : p.H.length=p.part := rfl
  have eq : p.L.length=p.part := by cases p <;> rfl
  induction s with
  | tip g =>
    simp [Mode.input,packet,word,params,cost,RadixShift.size,eq,eqH]
  | add g h s ih =>
    unfold Mode.input at *
    simp only [word,packet,List.length_append,RadixShift.size,lenBlank,params,consCost,ih,eq,
      eqH]
    omega

theorem fit (ok : cost a u ≤ n) :
    (complete a n e u).length%2=1 ∧ (complete a n e u).reverse=complete a n e u ∧
    a+cost a (complete a n e u)=2*(a+n)+e := by
  simp only [complete,cost,List.sum_append,List.sum_reverse,List.sum_cons,List.reverse_append,
    List.reverse_cons,List.reverse_reverse,List.length_append,List.length_cons,
    List.length_reverse,List.append_assoc,List.singleton_append,Nat.mul_add,Nat.mul_one] at *
  exact ⟨by omega,trivial,by omega⟩

theorem half {l : List Nat} (o : l.length%2=1) (q : l.reverse=l) :
    ∃ u j, l=u++j::u.reverse := by
  let m := l.length/2
  have e : l.length-m=m+1 := by unfold m; omega
  cases d : l.drop m with
  | nil =>
    have := congrArg List.length d
    rw [List.length_drop,List.length_nil] at this
    omega
  | cons j y =>
    have f : (l.take m).reverse=y := by
      rw [List.reverse_take,q,e,← List.drop_drop,d]
      rfl
    exact ⟨l.take m,j,by rw [f,←d,List.take_append_drop]⟩

theorem split (small : e≤1) (sym : s.flip=s)
    (size : (p.input s).length=2*(p.part+n)+e) :
    ∃ u, cost p.part u ≤ n ∧ params s=complete p.part n e u := by
  obtain ⟨u,j,eq⟩ := half (odd s) (by rw [← turn,sym])
  rw [width,eq] at size
  simp only [cost,List.sum_append,List.sum_cons,List.sum_reverse,List.length_append,
    List.length_cons,List.length_reverse,Nat.mul_add,Nat.mul_one] at size
  refine ⟨u,by unfold cost; omega,?_⟩
  rw [eq,complete,show 2*(n-cost p.part u)+e=j by unfold cost; omega]

theorem halfUnique (z : complete a n e u=complete a n e v) : u=v := by
  have t := congrArg List.length z
  simp [complete] at t
  exact List.append_inj_left z (by omega)

end Tenfold
