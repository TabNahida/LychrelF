import PanelRow

namespace DecimalPanel
open DecimalStrip (Gate Cell ten W cut factor O)
set_option maxHeartbeats 1500000
variable {x y i j k n a b c f h l t u v : Nat}

open Middle (pair high low next upper lower)
variable {d : Nat} {G : Nat → Gate} {p : Nat → Nat}

theorem GoodRow.entry (r : GoodRow x (factor x) G p) (h : j<W x) :
    ∃ u v, Cell (factor x) (G j) (G (j+1)) (pair ten x j) u v ∧ p j=u+v :=
  (r.fit j h).2.2.2

theorem high_independent {A B C D E m n : Nat} (r : d=1 ∨ d=10)
    (s : a+10*A=d*h+C+9) (t : a+10*B=d*l+D+9)
    (u : b+10*C=d*m+E+9) (v : b+10*D=d*n+E+9)
    (p : m≤9) (q : n≤9) : C=D := by
  rcases r with rfl|rfl <;> omega

theorem GoodRow.backwards (r : GoodRow x (factor x) G p) (h : j+1<W x)
    (s : G (j+2)=cut x (j+2)) : G (j+1)=cut x (j+1) := by
  obtain ⟨_,_,a,_⟩ := r.entry (j:=j) (by omega)
  obtain ⟨_,_,b,_⟩ := r.entry h
  have u := DecimalStrip.at_cell (x:=x) (j:=j) (by omega)
  have v := DecimalStrip.at_cell h
  rw [s] at b
  have t := high_independent (DecimalStrip.factor_cases x)
    a.2.2.2.1 u.2.2.2.1 b.2.2.2.1 v.2.2.2.1 b.2.1 v.2.1
  exact DecimalStrip.equal_gate t (r.low_eq (by omega))

theorem GoodRow.restore (pos : 0<x) (r : GoodRow x (factor x) G p)
    (h : j≤W x) : G j=cut x j := by
  have a (i : Nat) : G (W x-i)=cut x (W x-i) := by
    induction i with
    | zero => rw [Nat.sub_zero,r.finish,right_edge pos]
    | succ i ih =>
      by_cases e : W x-(i+1)=0
      · rw [e,r.start,left_edge pos]
      obtain ⟨k,f⟩ : ∃ k, W x-(i+1)=k+1 := ⟨W x-i-2,by omega⟩
      rw [f]
      exact r.backwards (by omega) (by rwa [show k+2=W x-i by omega])
  simpa only [Nat.sub_sub_self h] using a (W x-j)

theorem GoodRow.output (pos : 0<x) (r : GoodRow x (factor x) G p)
    (h : j<W x) : p j=pair ten (next 10 x) j := by
  obtain ⟨_,_,a,t⟩ := r.entry h
  rw [r.restore pos (by omega),r.restore pos (by omega)] at a
  have b := DecimalStrip.at_cell h
  obtain ⟨_,_,_,l,u⟩ := a
  obtain ⟨_,_,_,n,m⟩ := b
  unfold pair at *
  rcases DecimalStrip.factor_cases x with z|z <;> rw [z] at l n <;> omega

theorem new_pair (e : W (next 10 x)=W x+1) :
    pair ten (next 10 x) (W x)=pair ten (next 10 x) 0 := by
  have h : high ten (next 10 x) (W x)=low ten (next 10 x) (W (next 10 x)-1-W x) :=
    Middle.reflected _ (show W x<W (next 10 x) by omega)
  have l : high ten (next 10 x) 0=low ten (next 10 x) (W (next 10 x)-1-0) :=
    Middle.reflected _ (show 0<W (next 10 x) by omega)
  rw [e,show W x+1-1-W x=0 by omega] at h
  rw [e,show W x+1-1-0=W x by omega] at l
  unfold pair;omega

end DecimalPanel
