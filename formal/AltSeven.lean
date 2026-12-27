import AltDistinct

/-! In base four the joint four-column calculation also applies
when the two copies overlap at a single column. -/
namespace Ribbon.Farey.AltCount
open Overlap
set_option maxHeartbeats 3200000
variable {x z : Nat} {w : List Nat}

theorem oneSeven (lt : x<z) (h : Shows 4 3 7 (x,z,w)) :
    (x,z,w)=(1,3,[0,2,2]) := by
  obtain ⟨_,hz,_,len,Y,g,dy,py,c,d,r⟩ := h
  let S := fun i => 2*(c i).toNat+(d i).toNat
  have val (i) : S i<4 ∧ S i/2=(c i).toNat ∧ S i%2=(d i).toNat := by
    unfold S;cases c i <;> cases d i <;> decide
  have e (i) (l : i<7) : Edge 4 (alt x z i) (Y i) (S i) (S (i+1)) := by
    refine ⟨(val _).1,(val _).1,dy i,?_⟩
    rw [col,(val i).2.1,(val i).2.2,(val (i+1)).2.1,(val (i+1)).2.2]
    exact r i l
  have a : Edge 4 z (Y 0) (S 3) (S 4) := by rw [←py.1 0];exact e 3 (by decide)
  have v : Shared 4 x z (S 0) (S 3) (S 4) (S 7) (Y 0) (Y 1) (Y 2) (Y 0) := by
    refine ⟨S 1,S 2,S 3,S 4,S 5,S 6,e 0 (by decide),a,e 1 (by decide),?_,
      e 2 (by decide),?_,a,?_⟩
    · rw [←py.1 1];exact e 4 (by decide)
    · rw [←py.1 2];exact e 5 (by decide)
    rw [←py.1 0,←py.1 (0+3)];exact e 6 (by decide)
  rcases restrict (by decide) lt hz v with
    ⟨_,_,u,t,_,_⟩|⟨_,_,_,_,u,t,_⟩|⟨_,f,l,_,_,_,_,b,i,j,_⟩
  · rw [u,t] at a;simp [Edge,col] at a;omega
  · rw [u,t] at a;simp [Edge,col] at a;omega
  have g0 := g 0 (by omega)
  have g1 := g 1 (by omega)
  have g2 := g 2 (by omega)
  rw [b] at g0;rw [i] at g1;rw [j] at g2
  match w with
  | [_,_,_] => simp at g0 g1 g2;rw [f,l,g0,g1,g2]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem orderRecord {b v m : Nat} (hb : 2≤b) (e : Can b 2 v m) :
    ∃ a : Record,a.1<a.2.1 ∧ Shows b v m a := by
  obtain ⟨X,Y,c,d,dx,dy,px,py,r⟩ := e
  have ex : X=alt (X 0) (X 1) := by
    funext i;rw [cycleTwo px.1 i]
    unfold alt;split
    · rename_i f;rw [f]
    rw [show i%2=1 by omega]
  have g : Shows b v m (X 0,X 1,(List.range v).map Y) := by
    refine ⟨dx 0,dx 1,unequalTwo px,by simp,Y,?_,dy,py,c,d,?_⟩
    · intro i hi;simp at hi;simp [hi]
    exact ex ▸ r
  by_cases a : X 0<X 1
  · exact ⟨_,a,g⟩
  refine ⟨_,?_,g.complemented hb⟩
  have := unequalTwo px
  have u := dx 0;have z := dx 1
  simp only [flip,turn,ite_eq_left u,ite_eq_left z];omega

theorem sevenCount : Card (Shows 4 3 7) 2 := by
  apply double (by decide) (n:=1)
  obtain ⟨⟨x,z,w⟩,lt,h⟩ := orderRecord (by decide) special4
  apply Card.singleton (x,z,w)
  rintro ⟨i,j,s⟩
  constructor
  · rintro ⟨f,g⟩;exact (oneSeven f g).trans (oneSeven lt h).symm
  intro e;rw [e];exact ⟨lt,h⟩

#print axioms sevenCount
end Ribbon.Farey.AltCount
