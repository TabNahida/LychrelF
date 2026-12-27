import BitGrid

/-! A path is a single walk precisely when consecutive rows
overlap at the ends. Set the last of the four rows inclusive. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

variable {a b f g e : State} {P : Nat → Q}

def squash (P : Nat → Q) (v i : Nat) : State :=
  if i<v then (turn i (P i)).1
  else if i<2*v then (turn (i-v) (P (i-v))).2.1
  else if i<3*v then (turn (i-2*v) (P (i-2*v))).2.2.1
  else (turn (i-3*v) (P (i-3*v))).2.2.2

theorem unfoldSquare (odd : v%2=1) (l : P 0=(a,b,f,g)) (r : P v=(f,b,e,g))
    (i) (hi : i≤v) : square (squash P v) v i=P i := by
  have all (j) (h : j<v) :
      (squash P v j,squash P v (j+v),squash P v (j+2*v),squash P v (j+3*v))=turn j (P j) := by
    unfold squash
    rw [ite_eq_left h,ite_eq_right (by omega : ¬j+v<v),
      ite_eq_left (by omega : j+v<2*v),ite_eq_right (by omega : ¬j+2*v<v),
      ite_eq_right (by omega : ¬j+2*v<2*v),ite_eq_left (by omega : j+2*v<3*v),
      ite_eq_right (by omega : ¬j+3*v<v),ite_eq_right (by omega : ¬j+3*v<2*v),
      ite_eq_right (by omega : ¬j+3*v<3*v),Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.add_sub_cancel]
  unfold square
  by_cases t : i<v
  · rw [all _ t,back]
  have k : i=v := by omega
  subst i
  have u := all 0 (by omega)
  simp only [l,turn,ite_true,Nat.zero_add,Prod.mk.injEq] at u
  have last : squash P v (v+3*v)=e := by
    unfold squash
    rw [ite_eq_right (by omega : ¬v+3*v<v),ite_eq_right (by omega : ¬v+3*v<2*v),
      ite_eq_right (by omega : ¬v+3*v<3*v),Nat.add_sub_cancel,r,turn,ite_eq_right (by omega)]
  rw [show v+v=2*v by omega,show v+2*v=3*v by omega,u.2.1,u.2.2.1,u.2.2.2,last,r,
    turn,ite_eq_right (by omega)]

def unfoldPath (Y : Word) (l : Q) : Nat → Q
  | 0 => l
  | i+1 => hop (unfoldPath Y l i) (Y i)

theorem restore (odd : v%2=1) (dy : Digits 2 Y) (q : Period Y v)
    (h : Path (a,b,f,g) (sample Y 0 v) (f,b,e,g)) :
    ∃ S,Reads first Y S (4*v) ∧ S 0=a := by
  let P := unfoldPath Y (a,b,f,g)
  have t : P 0=(a,b,f,g) := rfl
  obtain ⟨u,w⟩ := (follow dy P (i:=0) (n:=v) (fun _ _ _ => rfl)).mp h
  rw [Nat.zero_add] at u w
  refine ⟨squash P v, (grid odd q _).mpr ?_,?_⟩
  · intro i hi
    rw [unfoldSquare odd t u _ (by omega),unfoldSquare odd t u _ hi]
    exact ⟨w i (by omega) hi,rfl⟩
  unfold squash;rw [ite_eq_left (by omega : 0<v),t];rfl

theorem translate (odd : v%2=1) (dy : Digits 2 Y) (q : Period Y v)
    (h : Reads first Y S (4*v)) :
    Path (S 0,S v,S (2*v),S (3*v)) (sample Y 0 v) (S (2*v),S v,S (4*v),S (3*v)) := by
  have t := (grid odd q S).mp h
  have p := follow dy (square S v) (n:=v) (i:=0)
    (r:=(S (2*v),S v,S (4*v),S (3*v))) (fun j _ l => (t j (by omega)).2)
  have e : square S v 0=(S 0,S v,S (2*v),S (3*v)) := by simp [square,turn]
  rw [e] at p
  apply p.mpr
  refine ⟨?_,fun j _ l => (t _ (by omega)).1⟩
  rw [Nat.zero_add,square,turn,ite_eq_right (by omega),
    show v+v=2*v by omega,show v+2*v=3*v by omega,show v+3*v=4*v by omega]

theorem toSegment (dy : Digits 2 Y) (h : Reads first Y S n) :
    Segment 2 first Y (fun i => low (S i)) (fun i => high (S i)) n := by
  intro i hi
  have j := h i hi
  have f := column ⟨_,dig i⟩ ⟨_,dy i⟩ _ (by rw [j];exact Fin.isLt _)
  dsimp only at f;rw [j] at f;exact f

#print axioms restore
#print axioms translate
end Ribbon.Binary.Four
