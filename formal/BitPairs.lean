import BitDelta

/-! Local restrictions when the two copies use different residues.
Two identical double bits cannot align. The third digit controls
the case of two opposite double bits. -/
namespace Ribbon.Binary
open Overlap Farey
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
variable {u v w m i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

def Two (x y z a p : Nat) :=
  go x y p<4 ∧ go z a (go x y p)<4

def Three (x y z a h k p : Nat) :=
  Two x y z a p ∧ go h k (go z a (go x y p))<4

theorem noPair : ∀ x : Fin 2,∀ p q : State,delta p q≠0 →
    Two x x x x p → Two x x x x q → False := by unfold Two;decide +kernel

theorem noTriple : ∀ x y a h k : Fin 2,∀ p q : State,delta p q≠0 → x≠a →
    Three x y x a h k p → Three x y x a h k q →
    (h.val=x.val → y.val=x.val) ∧ (y.val=x.val → k.val≠x.val → h.val=x.val) := by
  unfold Three Two;decide +kernel

theorem tripleFlip : ∀ x y a h : Fin 2,∀ p q : State,delta p q≠0 →
    Three x y x a x h p → Three x y x a x h q → y.val=x.val ∧ a.val≠x.val := by
  unfold Three Two;decide +kernel

theorem Twice.both (t : Twice X Y S w) (l : i+1<w) :
    Two (X i) (Y i) (X (i+1)) (Y (i+1)) (S i) ∧
    Two (X i) (Y i) (X (i+1)) (Y (i+1)) (S (i+w)) := by
  obtain ⟨a,b⟩ := t.double i (by omega)
  obtain ⟨e,f⟩ := t.double (i+1) l
  unfold Two;rw [a,b,e,f]
  exact ⟨⟨Fin.isLt _,Fin.isLt _⟩,Fin.isLt _,Fin.isLt _⟩

theorem Twice.bothThree (t : Twice X Y S w) (l : i+2<w) :
    Three (X i) (Y i) (X (i+1)) (Y (i+1)) (X (i+2)) (Y (i+2)) (S i) ∧
    Three (X i) (Y i) (X (i+1)) (Y (i+1)) (X (i+2)) (Y (i+2)) (S (i+w)) := by
  obtain ⟨a,b⟩ := t.double i (by omega)
  obtain ⟨e,f⟩ := t.double (i+1) (by omega)
  obtain ⟨g,h⟩ := t.double (i+2) l
  obtain ⟨u,v⟩ := t.both (i:=i) (by omega)
  refine ⟨⟨u,?_⟩,v,?_⟩
  · rw [a,e,g];exact Fin.isLt _
  rw [b,f,h];exact Fin.isLt _

theorem localTwo (t : Twice X Y S w) (d : diff S w 0≠0) (l : i+1<w)
    (e : X i=X (i+1)) (f : Y i=Y (i+1)) : X i≠Y i := by
  intro eq
  obtain ⟨a,b⟩ := t.both l
  rw [←e,←f,←eq] at a b
  exact noPair ⟨_,t.dx i⟩ _ _ (t.separate d i (by omega)) a b

theorem localThree (t : Twice X Y S w) (d : diff S w 0≠0) (l : i+2<w)
    (e : X i=X (i+1)) (f : X i≠Y (i+1)) :
    (X (i+2)=X i → Y i=X i) ∧ (Y i=X i → Y (i+2)≠X i → X (i+2)=X i) := by
  obtain ⟨a,b⟩ := t.bothThree l
  rw [←e] at a b
  exact noTriple ⟨_,t.dx i⟩ ⟨_,t.dy i⟩ ⟨_,t.dy (i+1)⟩ ⟨_,t.dx (i+2)⟩ ⟨_,t.dy (i+2)⟩
    _ _ (t.separate d i (by omega)) (fun c => f (congrArg Fin.val c)) a b

theorem coord (_hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (i j : Nat) (l : i<u) :
    ∃ k,k<u*v ∧ Shift X k=Shift X i ∧ Shift Y k=Shift Y j ∧ k%v=j%v ∧ k+(u-i)≤u*v := by
  obtain ⟨a,h⟩ := align hv cop i j
  let k := i+u*(a%v)
  have f : k<u*v := by
    have t := Nat.mul_le_mul_left u (show a%v+1≤v from Nat.mod_lt a hv)
    rw [Nat.mul_succ] at t;unfold k;omega
  have y : k%v=j%v := by
    unfold k;rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←Nat.add_mod];exact h
  refine ⟨k,f,?_,?_,y,?_⟩
  · rw [←shiftRem px k,show k%u=i by unfold k;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]]
  · rw [←shiftRem py k,y,shiftRem py]
  have r := Nat.mul_le_mul_left u (show a%v+1≤v from Nat.mod_lt a hv)
  rw [Nat.mul_succ] at r;unfold k;omega

#print axioms noTriple
end Ribbon.Binary
