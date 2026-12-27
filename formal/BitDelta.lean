import BitDisplay

/-! Two consecutive joint periods of a binary output. The
difference of the two states modulo three changes sign at each step. -/
namespace Ribbon.Binary
open Overlap Farey
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
variable {u v w m i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

def packed (a f : Bool) : State :=
  ⟨2*a.toNat+f.toNat,by cases a <;> cases f <;> decide⟩

def Reads (X Y : Word) (S : Nat → State) (m : Nat) :=
  ∀ i,i<m → go (X i) (Y i) (S i)=(S (i+1)).val

theorem packed_go : ∀ x y : Fin 2,∀ c d C D : Bool, Step x y c d C D →
    go x y (packed c d)=(packed C D).val := by unfold Step Column;decide +kernel

theorem readSegment (dx : Digits 2 X) (dy : Digits 2 Y) (h : Segment 2 X Y c d m) :
    Reads X Y (fun i => packed (c i) (d i)) m :=
  fun i hi => packed_go ⟨_,dx i⟩ ⟨_,dy i⟩ _ _ _ _ (h i hi)

def delta (a b : Nat) : Hue := num a-num b

theorem deltaStep : ∀ x y : Fin 2,∀ a b : State,go x y a<4 → go x y b<4 →
    delta (go x y a) (go x y b)=0-delta a b := by decide +kernel

theorem nonUnique : ∀ x y : Fin 2,∀ a b : State,go x y a<4 → go x y b<4 →
    delta a b=0 → a≠b → x.val=y.val ∧ go x y a=a.val ∧ go x y b=b.val := by decide +kernel

structure Twice (X Y : Word) (S : Nat → State) (w : Nat) : Prop where
  dx : Digits 2 X
  dy : Digits 2 Y
  px : Period X w
  py : Period Y w
  run : Reads X Y S (w+w)

theorem Twice.double (t : Twice X Y S w) (i) (h : i<w) :
    go (X i) (Y i) (S i)=(S (i+1)).val ∧
    go (X i) (Y i) (S (i+w))=(S (i+1+w)).val := by
  have u := t.run (i+w) (by omega)
  rw [t.px,t.py,show i+w+1=i+1+w by omega] at u
  exact ⟨t.run _ (by omega),u⟩

def diff (S : Nat → State) (w i : Nat) := delta (S i) (S (i+w))

theorem Twice.shift (t : Twice X Y S w) (i) (h : i≤w) :
    diff S w i=sig i (diff S w 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := t.double i (by omega)
    rw [shiftSig,←ih (by omega)]
    unfold diff
    rw [←a,←b]
    exact deltaStep ⟨_,t.dx i⟩ ⟨_,t.dy i⟩ _ _ (by rw [a];exact Fin.isLt _)
      (by rw [b];exact Fin.isLt _)

theorem Twice.separate (t : Twice X Y S w) (d : diff S w 0≠0) (i) (h : i≤w) :
    diff S w i≠0 := by
  rw [t.shift i h]
  unfold sig;split
  · exact d
  exact (show ∀ x : Hue,x≠0 → 0-x≠0 by decide) _ d

theorem Twice.same (t : Twice X Y S w) (e : diff S w 0=0) (ne : S 0≠S w)
    (i) (h : i<w) : X i=Y i := by
  have a : delta (S 0) (S w)=0 := by simpa [diff] using e
  have f (j) (l : j<w) :
      X j=Y j ∧ S (j+1)=S 0 ∧ S (j+1+w)=S w := by
    induction j with
    | zero =>
      obtain ⟨u,v⟩ := t.double 0 l
      rw [Nat.zero_add] at v
      have k := nonUnique ⟨_,t.dx 0⟩ ⟨_,t.dy 0⟩ (S 0) (S w)
        (by rw [u];exact Fin.isLt _) (by rw [v];exact Fin.isLt _) a ne
      exact ⟨k.1,Fin.ext (u.symm.trans k.2.1),Fin.ext (v.symm.trans k.2.2)⟩
    | succ j ih =>
      obtain ⟨_,x,y⟩ := ih (by omega)
      obtain ⟨u,v⟩ := t.double (j+1) l
      rw [x] at u;rw [y] at v
      have k := nonUnique ⟨_,t.dx (j+1)⟩ ⟨_,t.dy (j+1)⟩ (S 0) (S w)
        (by rw [u];exact Fin.isLt _) (by rw [v];exact Fin.isLt _) a ne
      exact ⟨k.1,Fin.ext (u.symm.trans k.2.1),Fin.ext (v.symm.trans k.2.2)⟩
  exact (f i h).1

theorem close (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v)
    (dx : Digits 2 X) (dy : Digits 2 Y) (p : Primitive X u) (q : Primitive Y v)
    (h : Segment 2 X Y c d (u*v+u*v))
    (e : diff (fun i => packed (c i) (d i)) (u*v) 0=0) : Realizable 2 u v := by
  let S := fun i => packed (c i) (d i)
  have t : Twice X Y S (u*v) := ⟨dx,dy,mulPeriod p.1 _,by rw [Nat.mul_comm];exact mulPeriod q.1 _,
    readSegment dx dy h⟩
  by_cases g : S 0=S (u*v)
  · have k := (show ∀ a b A B : Bool,packed a b=packed A B → a=A ∧ b=B by decide)
      (c 0) (d 0) (c (u*v)) (d (u*v)) g
    exact ⟨X,Y,dx,dy,p,q,Window.closeLoop (Nat.mul_pos (by omega) (by omega)) t.px t.py
      (by omega) h k.1 k.2⟩
  have big : u+v≤u*v := by
    have c := Nat.mul_le_mul_right v hu
    have d := Nat.mul_le_mul_left u hv
    omega
  exact (p.varied hu (Window.common (by omega) cop p.1 q.1
    (fun i hi => t.same e g i (by omega)))).elim

#print axioms close
end Ribbon.Binary
