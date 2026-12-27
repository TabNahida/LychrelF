import QuadCore

/-! A gate describes three fixed-width additions and one buffered digit. -/
namespace Quaternary
open Coded
set_option maxHeartbeats 4000000
variable {x y z u v : Tape} {a f i j : Digit} {k m n t : Nat}

structure Gate where
  A : Bit
  F : Bit
  B : Bit
  D : Bit
  a : Bit
  f : Bit
  z : Digit
  deriving DecidableEq

def G : Gate := ⟨1,0,1,0,0,1,3⟩
def J : Gate := ⟨0,1,1,0,1,0,0⟩

def Step (p : Gate) (x y : Tape) :=
  ∃ u v w, Row p.A p.F x u ∧ Row p.B p.D u v ∧ Row p.a p.f v w ∧ y=p.z::w

variable {p q : Gate} {A F : Bit}

theorem Step.len (h : Step p x y) : y.length=x.length+1 := by
  obtain ⟨_,_,_,a,b,c,rfl⟩ := h
  rw [List.length_cons,c.len,b.len,a.len]

def bits : List Bit := [0,1]
def digits4 : List Digit := [0,1,2,3]
def sums : List Nat := [0,1,2,3,4,5,6]
theorem inBits (d : Bit) : d ∈ bits := by revert d;decide
theorem inDigits (d : Digit) : d ∈ digits4 := by revert d;decide
theorem inSums (a f : Digit) : a.val+f.val ∈ sums := by
  revert a f;decide

def bit (x : Nat) : Bit := ⟨x%2,by omega⟩
def digit (x : Nat) : Digit := ⟨x%4,by omega⟩
def pick (x : Nat) (a f k : Bit) : Option (Nat × Bit) :=
  if (x+k.val)/4=a.val then
    some ((x+k.val)%4+(x+f.val)%4,bit ((x+f.val)/4))
  else none

def push (p : Gate) (x : Nat) (k m n : Bit) : List (Nat × Gate) :=
  match pick x p.A p.F k with
  | none => []
  | some (s,L) =>
    match pick s p.B p.D m with
    | none => []
    | some (t,M) =>
      if (t+n.val)/4=p.a.val then
        [(p.z.val+(t+p.f.val)%4,⟨k,L,m,M,n,bit ((t+p.f.val)/4),digit (t+n.val)⟩)]
      else []

def moves (p : Gate) (x : Nat) :=
  bits.flatMap fun k => bits.flatMap fun m => bits.flatMap fun n => push p x k m n

theorem pickOK {x : Nat} {H l : Digit} {k L : Bit}
    (g : x+k.val=4*A.val+H.val) (b : x+F.val=4*L.val+l.val) :
    pick x A F k=some (H.val+l.val,L) := by
  unfold pick
  rw [ite_eq_left (by omega),show (x+k.val)%4=H.val by omega,
    show (x+F.val)%4=l.val by omega,
    show bit ((x+F.val)/4)=L by apply Fin.ext;unfold bit;dsimp;omega]

theorem finishOK {x : Nat} {H l : Digit} {k L : Bit}
    (g : x+k.val=4*A.val+H.val) (b : x+F.val=4*L.val+l.val) :
    (x+k.val)/4=A.val ∧ (x+F.val)%4=l.val ∧ bit ((x+F.val)/4)=L ∧ digit (x+k.val)=H :=
  ⟨by omega,by omega,by apply Fin.ext;unfold bit;dsimp;omega,
    by apply Fin.ext;unfold digit;dsimp;omega⟩

theorem Step.split (h : Step p (frame i x j) y) :
    ∃ v l r, y=frame p.z v l ∧ Step r x v ∧
      (p.z.val+l.val,r) ∈ moves p (i.val+j.val) := by
  obtain ⟨u,v,w,g,b,c,rfl⟩ := h
  obtain ⟨H,t,l,k,L,rfl,h1,a1,a2⟩ := g.split
  obtain ⟨R,d,e,m,M,rfl,h2,b1,b2⟩ := b.split
  obtain ⟨Z,o,r,n,N,rfl,h3,c1,c2⟩ := c.split
  refine ⟨Z::o,r,⟨k,L,m,M,n,N,Z⟩,rfl,⟨t,d,o,h1,h2,h3,rfl⟩,
    List.mem_flatMap.mpr ⟨k,inBits k,List.mem_flatMap.mpr ⟨m,inBits m,
      List.mem_flatMap.mpr ⟨n,inBits n,?_⟩⟩⟩⟩
  unfold push
  rw [pickOK a1 a2]
  dsimp only
  rw [pickOK b1 b2]
  dsimp only
  obtain ⟨e1,e2,e3,e4⟩ := finishOK c1 c2
  rw [ite_eq_left e1,e2,e3,e4]
  exact List.mem_cons_self

def empty (p : Gate) : Bool := p.A==p.F && p.B==p.D && p.a==p.f

def single (p : Gate) (d : Digit) : Option Digit :=
  let x := 2*d.val+p.F.val
  let y := 2*(x%4)+p.D.val
  let z := 2*(y%4)+p.f.val
  if x/4=p.A.val ∧ y/4=p.B.val ∧ z/4=p.a.val then some (digit z) else none

theorem Row.nil (h : Row A F [] x) : A=F ∧ x=[] := by
  obtain rfl : x=[] := List.length_eq_zero_iff.mp h.len
  have e := h.eq
  change 0+F.val=A.val*1+0 at e
  exact ⟨Fin.ext (by omega),rfl⟩

theorem Row.one (h : Row A F [i] x) :
    ∃ l, x=[l] ∧ (2*i.val+F.val)/4=A.val ∧ (2*i.val+F.val)%4=l.val := by
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp h.len
  have e := h.eq
  change i.val+i.val+F.val=A.val*4+l.val at e
  exact ⟨l,rfl,by omega,by omega⟩

theorem Step.nil (h : Step p [] x) : empty p=true ∧ x=[p.z] := by
  obtain ⟨_,_,_,u,v,w,rfl⟩ := h
  obtain ⟨e,rfl⟩ := u.nil
  obtain ⟨g,rfl⟩ := v.nil
  obtain ⟨f,rfl⟩ := w.nil
  exact ⟨by simp [empty,e,g,f],rfl⟩

theorem Step.one (h : Step p [i] x) : ∃ l, single p i=some l ∧ x=frame p.z [] l := by
  obtain ⟨_,_,_,u,v,w,rfl⟩ := h
  obtain ⟨d,rfl,e1,e2⟩ := u.one
  obtain ⟨a,rfl,g1,g2⟩ := v.one
  obtain ⟨b,rfl,f1,f2⟩ := w.one
  refine ⟨b,?_,rfl⟩
  unfold single
  dsimp only
  rw [e2,g2,ite_eq_left ⟨e1,g1,f1⟩]
  exact congrArg some (Fin.ext f2)

end Quaternary
