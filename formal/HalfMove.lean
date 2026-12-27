import HalfBound

/-! Read one pair at each end. A gate also remembers the leading bit still to emit. -/
namespace Half
open Coded
set_option maxHeartbeats 2600000
variable {x y z : Bits} {a f i j : Bit}

theorem Row.split (h : Row a f (frame i x j) y) :
    ∃ H v l k L, y=frame H v l ∧ Row k L x v ∧
      i.val+j.val+k.val=2*a.val+H.val ∧ i.val+j.val+f.val=2*L.val+l.val := by
  obtain ⟨H,v,l,rfl⟩ := Half.split y (by rw [h.len,frameLen];omega)
  have len := h.len
  rw [frameLen,frameLen] at len
  have g : v.length=x.length := by omega
  have e := h.eq
  rw [frameSum,frameLen,Nat.pow_add,frameVal,g,show (2:Nat)^2=4 by decide,
    ← Nat.mul_assoc a.val (2^x.length) 4] at e
  let L : Bit := ⟨(i.val+j.val+f.val)/2,by omega⟩
  have lo : i.val+j.val+f.val=2*L.val+l.val := by unfold L;dsimp;omega
  have t := small x.reverse
  rw [List.length_reverse] at t
  have u := small v
  rw [g] at u
  have q : (i.val+j.val)*2^x.length+value x+value x.reverse+L.val=
      (2*a.val+H.val)*2^x.length+value v := by
    rw [Nat.add_mul (2*a.val),Nat.mul_assoc 2]
    unfold mirrorSum at e
    omega
  obtain ⟨k,b⟩ := mulStep _ _ _ _ _ _ _ (Nat.two_pow_pos _) (small x) t u (by omega) q
  rw [←b,Nat.add_mul (i.val+j.val)] at q
  exact ⟨H,v,l,k,L,rfl,⟨g,by unfold mirrorSum;omega⟩,b,lo⟩

structure Gate where
  A : Bit
  F : Bit
  a : Bit
  f : Bit
  z : Bit
  deriving DecidableEq

def root : Gate := ⟨1,0,0,1,1⟩

def Output (p : Gate) (x y : Bits) := ∃ v, y=p.z::v ∧ Raw p.A p.F p.a p.f x v
def Window (p q : Gate) (x y : Bits) := ∃ v, Output p x v ∧ Output q v y

def bits : List Bit := [0,1]
theorem inBits (a : Bit) : a ∈ bits := by revert a;decide

def remBit (n : Nat) : Bit := ⟨n%2,by omega⟩
def pick (x : Nat) (a f k : Bit) : Option (Nat × Bit) :=
  if (x+k.val)/2=a.val then
    some ((x+k.val)%2+(x+f.val)%2,remBit ((x+f.val)/2))
  else none

def push (p : Gate) (x : Nat) (k m : Bit) : List (Nat × Gate) :=
  match pick x p.A p.F k with
  | none => []
  | some (s,L) =>
    if (s+m.val)/2=p.a.val then
      [(p.z.val+(s+p.f.val)%2,⟨k,L,m,remBit ((s+p.f.val)/2),remBit (s+m.val)⟩)]
    else []

def moves (p : Gate) (x : Nat) :=
  bits.flatMap fun k => bits.flatMap fun m => push p x k m

variable {p q : Gate}

theorem pickOK {x : Nat} {H l k L : Bit}
    (g : x+k.val=2*a.val+H.val) (b : x+f.val=2*L.val+l.val) :
    pick x a f k=some (H.val+l.val,L) := by
  unfold pick
  rw [ite_eq_left (by omega),show (x+k.val)%2=H.val by omega,
    show (x+f.val)%2=l.val by omega,
    show remBit ((x+f.val)/2)=L by apply Fin.ext;unfold remBit;dsimp;omega]

theorem Output.split (h : Output p (frame i x j) y) :
    ∃ H v l r, y=frame H v l ∧ Output r x v ∧
      (H.val+l.val,r) ∈ moves p (i.val+j.val) := by
  obtain ⟨w,rfl,d,u,c⟩ := h
  obtain ⟨H,t,l,k,L,rfl,h1,g,b⟩ := u.split
  obtain ⟨Z,o,r,m,R,rfl,h2,j1,j2⟩ := c.split
  refine ⟨p.z,Z::o,r,⟨k,L,m,R,Z⟩,rfl,⟨o,rfl,t,h1,h2⟩,
    List.mem_flatMap.mpr ⟨k,inBits k,List.mem_flatMap.mpr ⟨m,inBits m,?_⟩⟩⟩
  unfold push
  rw [pickOK g b]
  dsimp only
  rw [ite_eq_left (by omega),show (H.val+l.val+p.f.val)%2=r.val by omega,
    show remBit ((H.val+l.val+p.f.val)/2)=R by apply Fin.ext;unfold remBit;dsimp;omega,
    show remBit (H.val+l.val+m.val)=Z by apply Fin.ext;unfold remBit;dsimp;omega]
  exact List.mem_cons_self

structure Exit where
  t : Nat
  p : Gate
  q : Gate
  deriving DecidableEq

def windows (p q : Gate) (s : Nat) : List Exit :=
  (moves p s).flatMap fun (r,a) => (moves q r).map fun (t,b) => ⟨t,a,b⟩

theorem Window.split (h : Window p q (frame i x j) y) :
    ∃ H v l a b, y=frame H v l ∧ Window a b x v ∧
      Exit.mk (H.val+l.val) a b ∈ windows p q (i.val+j.val) := by
  obtain ⟨z,g,k⟩ := h
  obtain ⟨m,w,n,a,rfl,f,s⟩ := g.split
  obtain ⟨H,v,l,b,rfl,t,r⟩ := k.split
  exact ⟨H,v,l,a,b,rfl,⟨w,f,t⟩,
    List.mem_flatMap.mpr ⟨_,s,List.mem_map.mpr ⟨_,r,rfl⟩⟩⟩

#print axioms Window.split
end Half
