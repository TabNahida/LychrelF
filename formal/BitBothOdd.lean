import BitInterior

/-! For two odd periods, both potentials can be read on a single
rectangle of size 2u by v. Its boundary requires no extra column. -/
namespace Ribbon.Binary
open Overlap Farey
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
variable {u v w m i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

theorem bothOdd (hu : 2≤u) (hv : 2≤v) (ou : u%2=1) (ov : v%2=1) (cop : Nat.Coprime u v)
    (a : Can 2 u v (u*v+u*v)) : False := by
  obtain ⟨X,Y,c,d,dx,dy,p,q,h⟩ := a
  obtain ⟨B,b,rb⟩ := oddReturn q.1 ov
  let A := path X (B 0-carry (c 0) (d 0))
  have z : Tone X A := pathTone _ _
  have ra := twiceReturn z p.1 ou
  have step (i) (hi : i<u*v+u*v) :=
    table ⟨_,dx i⟩ ⟨_,dy i⟩ _ _ _ _ (B i) (h i hi)
  have eq (i) (hi : i≤u*v+u*v) : A i=B i-carry (c i) (d i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [z,b,ih (by omega)]
      exact (step i hi).1.symm
  have px : Period X (2*u) := by rw [Nat.mul_comm];exact mulPeriod p.1 _
  have py := q.1
  apply clash (by omega : 0<2*u) (by omega : 0<v) px py dx dy (p.varied hu) (q.varied hv)
    z b ra rb
  apply independent (by omega) ((prime2 ov).mul_left cop) px py ra rb
  intro i
  let k := i%((2*u)*v)
  have x : k%(2*u)=i%(2*u) := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
  have y : k%v=i%v := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
  have l : k<u*v+u*v := by
    rw [←Nat.two_mul,←Nat.mul_assoc]
    exact Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
  rw [←periodic_mod px i,←x,periodic_mod px,←periodic_mod py i,←y,periodic_mod py,
    ←ra.residue x,←rb.residue y,eq k (by omega)]
  exact (step k l).2

#print axioms bothOdd
end Ribbon.Binary
