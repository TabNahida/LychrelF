import BitMarks
import BitBothOdd

/-! More than two joint periods force an unbounded binary match
for any coprime pair, even when both periods are odd. -/
namespace Ribbon.Binary
open Overlap Farey
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
variable {u v w m i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

theorem halfClosure (hu : 2≤u) (hv : 2≤v) (odd : v%2=1) (cop : Nat.Coprime u v)
    (a : Can 2 u v (u*v+u*v)) : u=2 := by
  by_cases e : u%2=0
  · obtain ⟨X,Y,c,d,dx,dy,p,q,h⟩ := a
    let S := fun i => packed (c i) (d i)
    have t : Twice X Y S (u*v) := ⟨dx,dy,mulPeriod p.1 _,by rw [Nat.mul_comm];exact mulPeriod q.1 _,
      readSegment dx dy h⟩
    by_cases g : diff S (u*v) 0=0
    · exact (oddSide hu hv odd cop (close hu hv cop dx dy p q h g)).1
    exact alternatingLow hu hv e odd cop p q t g
  exact (bothOdd hu hv (by omega) odd cop a).elim

theorem oddClosure (hu : 2≤u) (hv : 2≤v) (odd : v%2=1) (cop : Nat.Coprime u v)
    (a : Can 2 u v (u*v+u*v+1)) : Realizable 2 u v := by
  have l := halfClosure hu hv odd cop (a.take (by omega))
  subst u
  obtain ⟨X,Y,c,d,dx,dy,p,q,h⟩ := a
  let S := fun i => packed (c i) (d i)
  have f : Segment 2 X Y c d (2*v+2*v) := fun i hi => h i (by omega)
  have t : Twice X Y S (2*v) := ⟨dx,dy,mulPeriod p.1 _,by rw [Nat.mul_comm];exact mulPeriod q.1 _,
    readSegment dx dy f⟩
  by_cases g : diff S (2*v) 0=0
  · exact close hu hv cop dx dy p q f g
  exact (oddWalk odd p q.1 t g (readSegment dx dy h)).elim

theorem sharpWindow (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v) (l : 2*(u*v)<m) :
    Can 2 u v m ↔ Exceptional u v := by
  rw [←binaryRule hu hv cop]
  refine ⟨?_,fun e => take e m⟩
  intro h
  by_cases a : v%2=1
  · exact oddClosure hu hv a cop (h.take (by omega))
  have b : u%2=1 := by
    by_cases e : 2 ∣ u
    · have g := Nat.dvd_gcd e (show 2 ∣ v by omega)
      rw [Nat.coprime_iff_gcd_eq_one.mp cop] at g;omega
    omega
  apply reverse (by omega) (by omega)
  apply oddClosure hv hu b cop.symm
  exact (h.reverse (by omega) (by omega)).take (by rw [Nat.mul_comm v u];omega)

theorem exactBeyond (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v) (l : 2*(u*v)<m) :
    (∃ n j,Displays (b:=2) (by decide) u v n j m) ↔ Exceptional u v := by
  rw [←sharpWindow hu hv cop l]
  constructor
  · rintro ⟨n,j,h⟩;exact readDigits _ h
  intro h
  obtain ⟨n,_,_,g⟩ := display h
  exact ⟨n,2,g⟩

#print axioms exactBeyond
end Ribbon.Binary
