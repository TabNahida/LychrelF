import BitCeiling

/-! A shortest change of phase. The high word alternates
inside one odd block, then repeats its initial bit at the seam. -/
namespace Ribbon.Binary
open Overlap Farey
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
variable {u v w m i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

namespace Stair

def letter (a j : Nat) := (a+j)%2
def block (v a : Nat) : Word := fun i => letter a (i%v)

theorem prim (hv : 3≤v) (odd : v%2=1) (a : Nat) : Primitive (block v a) v := by
  have seam (i) : block v a i=block v a (i+1) ↔ i%v+1=v := by
    unfold block letter;rw [←Nat.mod_add_mod i v 1]
    have r := Nat.mod_lt i (by omega : 0<v)
    by_cases f : i%v+1=v
    · rw [f,Nat.mod_self];omega
    rw [Nat.mod_eq_of_lt (by omega : i%v+1<v)];omega
  constructor
  · intro i;unfold block;rw [Nat.add_mod_right]
  intro t p
  have e := (seam (v-1)).mpr (by rw [Nat.mod_eq_of_lt (by omega : v-1<v)];omega)
  have h : (v-1+t)%v+1=v := by
    apply (seam _).mp
    rw [p,show v-1+t+1=v-1+1+t by omega,p,e]
  apply Nat.dvd_of_mod_eq_zero
  have g : (v-1+t+1)%v=t%v := by
    rw [show v-1+t+1=t+v by omega,Nat.add_mod_right]
  rw [←Nat.mod_add_mod (v-1+t) v 1,h,Nat.mod_self] at g
  exact g.symm

def position (a r j : Nat) : Nat :=
  let m : List (List Nat) :=
    if a=1 then [[2,2,0,1,1,3],[2,1,2,1,2,1],[1,3,2,2,0,1],[3,3,3,3,3,3],[3]]
    else [[3,3,3,3,3,3],[3,2,2,0,1,1],[1,2,1,2,1,2],[2,0,1,1,3,2],[2]]
  ((m[r]?.getD [])[j%6]?).getD 0

def bitAt (v a i : Nat) := position a (i/v) (i%v)

def mode (v : Nat) := if v%6=1 then 1 else 0

theorem inside : ∀ a : Fin 2,∀ r : Fin 4,∀ j : Fin 6,position a r j<4 ∧
    go ((r.val+j.val)%2) (letter a j) (position a r j)=position a r (j.val+1) := by
  decide +kernel

theorem wrap : ∀ a : Fin 2,∀ r : Fin 4,
    position a r (if a.val=1 then 0 else 4)<4 ∧
    go (r.val%2) a (position a r (if a.val=1 then 0 else 4))=position a (r.val+1) 0 := by
  decide +kernel

theorem positionSmall : ∀ a : Fin 2,∀ r : Fin 5,∀ j : Fin 6,position a r j<4 := by
  decide +kernel

theorem hop (hv : 3≤v) (d : v%6=1 ∨ v%6=5) (i) (l : i<4*v) :
    go (i%2) (block v (mode v) i) (bitAt v (mode v) i)=bitAt v (mode v) (i+1) := by
  let a := mode v
  have ha : a<2 := by unfold a mode;split <;> decide
  have pos : 0<v := by omega
  let r := i/v
  let j := i%v
  have hr : r<4 := Nat.div_lt_of_lt_mul (by omega : i<v*4)
  have hj : j<v := Nat.mod_lt _ pos
  have e : v*r+j=i := Nat.div_add_mod i v
  have par : i%2=(r+j)%2 := by
    rw [←e,Nat.add_mod (v*r),Nat.mul_mod,show v%2=1 by omega,Nat.one_mul,←Nat.add_mod,Nat.mod_add_mod]
  change go (i%2) (letter a j) (position a r j)=position a ((i+1)/v) ((i+1)%v)
  have per (k z) (h : k%6=z%6) : position a r k=position a r z := by
    unfold position;rw [h]
  by_cases f : j+1=v
  · have k : i+1=v*(r+1) := by rw [Nat.mul_succ];omega
    have h := (wrap ⟨_,ha⟩ ⟨_,hr⟩).2
    dsimp only at h
    have hh : j%6=if a=1 then 0 else 4 := by unfold a mode;(repeat' split) <;> omega
    have z : (if a=1 then 0 else 4 : Nat)<6 := by split <;> decide
    rw [per j (if a=1 then 0 else 4) (by rw [hh,Nat.mod_eq_of_lt z]),
        show letter a j=a by unfold letter;omega,show i%2=r%2 by omega,k,
        Nat.mul_div_cancel_left _ pos,Nat.mul_mod_right]
    exact h
  have z : j+1<v := by omega
  have k : i+1=v*r+(j+1) := by omega
  have g : (i+1)/v=r := by rw [k,Nat.mul_add_div pos,Nat.div_eq_of_lt z,Nat.add_zero]
  have y : (i+1)%v=j+1 := by rw [k,Nat.mul_add_mod,Nat.mod_eq_of_lt z]
  have h := (inside ⟨_,ha⟩ ⟨_,hr⟩ ⟨j%6,by omega⟩).2
  dsimp only at h
  rw [g,y,per j (j%6) (by omega),per (j+1) (j%6+1) (by omega),
    show i%2=(r+j%6)%2 by omega,show letter a j=letter a (j%6) by unfold letter;omega]
  exact h

theorem reach (hv : 3≤v) (d : v%6=1 ∨ v%6=5) : Can 2 2 v (4*v) := by
  have pos : 0<v := by omega
  let a := mode v
  let P := bitAt v a
  have p (i) (h : i≤4*v) : P i<4 := by
    have l : i/v<5 := Nat.div_lt_of_lt_mul (by omega)
    have f := positionSmall ⟨a,by unfold a mode;split <;> decide⟩ ⟨_,l⟩ ⟨i%v%6,by omega⟩
    unfold P bitAt position
    unfold position at f
    simpa only [Nat.mod_mod] using f
  let X : Word := fun i => i%2
  have dx : Digits 2 X := fun i => Nat.mod_lt _ (by decide)
  have dy : Digits 2 (block v a) := fun i => Nat.mod_lt _ (by decide)
  have px : Primitive X 2 := by
    refine ⟨fun i => Nat.add_mod_right i 2,?_⟩
    intro t p;have k := p 0;unfold X at k;rw [Nat.zero_add] at k
    exact Nat.dvd_of_mod_eq_zero k
  refine ⟨X,block v a,fun i => low (P i),fun i => high (P i),dx,dy,px,
    prim hv (by omega) _,?_⟩
  intro i hi
  have g : go (X i) (block v a i) (P i)=P (i+1) := hop hv d i hi
  have e := column ⟨_,dx i⟩ ⟨_,dy i⟩ ⟨_,p i (by omega)⟩ (by rw [g];exact p _ hi)
  dsimp only at e;rw [g] at e;exact e

end Stair

theorem binaryTwo (hv : 3≤v) (odd : v%2=1) :
    Can 2 2 v m ↔ v%6=3 ∨ m≤4*v := by
  constructor
  · intro h
    by_cases a : m≤4*v
    · exact .inr a
    have g := (sharpWindow (by decide) (by omega : 2≤v) (prime2 odd) (by omega : 2*(2*v)<m)).mp h
    unfold Exceptional at g;omega
  rintro (h|l)
  · exact take (examplePair h) m
  by_cases h : v%6=3
  · exact take (examplePair h) m
  exact (Stair.reach hv (by omega)).take l

theorem atTwo (hv : 2≤v) (cop : Nat.Coprime 2 v) :
    Can 2 2 v (2*(2*v)) := by
  have odd : v%2=1 := by
    by_cases h : 2 ∣ v
    · have e := Nat.dvd_gcd (Nat.dvd_refl 2) h
      rw [Nat.coprime_iff_gcd_eq_one.mp cop] at e;omega
    omega
  exact (binaryTwo (by omega) odd).mpr (.inr (by omega))

theorem equalWindow (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v) :
    Can 2 u v (2*(u*v)) ↔ u=2 ∨ v=2 := by
  constructor
  · intro h
    by_cases a : v%2=1
    · exact .inl (halfClosure hu hv a cop (h.take (by omega)))
    have b : u%2=1 := by
      by_cases e : 2 ∣ u
      · have g := Nat.dvd_gcd e (show 2 ∣ v by omega)
        rw [Nat.coprime_iff_gcd_eq_one.mp cop] at g;omega
      omega
    exact .inr (halfClosure hv hu b cop.symm
      ((h.reverse (by omega) (by omega)).take (by rw [Nat.mul_comm v u];omega)))
  rintro (rfl|rfl)
  · exact atTwo hv cop
  rw [Nat.mul_comm u 2]
  exact (atTwo hu cop.symm).reverse (by omega) (by omega)

theorem onBoundary (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v) :
    (∃ n j,Displays (b:=2) (by decide) u v n j (2*(u*v))) ↔ u=2 ∨ v=2 := by
  rw [←equalWindow hu hv cop]
  constructor
  · rintro ⟨n,j,h⟩;exact readDigits _ h
  intro h
  obtain ⟨n,_,_,g⟩ := display h
  exact ⟨n,2,g⟩

#print axioms binaryTwo
#print axioms onBoundary
end Ribbon.Binary
