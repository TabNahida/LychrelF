import FareyJoin

/-! The exact match length for two prescribed primitive periods.
This includes both directions of the finite column criterion. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 6000000

variable {b u v m n : Nat} {X Y : Word} {c d : Nat → Bool}

namespace Alt

theorem base3 (hv : 3≤v) (odd : v%2=1) :
    Can 3 2 v m ↔ m≤2*v+extra v := by
  constructor
  · rintro ⟨X,Y,c,d,dx,dy,px,py,h⟩
    let a := 2-X 0
    let z := 2-X 1
    have ne := unequalTwo px
    have := dx 0;have := dx 1
    have rwX (i) : 2-X i=alt a z i := by
      rw [cycleTwo px.1 i]
      rcases Nat.mod_two_eq_zero_or_one i with f|f <;> simp [alt,a,z,f]
    apply cap (a:=a) (b:=z) (P:=fun i => state (c i) (d i)) (by unfold a;omega)
      (by unfold z;omega) (by unfold a z;omega) odd dy py.1
    intro i e
    rw [←rwX]
    exact Line.of_column (by decide) (dx i) (h i e).1 (h i e).2
  intro e
  obtain ⟨a,b,ne,p,q,h,win⟩ := (outcome hv odd).1
  obtain ⟨Y,P,Q,T,d,l,k,o,s,t⟩ := read win
  have g := joined odd (show extra v≤v by unfold extra;split <;> omega) d
    (s.trans k.symm) (t.trans o.symm)
  have dy : Digits 3 (repeatAt v Y) := fun i => (d _ (Nat.mod_lt i (by omega))).1
  have py : Period (repeatAt v Y) v := fun i => by unfold repeatAt;rw [Nat.add_mod_right]
  have az : a.val≠b.val := fun w => ne (Fin.ext w)
  have high := bestPrimitive a.isLt b.isLt az odd dy py g
  have small : Digits 3 (alt a.val b.val) := fun i => by unfold alt;split <;> omega
  have low := barPrim small (alternating az)
  let w := join v P Q T
  apply Can.take _ e
  refine ⟨_,_,fun i => decide (down (w i)=1),fun i => decide (Ribbon.up (w i)=0),
      bar_digits (by decide) _,dy,low,high,?_⟩
  intro i u
  have r := g i u
  have y := small i
  refine ⟨r.to_column (by decide) y,?_⟩
  have eq (p : State) : (decide (down p=1)).toNat=down p := by
    rcases states p with rfl|rfl|rfl|rfl <;> decide
  have z : 2-alt a.val b.val i+3*down (w (i+1))≤2*(3-1)+down (w i) ∧
      down (w i)≤2-alt a.val b.val i+3*down (w (i+1)) := by
    have l : alt a.val b.val i+down (w i)≤3-1+3*down (w (i+1)) := r.2.1
    have m : 3*down (w (i+1))≤3-1+alt a.val b.val i+down (w i) := r.2.2
    omega
  simp only [bar,eq]
  exact z.symm
end Alt

def alternatingCap (b v : Nat) :=
  if b=3 then 2*v+Alt.extra v else if v=3 ∧ 5≤b then 5 else v+4

def limit (b u v : Nat) :=
  if u=2 then alternatingCap b v
  else if v=2 then alternatingCap b u
  else if b=3 ∨ 2 ∣ u*v then u*v+u+v-3
  else u*v+2*(u+v)-3

theorem alternates (hb : 3≤b) (hv : 2≤v) (cop : Nat.Coprime 2 v) :
    Can b 2 v m ↔ m≤alternatingCap b v := by
  have odd : v%2=1 := by
    by_cases e : 2 ∣ v
    · have := cop.eq_one_of_dvd e;omega
    omega
  unfold alternatingCap
  by_cases l : b=3
  · subst b;rw [ite_eq_left rfl];exact Alt.base3 (by omega) odd
  rw [ite_eq_right l]
  exact wideExact (by omega) (by omega) odd

theorem finiteCap (hb : 3≤b) (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v) :
    Can b u v m ↔ m≤limit b u v := by
  unfold limit
  split
  · rename_i e
    subst u
    exact alternates hb hv cop
  split
  · rename_i e
    subst v
    rw [←alternates hb hu cop.symm]
    exact ⟨Can.reverse (by omega) (by decide),Can.reverse (by decide) (by omega)⟩
  have x : 3≤u := by omega
  have y : 3≤v := by omega
  by_cases z : b=3
  · subst b;rw [ite_eq_left (.inl rfl),threeExact x y cop]
    unfold endAt;omega
  by_cases e : 2 ∣ u*v
  · rw [ite_eq_left (.inr e),evenExact (by omega) x y cop e]
    unfold endAt;omega
  rw [ite_eq_right (show ¬(b=3 ∨ 2 ∣ u*v) by omega)]
  have a : ¬2 ∣ u := fun f => e (Nat.dvd_mul_right_of_dvd f v)
  have d : ¬2 ∣ v := fun f => e (Nat.dvd_mul_left_of_dvd f u)
  rw [oddExact (by omega) x y cop a d];omega

theorem exactLength (hb : 3≤b) (hu : 2≤u) (hv : 2≤v) :
    Can b u v m ↔ 1<Nat.gcd u v ∨ m≤limit b u v := by
  by_cases g : 1<Nat.gcd u v
  · obtain ⟨X,Y,dx,dy,px,py,c,d,h⟩ := (characterize hb hu hv).mpr g
    exact ⟨fun _ => .inl g,fun _ => ⟨X,Y,c,d,dx,dy,px,py,fun i _ => h i⟩⟩
  have cop : Nat.Coprime u v := Nat.coprime_iff_gcd_eq_one.mpr
    (by have := Nat.gcd_pos_of_pos_right u (by omega : 0<v);omega)
  rw [finiteCap hb hu hv cop];omega

#print axioms exactLength
end Ribbon.Farey
