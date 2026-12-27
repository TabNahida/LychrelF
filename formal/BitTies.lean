import BitComplete

/-! Count the high words attaining the finite ceiling at low phase 01.
The complementary phase is disjoint because the first low bit changes. -/
namespace Ribbon.Binary.Limit
open Overlap Four Loop
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

open Farey.AltCount

theorem fixedWords (h : 4≤v) (kind : v%6=1 ∨ v%6=5) :
    Finite v (4*v) xs ↔ Four.spec v xs := by
  constructor
  · intro a
    obtain ⟨Y,dy,q,rfl,t⟩ := forceLeast (by omega) (by omega) a
    obtain ⟨c,d,b⟩ := (locations dig dy).mp t
    exact ⟨_,Y,c,d,dy,q,b,rfl,rfl⟩
  rintro ⟨_,Y,c,d,dy,q,t,_,rfl⟩
  exact ⟨⟨Y,dy,q.1,rfl,(locations dig dy).mpr ⟨c,d,t⟩⟩,oddExcluded h kind⟩

theorem oddNumber (h : 4≤v) (kind : v%6=1 ∨ v%6=5) :
    Card (Finite v (4*v)) (2^((v+1)/6-1)) := by
  rcases kind with g|g
  · let k := (v-7)/6
    have e : v=6*k+7 := by unfold k;omega
    rw [show (v+1)/6-1=k by omega]
    have a : Card (Four.one k) (2^k) :=
      addBit 1 (addBit 0 (addBit 1 (addBit 0 (choices (addBit 1 (addBit 0 (addBit 1 noBits))) k))))
    apply a.change;intro xs
    rw [fixedWords h (.inl g),e]
    simp [Four.spec,oneRule]
  let k := (v-5)/6
  have e : v=6*k+5 := by unfold k;omega
  rw [show (v+1)/6-1=k by omega]
  have a : Card (Four.five k) (2^k) :=
    addBit 0 (addBit 1 (addBit 0 (choices (addBit 1 (addBit 0 noBits)) k)))
  apply a.change;intro xs
  rw [fixedWords h (.inr g),e]
  simp [Four.spec,fiveRule]

def ties (v : Nat) :=
  if v≤3 then 1 else if v%6=1 ∨ v%6=5 then 2^((v+1)/6-1)
  else if v%2=1 then 2 else 1

theorem shapeNumber (j : Shape) (k : Nat) :
    Card (Finite (high j k) (maximum (high j k))) (ties (high j k)) := by
  have u : maximum (high j k)=peak j k := by
    have a := bounds j k
    exact Nat.le_antisymm ((bounded j k _).mp ((complete (by omega)).mpr (Nat.le_refl _)))
      ((complete (by omega)).mp ((bounded j k _).mpr (Nat.le_refl _)))
  rw [u]
  have b : Card (fun ys => ys ∈ endings j) (ties (high j k)) := by
    refine ⟨endings j,?_,?_,fun _ => Iff.rfl⟩
    · exact (show ∀ j : Shape,(endings j).Nodup by decide) j
    have t : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := (show ∀ j : Shape,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) j
    rcases t with rfl|rfl|rfl|rfl <;>
      simp [ties,high,width,core,size,endings,show (3 : Shape).val=3 by rfl] <;>
      first | omega | split <;> first | omega | split <;> omega
  apply (b.image (fun ys => stripe (sign j) (width j k)++ys)
    (fun _ _ e => List.append_cancel_left e)).change
  exact fun _ => atPeak.symm

theorem tallyFinite (h : 0<v) : Card (Finite v (maximum v)) (ties v) := by
  by_cases s : v≤3
  · rw [maximum,ite_eq_left s,ties,ite_eq_left s]
    exact Card.singleton _ (fun _ => (smallPeak h s).1)
  by_cases g : v%6=1 ∨ v%6=5
  · rw [maximum,ite_eq_right s,ite_eq_left g,ties,ite_eq_right s,ite_eq_left g]
    exact oddNumber (by omega) g
  have e (j : Shape) (k : Nat) (z : high j k=v) :
      Card (Finite v (maximum v)) (ties v) := z ▸ shapeNumber j k
  have t : v=4+6*((v-4)/6) ∨ v=6+6*((v-6)/6) ∨ v=8+6*((v-8)/6) ∨ v=9+6*((v-9)/6) := by omega
  rcases t with a|a|a|a
  · exact e 0 ((v-4)/6) (by change 2+6*((v-4)/6)+2=v;omega)
  · exact e 1 ((v-6)/6) (by change 4+6*((v-6)/6)+2=v;omega)
  · exact e 2 ((v-8)/6) (by change 4+6*((v-8)/6)+4=v;omega)
  exact e 3 ((v-9)/6) (by change 3+6*((v-9)/6)+6=v;omega)

#print axioms tallyFinite
end Ribbon.Binary.Limit
