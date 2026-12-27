import BitMaximal

/-! Every finite high pattern that survives strictly more than two
whole laps must have least period exactly equal to the supplied length. -/
namespace Ribbon.Binary.Limit
open Overlap Four Loop
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

theorem shorterPeriod (h : 0<v) (dy : Digits 2 Y) (q : Period Y v)
    (a : Located Four.first Y (4*v+1)) : ∀ n,Located Four.first Y n := by
  by_cases e : v%2=0
  · obtain ⟨s,g⟩ := (located dy).mp a
    have l : s<4 := alive g (Nat.zero_le _)
    apply (evenCriterion h e dy q).mpr
    refine passRule.mpr ⟨⟨s,l⟩,?_⟩
    rw [←evenLap e dy q];exact alive g (by omega)
  have odd : v%2=1 := by omega
  rw [show 4*v+1=2*v+2*v+1 by omega] at a
  exact repeats odd dy q (closes odd dy q a)

theorem forceLeast (h : 0<v) (l : 2*v<n) (f : Finite v n xs) :
    ∃ Y, Digits 2 Y ∧ Primitive Y v ∧ sample Y 0 v=xs ∧ Located Four.first Y n := by
  obtain ⟨⟨Y,dy,p,rfl,a⟩,b⟩ := f
  obtain ⟨d,u,q⟩ := minimal h p
  have z := q.2 v p
  by_cases e : d=v
  · subst d;exact ⟨Y,dy,q,rfl,a⟩
  have small : 2*d≤v := by
    obtain ⟨t,rfl⟩ := z
    have m : 2≤t := by
      by_cases w : t=0
      · rw [w,Nat.mul_zero] at h;omega
      by_cases w : t=1
      · rw [w,Nat.mul_one] at e;omega
      omega
    rw [Nat.mul_comm];exact Nat.mul_le_mul_left d m
  obtain ⟨s,g⟩ := (located dy).mp a
  have r := (located dy).mpr (show ∃ s,crawl Y s (4*d+1)<4 from ⟨s,alive g (by omega)⟩)
  exact (b ⟨Y,dy,p,rfl,shorterPeriod u dy q.1 r⟩).elim

theorem extremal (j : Shape) (k : Nat) (xs : List Nat) :
    Maximal j k xs ↔ ¬Allows (high j k) xs ∧ ∃ Y,Digits 2 Y ∧ Primitive Y (high j k) ∧
        sample Y 0 (high j k)=xs ∧ Located Four.first Y (peak j k) := by
  have a := bounds j k
  rw [←atPeak]
  constructor
  · intro f
    exact ⟨f.2,forceLeast (by omega) (by unfold peak;omega) f⟩
  rintro ⟨u,Y,d,p,e,r⟩
  exact ⟨⟨Y,d,p.1,e,r⟩,u⟩

theorem bounded (j : Shape) (k n : Nat) :
    (∃ xs,Finite (high j k) n xs) ↔ n≤peak j k := by
  constructor
  · rintro ⟨xs,f⟩
    by_cases a : n≤peak j k
    · exact a
    exact (tooFar j k xs (shorter (by omega) f)).elim
  intro l
  have w : ∃ y,y ∈ endings j := by
    unfold endings;split
    · exact ⟨_,by left⟩
    split <;> exact ⟨_,by left⟩
  obtain ⟨y,u⟩ := w
  exact ⟨_,shorter l (atPeak.mpr ⟨_,u,rfl⟩)⟩

theorem census (j : Shape) (k v n : Nat) (e : high j k=v) :
    (∃ xs,Finite v n xs) ↔
      n≤if v%2=1 then 3*v-6 else if v%6=2 then 3*v-4 else 3*v-2 := by
  subst v
  rw [bounded]
  have t : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := (show ∀ j : Shape,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) j
  rcases t with rfl|rfl|rfl|rfl <;>
    simp [peak,high,width,core,size,show (3 : Shape).val=3 by rfl] <;>
    split <;> first | omega | split <;> omega

#print axioms forceLeast
#print axioms extremal
#print axioms census
end Ribbon.Binary.Limit
