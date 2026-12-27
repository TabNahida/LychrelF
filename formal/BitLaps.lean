import BitLoop

/-! For odd v the two phases close after the first two laps.
This also works for words given with a period larger than the least one. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

def Opposite (xs : List Nat) := ∃ a b : State,
  feed 0 a xs=b.val ∧ feed 1 b xs=a.val

theorem closes (odd : v%2=1) (dy : Digits 2 Y) (p : Period Y v)
    (h : Located Four.first Y (2*v+2*v+1)) : Opposite (sample Y 0 v) := by
  obtain ⟨c,d,f⟩ := (locations dig dy).mp h
  let S := fun i => packed (c i) (d i)
  have r : Reads Four.first Y S (2*v+2*v+1) := readSegment dig dy f
  have t : Twice Four.first Y S (2*v) := ⟨dig,dy,mulPeriod prim.1 _,
    by rw [Nat.mul_comm];exact mulPeriod p _,fun i hi => r i (by omega)⟩
  have u : diff S (2*v) 0=0 := by
    by_cases e : diff S (2*v) 0=0
    · exact e
    exact (oddWalk odd prim p t e r).elim
  have key : S 0=S (2*v) := by
    by_cases e : S 0=S (2*v)
    · exact e
    have a := t.same u e 0 (by omega)
    have b := t.same u e v (by omega)
    have j := p 0
    rw [Nat.zero_add] at j
    unfold Four.first at a b
    omega
  have bridge (i) (l : i≤2*v) : crawl Y (S 0) i=(S i).val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [crawl,ih (by omega),r i (by omega)]
  have a := lap p (S 0).val 0
  have b := lap p (S 0).val 1
  simp only [Nat.zero_add,Nat.mul_one,Nat.mul_zero,Nat.zero_mod,crawl,odd,
    show 1%2=1 by decide,show v*(1+1)=2*v by omega] at a b
  rw [bridge v (by omega)] at a b
  rw [bridge _ (by omega),←key] at b
  exact ⟨S 0,S v,a.symm,b.symm⟩

theorem repeats (odd : v%2=1) (dy : Digits 2 Y) (p : Period Y v)
    (h : Opposite (sample Y 0 v)) : ∀ n,Located Four.first Y n := by
  obtain ⟨a,b,h,k⟩ := h
  apply longEnough (s:=a) (v:=v) (by omega) dy
  intro i
  have e : crawl Y a (v*i)=if i%2=0 then a.val else b.val := by
    induction i with
    | zero => simp [crawl]
    | succ i ih =>
      rw [lap p,ih,odd,Nat.one_mul]
      by_cases e : i%2=0
      · rw [ite_eq_left e,e,h,ite_eq_right (by omega)]
      rw [ite_eq_right e,show i%2=1 by omega,k,ite_eq_left (by omega)]
  rw [e];split <;> exact Fin.isLt _

theorem oddTest (odd : v%2=1) :
    Allows v xs ↔ BinaryWord v xs ∧ Opposite xs := by
  constructor
  · rintro ⟨Y,dy,p,rfl,l⟩
    exact ⟨sampled dy,closes odd dy p (l _)⟩
  rintro ⟨a,b⟩
  obtain ⟨dy,q,e⟩ := spell (by omega) a
  exact ⟨_,dy,q,e,repeats odd dy q (e.symm ▸ b)⟩

#print axioms oddTest
end Ribbon.Binary.Loop
