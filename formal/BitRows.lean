import BitSurvival

/-! Count two digits at a time. The packed table supplies only eight
short columns, each checked with the actual transitions. Column zero
has no recurrence constraint. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 78000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

def step2 (s x y : Nat) := next (next s x) y

theorem small2 : ∀ s : Fin 38,∀ x y : Fin 2,step2 s x y<38 := by decide +kernel

def branch (g : Nat → Nat) (s : Nat) :=
  g (step2 s 0 0)+g (step2 s 0 1)+(g (step2 s 1 0)+g (step2 s 1 1))

def total (n s : Nat) := ways next passes (2*n) s

theorem splitTotal (n s : Nat) : total (n+1) s=branch (total n) s := by
  unfold total
  rw [Nat.mul_succ,ways,ways,ways]
  rfl

def initials (n s : Nat) :=
  let row : Nat := match s with
    | 0 => 936548234664348089321473
    | 1 => 845611540852084263880705
    | 2 => 786560046424126721623041
    | 3 => 695623352611862896182273
    | 4 => 434618031080841107473409
    | 5 => 275180495935962697696257
    | 6 => 845611541979082606513153
    | 7 => 701529771732863098554368
    | 8 => 596417903515658364126208
    | 9 => 536185817466984486405120
    | 10 => 445249123654720660964352
    | 11 => 784197710262287877538817
    | 12 => 536185817466984486405120
    | 13 => 536185817466984486405120
    | 14 => 275180495935962697696256
    | 15 => 596417903515658364126209
    | 16 => 170068627718757963268096
    | 17 => 536185817466984486405120
    | 18 => 434618031080841107473408
    | 19 => 275180495935962697696256
    | 20 => 604686658799599070741505
    | 21 => 596417903515658364126209
    | 22 => 536185817466984486405121
    | 23 => 445249123654720660964353
    | 24 => 436980368370779954349056
    | 25 => 536185817466984486405120
    | 26 => 275180495935962697696256
    | 27 => 434618031080841107473408
    | 28 => 170068627718757963268096
    | 29 => 170068627718757963268096
    | 30 => 275180495935962697696256
    | 31 => 170068627718757963268097
    | 32 => 105111868217204734428160
    | 33 => 170068627718757963268096
    | 34 => 275180495935962697696256
    | 35 => 170068627718757963268096
    | 36 => 105111868217204734428161
    | 37 => 0
    | _ => 0
  (row >>> (10*n))%1024

theorem initial : ∀ s : Fin 38,initials 0 s=(passes s).toNat ∧
    ∀ n : Fin 7,initials (n.val+1) s=branch (initials n.val) s := by decide +kernel

theorem agrees (l : n≤7) (h : s<38) : total n s=initials n s := by
  induction n generalizing s with
  | zero => exact (initial ⟨_,h⟩).1.symm
  | succ n ih =>
    have e (a b : Fin 2) := ih (by omega) (small2 ⟨_,h⟩ a b)
    rw [splitTotal,(initial ⟨_,h⟩).2 ⟨_,l⟩]
    unfold branch
    have add {j k a b : Nat} (x : j=a) (y : k=b) : j+k=a+b := by rw [x,y]
    exact add (add (e 0 0) (e 0 1)) (add (e 1 0) (e 1 1))

def Linear (a : Nat → Nat → Nat) (n s : Nat) : Prop :=
  a (n+7) s+13*a (n+5) s+10*a (n+3) s+a (n+1) s =
  6*a (n+6) s+14*a (n+4) s+5*a (n+2) s

theorem start : ∀ s : Fin 38,Linear initials 0 s := by unfold Linear;decide +kernel

theorem recurrence (h : s<38) (n : Nat) : Linear total n s := by
  induction n generalizing s with
  | zero =>
    have e := start ⟨_,h⟩
    unfold Linear at e ⊢
    simp only [Nat.zero_add] at e ⊢
    rw [agrees (by decide) h,agrees (by decide) h,agrees (by decide) h,
        agrees (by decide) h,agrees (by decide) h,agrees (by decide) h,agrees (by decide) h]
    exact e
  | succ n ih =>
    have d (x y : Fin 2) := ih (small2 ⟨_,h⟩ x y)
    have a : Linear total n (step2 s 0 0) := d 0 0
    have b : Linear total n (step2 s 0 1) := d 0 1
    have c : Linear total n (step2 s 1 0) := d 1 0
    have f : Linear total n (step2 s 1 1) := d 1 1
    unfold Linear at a b c f ⊢
    rw [show n+1+7=n+7+1 by omega,show n+1+5=n+5+1 by omega,
        show n+1+3=n+3+1 by omega,show n+1+6=n+6+1 by omega,
        show n+1+4=n+4+1 by omega,show n+1+2=n+2+1 by omega]
    rw [splitTotal (n+7),splitTotal (n+5),splitTotal (n+3),splitTotal (n+1),
        splitTotal (n+6),splitTotal (n+4),splitTotal (n+2)]
    unfold branch
    omega

#print axioms recurrence
end Ribbon.Binary.Loop
