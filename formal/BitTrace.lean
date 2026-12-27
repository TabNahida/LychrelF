import BitWalks

/-! A matrix identity propagates from degree eleven. The small
trace terms are checked separately, including the transient part. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 90000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

theorem base : ∀ p : Fin 17,∀ q : Fin 16,
    walks 11 p q=2*walks 8 p q+2*walks 5 p q := by decide +kernel

theorem nextWalk (n p q : Nat) :
    walks (n+1) p q=walks n (move p 0) q+walks n (move p 1) q := by rw [walks,ways];rfl

theorem higher (a : s≤16) (b : t<16) (n : Nat) :
    walks (n+11) s t=2*walks (n+8) s t+2*walks (n+5) s t := by
  induction n generalizing s with
  | zero => exact base ⟨s,by omega⟩ ⟨t,b⟩
  | succ n ih =>
    have ok (x) : move s x≤16 := by unfold move pair;split <;> first | omega | split <;> omega
    rw [show n+1+11=n+11+1 by omega,show n+1+8=n+8+1 by omega,
        show n+1+5=n+5+1 by omega,nextWalk,nextWalk (n+8),nextWalk (n+5),
        ih (ok 0),ih (ok 1)]
    omega

theorem higherDiag (a : t≤16) (n : Nat) :
    diag (n+11) t=2*diag (n+8) t+2*diag (n+5) t := by
  induction t with
  | zero => simp [diag]
  | succ t ih =>
    simp only [diag]
    rw [higher (s:=t) (t:=t) (by omega) (by omega),
        ih (by omega)]
    omega

def luc : Nat → Nat
  | 0 => 2
  | 1 => 2
  | i+2 => 2*luc (i+1)+2*luc i

def oddCount (v : Nat) := if v%3=0 then 3*luc (v/3) else 0

theorem firstFew : ∀ i : Fin 10,diag (i.val+1) 16=oddCount (i.val+1) := by
  decide +kernel

theorem traceValue (h : 0<v) : diag v 16=oddCount v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases w : v≤10
    · have e := firstFew ⟨v-1,by omega⟩
      dsimp only at e
      rwa [Nat.sub_add_cancel h] at e
    let n := v-11
    have u : v=n+11 := by unfold n;omega
    rw [u,higherDiag (by decide),ih (n+8) (by omega) (by omega),ih (n+5) (by omega) (by omega)]
    unfold oddCount
    by_cases j : (n+5)%3=0
    · rw [ite_eq_left j,ite_eq_left (by omega),ite_eq_left (by omega),
          show (n+11)/3=(n+5)/3+2 by omega,show (n+8)/3=(n+5)/3+1 by omega,luc]
      omega
    rw [ite_eq_right j,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem oddCard (odd : v%2=1) : Card (Allows v) (oddCount v) :=
  (traceValue (by omega : 0<v)) ▸ trace odd

#print axioms oddCard
end Ribbon.Binary.Loop
