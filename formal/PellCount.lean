import PellSources
import PellTally

/-! Weighted counts of the four short-row predicates and the long one. -/
namespace PellCount
open Classical
open Coded (mirrorSum value fromLow)
open PellMiddle
open PellInverse (Nines)
open PellSources (Full)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private theorem plus {α : Type} (xs : List α) (f g h : α → Nat)
    (p : ∀ i, f i = g i + h i) :
    (xs.map f).sum = (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,p]
    omega

theorem split (n : Nat) (P Q : W → Prop) (dis : ∀ w, w.length = n → P w → Q w → False) :
    tally n (fun w => P w ∨ Q w) = tally n P + tally n Q := by
  match n with
  | 0 =>
    have := dis [] rfl
    simp only [tally]
    by_cases a : P [] <;> by_cases b : Q [] <;> simp [a,b] <;> grind
  | 1 =>
    simp only [tally]
    apply plus
    intro i
    have := dis [i] rfl
    by_cases a : P [i] <;> by_cases b : Q [i] <;> simp [a,b] <;> grind
  | n+2 =>
    simp only [tally]
    apply plus
    intro u
    apply split n
    intro w len
    apply dis
    simp [len]

theorem congr (n : Nat) (P Q : W → Prop) (eq : ∀ w, w.length=n → (P w ↔ Q w)) :
    tally n P = tally n Q := by
  match n with
  | 0 => simp only [tally,eq [] rfl]
  | 1 =>
    have s (i : D) := eq [i] rfl
    simp only [tally,s]
  | n+2 =>
    simp only [tally]
    congr 2
    funext u
    apply congr n
    exact fun w len => eq _ (by simp [len])

private theorem head_count (P : W → Prop) (i : D) (h : ∀ j : D, P [j] ↔ j=i) :
    tally 1 P = 1 := by
  rw [tally]
  have e (j : D) : (if P [j] then 1 else 0 : Nat) = if j=i then 1 else 0 := by
    by_cases a : j=i <;> simp [h,a]
  simp only [e]
  have z : ∀ t ∈ List.finRange 10, ((List.finRange 10).map
      (fun j => (if j=t then 1 else 0 : Nat))).sum = 1 := by decide +kernel
  exact z i (List.mem_finRange i)

theorem zeros (n : Nat) : tally n PellInverse.Zero = 1 := by
  match n with
  | 0 => simp [tally,PellInverse.Zero,mirrorSum,value,fromLow]
  | 1 =>
    apply head_count PellInverse.Zero 0
    intro j
    rw [PellSources.zero_iff]
    rw [show value [j]=j.val by simp [value,fromLow]]
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  | n+2 =>
    have e (w : W) (i j : D) :
        PellInverse.Zero (pad i j w) ↔ i.val+j.val=0 ∧ PellInverse.Zero w := by
      rw [PellInverse.Zero,both,PellInverse.Zero]
      constructor
      · omega
      · rintro ⟨a,b⟩; simp [a,b]
    rw [one n 0 _ _ e,zeros n,show splits 0 = 1 by decide +kernel]

theorem nines_step (n : Nat) : tally (n+2) Nines = 10*tally n Nines := by
  rw [one n 9 _ Nines (fun w i j => nine i j w),show splits 9 = 10 by decide +kernel]

theorem nines_even (k : Nat) : tally (2*k) Nines = 10^k := by
  induction k with
  | zero => simp [tally,Nines,mirrorSum,scale,value,fromLow]
  | succ k ih => rw [Nat.mul_succ,nines_step,ih,Nat.pow_succ,Nat.mul_comm]

theorem nines_odd (k : Nat) : tally (2*k+1) Nines = 0 := by
  induction k with
  | zero =>
    have s (i : D) : ¬Nines [i] := by
      simp [Nines,mirrorSum,value,fromLow,scale]
      omega
    simp [tally,s]
  | succ k ih => rw [show 2*(k+1)+1=2*k+1+2 by omega,nines_step,ih,Nat.mul_zero]

theorem single : tally 1 Full = 1 := by
  apply head_count Full 5
  intro j
  simp [Full,mirrorSum,value,fromLow,scale,Fin.ext_iff]
  omega

theorem full_pair (w : W) (i j : D) : ¬Full (pad i j w) := by
  rw [Full,both,show scale (pad i j w) = scale w*100 by simp [scale,Nat.pow_add]]
  intro e
  have h : i.val+j.val=0 ∨ i.val+j.val=10 := by omega
  have := size w
  have := small w
  rcases h with h|h <;> rw [h] at e <;> omega

theorem full (n : Nat) : tally (n+2) Full = 0 := by
  rw [tally]
  simp [full_pair,empty]

theorem disjoint (w : W) (p : 0 < w.length) (z : PellInverse.Zero w) (h : Pass 0 0 w) : False := by
  obtain ⟨u,len,a,n⟩ := h
  unfold PellInverse.Zero at z
  have r : PellInverse.Zero u := (PellSources.zero_iff _).mpr (by omega)
  unfold PellInverse.Zero at r
  rw [r,scale,len] at n
  have := Nat.pow_lt_pow_right (show 1 < 10 by decide) p
  omega

theorem fourth (n : Nat) : tally (n+1) (fun w => PellInverse.Zero w ∨ Pass 0 0 w) =
    1 + tally (n+1) (Pass 0 0) := by
  rw [split (n+1) PellInverse.Zero (Pass 0 0) (fun w h => disjoint w (by omega)),zeros]

end PellCount
