import Padded196

/-! Padding thresholds for the literal words and for the more general
prescribed sums. The lower bound transfers to the original 196. -/
namespace DecimalDelay.Padded196
open Guard.Budget (ten)
open Ordinary (orbit rev)
open Coded (Word digits)
open Middle (pair high low atPos)
set_option maxHeartbeats 5000000

variable {k l n t : Nat} {z : Word 10}

theorem reference (k : Nat) : seen 196 (3+k) = pattern k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have d : digits ten 196 = [6,9,1] := by decide +kernel
    have u : pair ten 196 (3+k) = 0 := by
      simp [pair,high,low,atPos,d,show 3+k=k+3 by omega]
    rw [show 3+k.succ = (3+k)+1 by omega,seen,extend,Nat.zero_add,u,←seen,ih]
    simp [pattern,List.replicate_succ']

def Clear (k n : Nat) := ∀ w, guard (start k w) n

theorem clear (s : Safe (pattern k) false n) : Clear k n :=
  fun w => s _ (realize k w).1 (by rw [length,recorded]) (by simp)

theorem transfer (s : Safe (pattern k) false n) : guard 196 n :=
  s _ (by decide) (by rw [length,reference]) (by simp)

/-- A padding of k can be regarded as any shorter padding, putting the
difference inside the middle. All leading and trailing zeros are kept. -/
theorem reframe (h : l ≤ k) (z : Word 10) : ∃ w, start l w = start k z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨List.replicate j 0 ++ z ++ List.replicate j 0,?_⟩
  have r (n : Nat) : List.replicate (l+n) (0 : Fin 10) =
      List.replicate l 0 ++ List.replicate n 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show l+n.succ = (l+n)+1 by omega,List.replicate_succ',ih,List.replicate_succ',List.append_assoc]
  unfold start fill left right
  simp only [r,List.reverse_append,List.append_assoc,List.reverse_replicate]

def Threshold (k t n : Nat) :=
  t ≤ n ∧ ∀ i, t ≤ i → i ≤ n → ∀ l,
    (Clear l i ↔ k ≤ l) ∧ (Safe (pattern l) false i ↔ k ≤ l)

theorem threshold (s : Safe (pattern (k+1)) false n) (fit : t≤n)
    (p : 0<t) (hit : orbit 10 (start k z) t = rev 10 (orbit 10 (start k z) t)) :
    Threshold (k+1) t n := by
  refine ⟨fit,?_⟩
  intro i hi u l
  have f : Clear l i → k+1 ≤ l := by
    intro a
    by_cases h : l ≤ k
    · obtain ⟨w,r⟩ := reframe h z
      have b := a w t p hi
      rw [r] at b
      exact False.elim (b hit)
    · omega
  have g : k+1 ≤ l → Safe (pattern l) false i := by
    intro h x y m b r hr v
    exact inherited s h x y m b r hr (by omega)
  exact ⟨⟨f,fun h => clear (g h)⟩,⟨fun q => f (clear q),g⟩⟩

theorem sharp (s : Safe (pattern (k+1)) false n) (fit : t≤n) (e : Exact k t z) :
    Threshold (k+1) t n :=
  threshold s fit e.1 e.2.2.2

theorem numeric {fuel : Nat} (s : Safe (pattern (k+1)) false n)
    (h : 0<t ∧ t≤n ∧ reach fuel t (start k z) = true) : Threshold (k+1) t n :=
  threshold s h.2.1 h.1 (reached h.2.2)

end DecimalDelay.Padded196
