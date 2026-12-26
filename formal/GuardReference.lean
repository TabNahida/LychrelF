import GuardStep

/-!
The trajectory of an all-maximal word serves as a reference. Before
its width doubles, any failure to be a palindrome can be seen within
the first g pairs, where g is the number of growth steps.
-/
namespace Guard
open Coded
open Middle (width low high upper next)
open Maximum (seed term)
open Ordinary (rev)
variable {b : Nat} (hb : 1 < b)

theorem mirror (x : Nat) {j : Nat} (fit : j < width hb x) :
    high hb x j = low hb x (width hb x-1-j) :=
  Middle.reflected _ fit

theorem pal_iff (x : Nat) :
    x = rev b x ↔ ∀ j, j < width hb x → low hb x j = high hb x j := by
  rw [Ordinary.palindrome hb]
  constructor
  · exact fun e j _ => congrArg (fun w => Middle.atPos w j) e
  · intro all
    apply List.ext_getElem (by simp)
    intro j h k
    apply Fin.ext
    have := all j h
    simp only [low,high,Middle.atPos,List.getElem?_eq_getElem h,List.getElem?_eq_getElem k,
      Option.map_some,Option.getD_some] at this
    exact this

def ref (b k t : Nat) := term b (k+1) t
def gain (k t : Nat) := width hb (ref b k t) - (k+1)

theorem initial (k : Nat) : width hb (ref b k 0) = k+1 :=
  (Maximum.seed_length hb (D:=k+1) (by omega)).1

theorem len (k t : Nat) : width hb (ref b k t) = k+1+gain hb k t := by
  have le : k+1 ≤ width hb (ref b k t) := by
    induction t with
    | zero => exact Nat.le_of_eq (initial hb k).symm
    | succ t ih => exact Nat.le_trans ih (Middle.length_step hb (ref b k t)).1
  unfold gain
  omega

theorem advance (k t : Nat) :
    gain hb k (t+1) = gain hb k t + upper hb (ref b k t) 0 := by
  have e := (Middle.grows hb (ref b k t)
      (Middle.positive hb (by rw [len]; omega))).1
  change width hb (ref b k (t+1)) = _ at e
  rw [len,len] at e
  omega

theorem full {k t : Nat} (fit : gain hb k t ≤ k) :
    Full hb (ref b k t) (gain hb k t) k := by
  have h := len hb k t
  obtain ⟨e,f⟩ := Maximum.before hb (D:=k+1) (t:=t) (by omega)
    (by change width hb (ref b k t) < _; omega)
  change ref b k t = _ at e
  change width hb (ref b k t) = _ at f
  have one (i : Nat) (a : gain hb k t ≤ i) (z : i ≤ k) :
      low hb (ref b k t) i = b-1 := by
    rw [e]
    exact Maximum.interior hb (by omega) (by omega) (by omega)
  intro j a z
  rw [mirror hb _ (by omega)]
  exact ⟨one j a z,one _ (by omega) (by omega)⟩

theorem differs {k t n m : Nat} (base : 4 ≤ b) (p : 0 < t)
    (fit : gain hb k t ≤ k) (le : gain hb k t ≤ m) (bound : m ≤ width hb n)
    (same : Same hb n (ref b k t) m) : n ≠ rev b n := by
  intro pal
  have h := len hb k t
  have eq (j : Nat) (hj : j < gain hb k t) :
      low hb (ref b k t) j = high hb (ref b k t) j := by
    have := (pal_iff hb n).mp pal j (by omega)
    have := same j (by omega)
    omega
  have small : ref b k t < seed b (2*(k+1)) := by
    apply Classical.byContradiction
    intro bad
    have u := Middle.within hb (ref b k t)
    have l := Middle.length_limit hb (n:=seed b (2*(k+1)))
        (k:=width hb (ref b k t)) (by omega)
    have := (Maximum.seed_length hb (D:=2*(k+1)) (by omega)).1
    omega
  refine Maximum.no_early hb (D:=k+1) (t:=t) base (by omega) p small ?_
  apply (pal_iff hb (ref b k t)).mpr
  intro j hj
  by_cases a : j < gain hb k t
  · exact eq j a
  by_cases c : j ≤ k
  · have := full hb fit j (by omega) c
    omega
  have z := eq (width hb (ref b k t)-1-j) (by omega)
  rw [mirror hb _ (by omega),show width hb (ref b k t)-1-(width hb (ref b k t)-1-j) = j
    by omega] at z
  rwa [mirror hb _ hj,Eq.comm]

end Guard
