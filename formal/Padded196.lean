import DecimalWitness

/-! Decimal copies of 196 with an arbitrary middle. The integer
196 itself is not an instance of this construction. -/
namespace DecimalDelay.Padded196
open Guard.Budget (ten)
open Ordinary (orbit rev)
open Coded (Word digits value)
open Middle (pair high low atPos)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def left (k : Nat) : Word 10 := [1,9,6] ++ List.replicate k 0
def right (k : Nat) : Word 10 := [6,9,1] ++ List.replicate k 0
def fill (k : Nat) (z : Word 10) := left k ++ z ++ (right k).reverse
def start (k : Nat) (z : Word 10) := value (fill k z)
def pattern (k : Nat) := [7,18,7] ++ List.replicate k 0

variable {k l i x y n t : Nat} {z : Word 10}

theorem realize (k : Nat) (z : Word 10) :
    0<start k z ∧ digits ten (start k z) = (fill k z).reverse := by
  have h : 0 < Coded.lead (fill k z) := by
    apply Coded.lead_append
    apply Coded.lead_append
    exact Nat.zero_lt_one
  have ⟨a,b⟩ := Coded.correct ten _ h
  have n : 0 < (fill k z).length := by simp [fill,left]
  exact ⟨Nat.lt_of_lt_of_le n a,b⟩

theorem ends (s : i<3+k) :
    pair ten (start k z) i = atPos (left k) i + atPos (right k) i := by
  have a : i < (left k).length := by simp [left]; omega
  have b : i < (right k).length := by simp [right]; omega
  rw [pair,high,low,(realize k z).2,List.reverse_reverse,fill,
      List.reverse_append,List.reverse_reverse, atPos, atPos, atPos, atPos,
      List.getElem?_append_left b,List.getElem?_append_left (by simp;omega),
      List.getElem?_append_left a]
  omega

theorem zeros (lo : 3≤i) (hi : i<3+k) : pair ten (start k z) i = 0 := by
  rw [ends hi]
  obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le lo
  rw [h,Nat.add_comm 3 j]
  simp [atPos,left,right, show j<k by omega]

theorem recorded (k : Nat) (z : Word 10) : seen (start k z) (3+k) = pattern k := by
  have a : pair ten (start k z) 0 = 7 := by rw [ends (by omega)]; rfl
  have b : pair ten (start k z) 1 = 18 := by rw [ends (by omega)]; rfl
  have c : pair ten (start k z) 2 = 7 := by rw [ends (by omega)]; rfl
  have tail (n : Nat) (h : n ≤ k) :
      block (pair ten (start k z)) 3 n = List.replicate n 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [extend, ih (by omega), zeros (by omega) (by omega),List.replicate_succ']
  rw [Nat.add_comm, seen, block, block, block]
  rw [a,b,c,tail k (by omega)]
  rfl

theorem length (k : Nat) : (pattern k).length = 3+k := by simp [pattern]; omega

theorem initial : start k z ≠ rev 10 (start k z) := by
  intro pal
  have a : pair ten (start k z) 0 = 7 := by rw [ends (by omega)]; rfl
  have b : low ten (start k z) 0 = high ten (start k z) 0 :=
    congrArg (fun v => atPos v 0) ((Ordinary.palindrome ten _).mp pal)
  unfold pair at a
  omega

theorem inherited (s : Safe (pattern k) false n) (h : k ≤ l) : Safe (pattern l) false n := by
  intro x p same _
  have cut := congrArg (List.take (3+k)) same
  rw [length, seen, take _ _ (by omega)] at cut
  have e : (pattern l).take (3+k) = pattern k := by
    rw [Nat.add_comm]
    simp [pattern,List.take_replicate,Nat.min_eq_left h]
  exact s x p (by rw [length,seen,cut,e]) (by simp)

def reach (fuel : Nat) : Nat → Nat → Bool
  | 0, x => x < 10^fuel && x == flip fuel x 0
  | i+1, x => x < 10^fuel && reach fuel i (x + flip fuel x 0)

theorem reached {fuel : Nat} (h : reach fuel t x = true) :
    orbit 10 x t = rev 10 (orbit 10 x t) := by
  induction t generalizing x with
  | zero =>
    simp only [reach,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rw [orbit,rev,←flip_correct h.1]
    exact h.2
  | succ t ih =>
    simp only [reach,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [shift]
    apply ih
    rw [Middle.next,rev,←flip_correct h.1]
    exact h.2

def Exact (k t : Nat) (z : Word 10) :=
  0 < t ∧ Safe (pattern k) false (t-1) ∧
  (∀ u, start k u ≠ rev 10 (start k u) ∧ guard (start k u) (t-1)) ∧
  orbit 10 (start k z) t = rev 10 (orbit 10 (start k z) t)

theorem certify {fuel : Nat} (s : Safe (pattern k) false (t-1))
    (h : 0<t ∧ reach fuel t (start k z) = true) : Exact k t z := by
  refine ⟨h.1,s,fun u => ⟨initial,?_⟩,reached h.2⟩
  exact s _ (realize k u).1 (by rw [length,recorded]) (by simp)

theorem formula (k : Nat) (z : Word 10) :
    start k z = 196*10^(2*k+z.length+3) + value z*10^(k+3) + 196 := by
  have h : value (List.replicate k (0 : Fin 10)) = 0 := by
    rw [value,List.reverse_replicate]
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,Coded.fromLow,ih]; rfl
  rw [start,fill,left,right,List.reverse_append,List.reverse_replicate]
  simp only [Coded.value_append,List.length_append,List.length_reverse,
    List.length_replicate,h,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    show (List.length ([6,9,1] : Word 10))=3 by rfl,
    show value ([1,9,6] : Word 10) = 196 by rfl,
    show value (List.reverse ([6,9,1] : Word 10)) = 196 by rfl]
  rw [show 2*k+z.length+3 = k+z.length+(k+3) by omega,
      Nat.pow_add 10 (k+z.length) (k+3),Nat.pow_add 10 k z.length]
  grind

/-- The two one-step rules can still accept an impossible history. -/
def route : List Nat → List Nat → Bool
  | _, [] => false
  | q, c::cs =>
    decide (c<2) &&
    if cs.isEmpty then !(different q c)
    else
      let r := add q 0 c
      let mustOne := r.top == 1 && c == 0 && r.bottom == 1 && r.full.getLast? == some 9
      different q c && (!locked q c || cs.head? == some 0) &&
        (!mustOne || cs.head? == some 1) && route (out q c) cs

def carries : List Nat := [1,0,0,0,0,1,0,0,0,1,1,1,0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0,1,0,0]

theorem false_path : carries.length = 31 ∧ route (pattern 9) carries = true := by
  decide +kernel

end DecimalDelay.Padded196
