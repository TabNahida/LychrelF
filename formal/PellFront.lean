import DecimalDelay

/-! Determine the possible input widths and outer sums from the first
four digits at each end of a three-step target. -/
namespace PellFront
open Coded (Word value fromLow lead digits)
open Guard.Budget (ten)
open Middle (pair width high low upper next)
open DecimalDelay (add out block seen)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev T := next 10
abbrev W := width ten
def target (n : Nat) := 7436*(10^(n+4)+1)

private def ends : Word 10 := [7,4,3,6]
private def display (n : Nat) : Word 10 := ends ++ List.replicate n 0 ++ ends

private theorem display_value (n : Nat) : value (display n) = target n := by
  have z : value (List.replicate n (0 : Fin 10)) = 0 := by
    simp only [value,List.reverse_replicate]
    induction n <;> simp_all [List.replicate_succ,fromLow]
  have h : value ends = 7436 := rfl
  rw [display,Coded.value_append,Coded.value_append,z,h,List.length_replicate,
      show ends.length = 4 by rfl,target,Nat.pow_add]
  grind

theorem edges (n : Nat) :
    W (target n) = n+8 ∧ block (low ten (target n)) 0 4 = [6,3,4,7] ∧
    block (high ten (target n)) 0 4 = [7,4,3,6] := by
  have h : 0 < lead (display n) := by simp [display,ends,lead]; decide
  have v := (Coded.correct ten _ h).2
  rw [display_value] at v
  simp only [W,width,block,low,high,v,List.reverse_reverse,display,
             List.reverse_append,List.length_reverse,List.length_append,List.length_replicate]
  refine ⟨by simp [ends]; omega,?_,?_⟩
  · simp [ends,Middle.atPos]; decide
  · simp [ends,Middle.atPos]; decide

def last (q : List Nat) (a b c : Nat) := add (out (out q a) b) 0 c

def gain (q : List Nat) (a b c : Nat) :=
  (add q 0 a).top+(add (out q a) 0 b).top+(last q a b c).top

def accepts (q : List Nat) (a b c : Nat) :=
  let r := last q a b c
  r.units == [6,3,4,7].take q.length &&
  r.full.take q.length == [7,4,3,6].take q.length

def possible (q : List Nat) := [0,1].any fun a => [0,1].any fun b =>
  [0,1].any fun c => accepts q a b c

def kept : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (kept k).flatMap fun q =>
      ((List.range 19).map fun z => q++[z]).filter possible

theorem actual {x n : Nat} (p : 0 < x) (e : T (T (T x)) = target n)
    (k : Nat) (s : k ≤ 4) :
    let a := upper ten x k
    let b := upper ten (T x) k
    let c := upper ten (T (T x)) k
    accepts (seen x k) a b c = true ∧ W x+gain (seen x k) a b c = n+8 := by
  have p' : 0 < T x := by unfold T next; omega
  have p'' : 0 < T (T x) := by unfold T next; omega
  dsimp only
  have cols {y : Nat} (v : 0 < y) : add (seen y k) 0 (upper ten y k) =
      ⟨upper ten y 0,Middle.lower ten y k,block (low ten (T y)) 0 k,
        block (high ten (T y)) (upper ten y 0) k⟩ := by
    simpa only [seen,Nat.zero_add,show Middle.lower ten y 0 = 0 by rfl] using
      DecimalDelay.columns v 0 k
  obtain ⟨len,l,h⟩ := edges n
  unfold T at *
  have a := (DecimalDelay.output p k).1
  have b := (DecimalDelay.output p' k).1
  have c := DecimalDelay.full p'' k
  have z := show (seen x k).length = k from DecimalDelay.length ..
  constructor
  · simp only [accepts,last,z,a,b,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rw [cols p'']
      change block (low ten (next 10 (next 10 (next 10 x)))) 0 k = _
      rw [e,← l,DecimalDelay.take _ _ s]
    · rw [c,e,← h,DecimalDelay.take _ _ s,DecimalDelay.take _ _ (by omega)]
  · unfold W at *
    have u := (Middle.grows ten _ p).1
    have v := (Middle.grows ten _ p').1
    have w := (Middle.grows ten _ p'').1
    simp only [gain,last,a,b,cols p,cols p',cols p'']
    rw [e] at w
    omega

theorem prune {x n : Nat} (p : 0 < x) (e : T (T (T x)) = target n)
    (k : Nat) (s : k ≤ 4) : seen x k ∈ kept k := by
  induction k with
  | zero => simp [seen,kept,block]
  | succ k ih =>
    have t := (actual p e _ s).1
    have bits (y : Nat) : upper ten y (k+1) ∈ [0,1] := by
      have := Middle.hi_bit ten y (k+1)
      simp; omega
    have ok : possible (seen x (k+1)) = true :=
      List.any_eq_true.mpr ⟨_,bits x,List.any_eq_true.mpr
        ⟨_,bits (T x),List.any_eq_true.mpr ⟨_,bits (T (T x)),t⟩⟩⟩
    rw [kept,List.mem_flatMap]
    refine ⟨seen x k,ih (by omega),List.mem_filter.mpr ⟨?_,ok⟩⟩
    apply List.mem_map.mpr
    have lim : pair ten x k < 19 := by
      have l := Middle.small ten (digits ten x) k
      have r := Middle.small ten (digits ten x).reverse k
      unfold pair low high; omega
    exact ⟨pair ten x k,List.mem_range.mpr lim,by simp [seen,DecimalDelay.extend]⟩

theorem table : kept 4 =
    [[1,13,7,16],[7,13,12,9],[7,13,17,4],[7,13,17,9],[7,18,2,10],[7,18,7,0],[7,18,7,4]] :=
  by decide +kernel

end PellFront
