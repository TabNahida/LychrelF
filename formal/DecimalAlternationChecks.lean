import DecimalAlternationRules

/-!
Check a list of allowed palindrome records for every alternating prefix
of length at most nine. The least significant bit records the last step.
-/
namespace DecimalAlternation
open DecimalPhase
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def records (p g : Nat) : List Nat :=
  match p with
  | 1 => [0,1]
  | 2 => if g = 0 then [0,1,3] else [0,1,2]
  | 3 => if g = 0 then [0,1,3,4,5] else [0,1,2]
  | 4 => if g = 0 then [0,1,3,4,5] else [0,1,2,8,9,10]
  | 5 => if g = 0 then [0,1,3,4,5,16,17,19,20,21] else [0,1,2,8,9]
  | 6 => if g = 0 then [0,1,3,4,5,16,17,19] else [0,1,2,8,9,32,33,34,40,41]
  | 7 => if g = 0 then [0,1,3,4,5,16,17,19,64,65,67,68,69,80,81,83] else [0,2,8,32,34]
  | 8 => if g = 0 then [0,1,4,5,16,17,64,65,68,69] else [0,2,8,32,34,128]
  | _ => if g = 0 then [0,1,4,5,16,17,64,65,68,69] else [0,2,8,32,34]

def probe : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | n+1, i, a, b, d, m =>
    each 2 fun h =>
      if gain a (gain b h) = i then
        let x := first a (gain b h)
        let y := second a b h
        let out := records (9-n) i
        (if d = 4 then true else
          decide (2*m ∈ out) && probe n (turn i) x y (update a b h d) (2*m)) &&
        (if accept i a b h d then
          decide (2*m+1 ∈ out) && probe n (turn i) x y (after i d) (2*m+1)
         else true)
      else true

def entry (i a : Nat) := each 19 fun b => probe 9 i (a+1) b 0 0

theorem exhaust : (each 2 fun i => each 18 (entry i)) = true := by
  decide +kernel

theorem initial {i a b : Nat} (small : i < 2) (pos : 0 < a) (ha : a < 19) (hb : b < 19) :
    probe 9 i a b 0 0 = true := by
  have w := atLt (atLt exhaust small) (i:=a-1) (by omega)
  unfold entry at w
  rw [show a-1+1 = a by omega] at w
  have r := atLt w hb
  exact r

end DecimalAlternation
