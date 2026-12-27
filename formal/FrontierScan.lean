import FrontierBits
import PositiveSteps

/-! A verdict code has a positive-time outcome (low three bits), a flag
    for a nonpalindromic input (bit three), and a finite step count. -/
namespace Frontier
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000
def jump (n : Nat) := n + flip n
def witness (k : Nat) : Nat := if k=2 then 501207 else if k=3 then 1645155 else
  if k=4 then 4384011 else 4579443
def done (v x : Nat) : Bool :=
  if v=0 then x==flip x else
  if v=1 then decide (8≤x) && jump (jump (jump (jump x))) == 2*x+3*2^x.log2 else
  x==witness v

def test (v : Nat) : Nat → Nat → Bool
  | 0, x => done v x
  | i+1, x => x != flip x && test v i (jump x)

def check (x q : Nat) : Bool :=
  (x != flip x) == (q/8%2 == 1) && test (q%8) (q%65536/16) (jump x)

def scan : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | i+1, lo, q => check lo q && scan i (lo+1) (q/65536)

structure Page where
  size : Nat
  data : Nat

def len : List Page → Nat
  | [] => 0
  | b::l => b.size+len l

def good : Nat → List Page → Prop
  | _, [] => True
  | lo, b::l => scan b.size lo b.data=true ∧ good (lo+b.size) l

end Frontier
