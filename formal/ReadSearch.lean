import ReadBans

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

def jump (q : Nat) := q%10+10*(1-q/10)
def stay (q a : Nat) := 2*(q%10)+(1-q/10)+a

/-- A possible continuation of a strict ambiguity, with independent second columns.
    The growth history is stored in reverse order. -/
def probe : Nat → List Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,ds,x,y,A,B,L =>
    (x<y && (y<9 || 9<x) && A != 0 && B != 0 && L != 0) &&
    ((rootGain L != 0 && clean (10::ds).reverse) ||
     (flat 0 0 L != 0 && clean (1::ds).reverse))
  | n+1,ds,x,y,A,B,L =>
    (x<y && (y<9 || 9<x) && A != 0 && B != 0 && L != 0) &&
    (probe n (10::ds) (jump x) (jump y) (gain (x%10) (x/10) A)
       (gain (y%10) (y/10) B) (rootGain L) ||
     [0,1].any fun a => [0,1].any fun b =>
       probe n (1::ds) (stay x a) (stay y b)
         (flat a (x/10) A) (flat b (y/10) B) (flat 0 0 L))

def beginAt (x : Nat) : Bool :=
  (List.range 19).all (fun y => !probe 16 [] x y full full initial)

end DecimalSeventeen
