import SeamSamples

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

/-- One byte per pair. The least significant byte is on the outside. -/
def P (n : Nat) := 256^n
def units (n : Nat) := (P n-1)/255
def lane (a i : Nat) := a/P i%256

/-- Test a byte bound by ruling out the top bit both before and after
adding a bias. The first test makes the addition carry-free. -/
def limited (n m a : Nat) : Bool :=
  a &&& (128*units n) == 0 &&
  (a+(127-m)*units n) &&& (128*units n) == 0

structure Frame where
  A : Nat
  C : Nat
  L : Nat
  H : Nat

/-- Input to this test need not have been produced by the frame generator. -/
def test (n q z w : Nat) (r : Frame) :=
  let d := radix z
  let a := r.A
  let c := r.C
  limited n 18 q && limited (n+1) d a && limited (n+1) 1 c &&
  limited n 9 r.L && limited n 9 r.H &&
  a%256 == 1 && c%256 == 0 && lane a 1 ≤ q%256 &&
  lane a n == (gate z).a && lane c n == (gate z).c &&
  q+10*(a%P n) == a/256+d*r.H+9*units n &&
  q+c%P n == r.L+10*(c/256) && w == r.H+r.L

/-- The next three functions propose packed rows. Nothing relies on
a convergence bound for the eight carry iterations. -/
def trial (n q b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let t := trial n q b i
    ((q+118*units n+(t/256+b*(P n/256))) &&& (128*units n))/128

def guess (n q z : Nat) : Frame :=
  let p := P n
  let e := units n
  let c := 256*(e-((q+246*e) &&& (128*e))/128)
  let b := if (gate z).a=0 then 1 else 0
  let u := trial n q b 8
  let y := q+(u/256+b*(p/256))-10*u
  let a := if radix z=1 then e-u+p*(gate z).a else 1+256*(q+e-10*u)
  let h := if radix z=1 then y else 1+256*(y%(p/256))
  ⟨a,c,q+c%p-10*(c/256),h⟩

def evolve (n q : Nat) : Nat → Nat
  | 0 => q
  | i+1 =>
    let r := guess n (evolve n q i) (code i)
    r.H+r.L

end DecimalSeam.Bytes
