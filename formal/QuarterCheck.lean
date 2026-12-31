import QuarterCost
import QuarterData

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

def read (a b c : Nat) := (records a >>> (20*(19*b+c)))%1048576
def down (z : Nat) := z%16
def upTo (z : Nat) := (z/16)%16
def left (z : Nat) := (z/256)%64
def right (z : Nat) := (z/16384)%64

def normal (a : Nat) := a==1 || a==2 || a==5 || a==10

/-- Allowed leading sums with i units already spent after a free
interval and j still to spend before the next one. -/
def allow (a i j : Nat) : Bool :=
  match i,j with
  | 0,0 | 3,0 | 5,0 => normal a
  | 0,3 => normal a || a==4 || a==9
  | 1,2 => a==3 || a==6 || a==12
  | 2,1 => a==3 || a==7 || a==14
  | 0,5 => normal a || a==4 || a==9 || a==18
  | 2,3 => a==9
  | _,_ => false

def fits (a z : Nat) : Bool :=
  (down z < 9 || (left z).testBit 0) &&
  (upTo z < 9 || (right z).testBit 0) &&
  each 6 fun i => !(left z).testBit i ||
    each (6-i) fun j => !(right z).testBit j || allow a i j

def keeps (p q u : Nat) : Bool :=
  (((p <<< u)%64) ||| q) == q

def edge (z w u : Nat) : Bool :=
  (u != 0 || (min 9 (down z+1) ≤ down w && min 9 (upTo w+1) ≤ upTo z)) &&
  keeps (left z) (left w) u && keeps (right w) (right z) u

def move (a b c h : Nat) : Bool :=
  let r := up c h
  let s := up b r
  let x := one a s
  let y := two a b r
  let z := three a b c h
  edge (read a b c) (read x y z) (cost a x (up a s))

def cell (a b c : Nat) := fits a (read a b c) && each 2 (move a b c)
def row (a : Nat) := each 19 fun b => each 19 (cell a b)

def pass := each 18 fun a => row (a+1)

end DecimalRead.Quarter
