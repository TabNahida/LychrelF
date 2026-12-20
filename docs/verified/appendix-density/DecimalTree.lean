import DecimalPrefix

/-! A proof-carrying prefix partition. At an internal node the price
bounds the price of every child. This permits a shallow source cell to
bound the successor even when the successor requires additional digits. -/
namespace FourPhase.Prefix
open Orbit

inductive Tree where
  | leaf (price : Nat)
  | fork (price : Nat) (children : Nat → Tree)

def Tree.cap : Tree → Nat
  | .leaf p | .fork p _ => p

def read : Tree → List Nat → Nat
  | t, [] => t.cap
  | .leaf p, _::_ => p
  | .fork _ children, a::as => read (children a) as

def lead := (List.range 18).map (·+1)

def row (m data : Nat) := Tree.fork m (fun i => .leaf ((data >>> (8*i))%256))

def flat (data i : Nat) := Tree.leaf ((data >>> (8*i))%256)
end FourPhase.Prefix
