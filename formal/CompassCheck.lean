import DawnGate
import CompassTable

namespace DecimalRead.Compass
open Back (entry moves gate)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

-- The 79 positions of 01, 0001, 0000111, 000100011, 001010101,
-- 00001110001, 00010010111, 000100100011, 00100101010101 in that order.
def rise (i : Nat) := (0x5549891d223855311c22 >>> i)%2

def nextPhase (i : Nat) :=
  if i=1 then 0 else
  if i=5 then 2 else
  if i=12 then 6 else
  if i=21 then 13 else
  if i=30 then 22 else
  if i=41 then 31 else
  if i=52 then 42 else
  if i=64 then 53 else
  if i=78 then 65 else
  i+1

def lower (s : Nat) := row s % 128
def upper (s : Nat) := (row s >>> 7) % 128
def name (s : Nat) := (row s >>> 14) % 128
def col (s : Nat) := (row s >>> 21) % 8
def prefixAt (s : Nat) := (row s >>> 24) % 8192
def arc (s j : Nat) := (row s >>> (37+15*j)) % 32768
def read (s q : Nat) := (row s >>> (67+10*q)) % 1024
def digit (s q : Nat) := if col s < 3 then 19*prefixAt s+q else prefixAt s
def code (t u : Nat) := 32*(t+1)+u
def linked (s t u : Nat) := arc s 0 == code t u || arc s 1 == code t u

def valid (s : Nat) :=
  s < 815 && col s < 5 && lower s ≤ upper s && upper s ≤ 80

def first (i : Nat) :=
  nextPhase i < 79 && col i == 0 && prefixAt i == 0 && name i == i &&
  linked i (nextPhase i) (26 + rise i)

def inside (s q : Nat) :=
  let z := read s q
  if z < 128 then
    lower s ≤ z && z ≤ upper s &&
    (z != 18 || (2 ≤ col s && identify (digit s q) == name s))
  else
    let t := z-128
    t < 815 && col t == col s + 1 && prefixAt t == digit s q &&
    name t == name s && lower s ≤ lower t && upper t ≤ upper s

def floorOf (z : Nat) := if z < 128 then z else lower (z-128)
def ceilOf (z : Nat) := if z < 128 then z else upper (z-128)

def lift (s t r m : Nat) :=
  let a := read s (m/32-1)
  let b := read t r
  m == 0 || (ceilOf a < floorOf b || (a == 18 && b == 18) ||
    (128 ≤ a && 128 ≤ b && linked (a-128) (b-128) (m%32)))

def along (s r e : Nat) :=
  let z := moves (e%32) r
  e == 0 || (lift s (e/32-1) r (z%1024) && lift s (e/32-1) r (z/1024))

def audit (s : Nat) :=
  valid s && each 19 (fun r =>
    inside s r && along s r (arc s 0) && along s r (arc s 1))

theorem roots : each 79 first = true := by decide +kernel

theorem audited : each 815 audit = true := by decide +kernel
end DecimalRead.Compass
