import HexLiteral

/-!
Elaborate long hexadecimal constants as balanced trees of natural-number
addition and left shift. Each leaf has at most 4096 bits. This avoids
quadratic decimal conversions during export. The independent reader
parses exactly these two operations and natural literals in final goals.
-/
namespace SlotLiteral
open Lean Elab Term

private def pieces (s : Array Char) : Nat → Nat → Nat → Expr
  | 0, _, _ => mkRawNatLit 0
  | k+1, offset, len =>
    if len ≤ 1024 then
      mkRawNatLit (HexLiteral.parse s 64 offset len)
    else
      let half := len/2
      let a := pieces s k offset (len-half)
      let b := pieces s k (offset+len-half) half
      mkApp2 (mkConst `Nat.add) b (mkApp2 (mkConst `Nat.shiftLeft) a (mkRawNatLit (4*half)))

elab "slots%" s:str : term => do
  let digits := s.getString.toList.toArray
  unless 0 < digits.size && digits.size < 2^63 &&
    digits.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) do
      throwError "expected a nonempty lowercase hexadecimal integer"
  return pieces digits 64 0 digits.size

end SlotLiteral
