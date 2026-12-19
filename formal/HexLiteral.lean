import Lean.Elab.Term

/-!
Balanced input for long natural-number literals. This elaborator
produces only a numeral. Its implementation is absent from the
exported theorems. A separate check reads their final types.
-/
namespace HexLiteral
open Lean Elab Term

def parse (s : Array Char) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, fromIdx, n =>
    if n ≤ 256 then Id.run do
      let mut q := 0
      for i in [fromIdx:fromIdx+n] do
        let c := s[i]!.toNat
        q := q*16 + if c ≤ 57 then c-48 else c-87
      return q
    else
      let mid := n-n/2
      parse s k fromIdx mid * 2^(4*(n/2)) + parse s k (fromIdx+mid) (n/2)

elab "bigHex%" s:str : term => do
  let digits := s.getString.toList.toArray
  unless 0 < digits.size && digits.size < 2^63 &&
    digits.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) do
      throwError "expected a nonempty lowercase hexadecimal integer"
  return mkRawNatLit (parse digits 64 0 digits.size)

end HexLiteral
