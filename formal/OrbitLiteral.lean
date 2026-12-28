import HexLiteral
import EndAgreement

/-! Make intermediate integers available as raw numeral literals. The
elaborator is used only to write the numbers. Each interval between them
is proved by kernel reduction and these proofs are composed below. -/
namespace OrbitLiteral

theorem follow {b n x y z t : Nat}
    (first : Ordinary.orbit b x n = y) (last : Ordinary.orbit b y t = z) :
    Ordinary.orbit b x (n+t) = z := by
  suffices h : Ordinary.orbit b x (n+t) = Ordinary.orbit b y t from h.trans last
  clear last
  induction t with
  | zero => exact first
  | succ i ih =>
    rw [Nat.add_succ,Ordinary.orbit,Ordinary.orbit,ih]

open Lean Elab Term

elab "frame%" fromId:ident b:num d:num "[" ns:num,* "]" : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo fromId
  let info ← getConstInfo name
  let some (.lit (.natVal initial)) := info.value? |
    throwError "expected a starting natural numeral"
  let mut x := initial
  for w in ns.getElems do
    x := x + RunCertificate.fixedReverse b.getNat d.getNat w.getNat x
  return mkRawNatLit x

end OrbitLiteral
