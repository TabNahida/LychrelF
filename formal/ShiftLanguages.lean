import CarryInterior
import PacketDelay

/-! Universal existence for the cubic family. The separate carry
criterion is exported with this theorem for the symbolic enumeration. -/
namespace Packets.Cubic
open PowerCuts PowerCuts.Strip Ordinary

theorem everyWidth (r k : Nat) :
    let m := 2^(r+2)
    let b := (m+3)*(m/2)*(2*m+1)-1
    let x := seed b (digits (2^r)) (tip k)
    0<x ∧ width b x=12+k ∧ orbit b x (r+3)=b*x ∧
      ∀ i, i<r+3 → rev b (orbit b x i) ≠ orbit b x i := by
  have h := family r (tip k) rfl
  have e : 2^(r+2)=4*2^r := by rw [Nat.pow_add];omega
  have z : (2^(r+2)+3)*(2^(r+2)/2)*(2*2^(r+2)+1)-1 = radix (2^r) := by
    rw [e,show 4*2^r/2=2*2^r by omega,show 2*(4*2^r)=8*2^r by omega]
    rfl
  dsimp only
  rw [z,show 12+k=span 6 (tip k) by simp [span];omega]
  exact h

#print axioms everyWidth
end Packets.Cubic
