import AltRows
import AltSeven

/-! Count literal pairs of least-period words, anchored at the
first matched position. No identification by rotation or carry. -/
namespace Ribbon.Farey.AltCount
variable {b v : Nat}

def lengthWide (b v : Nat) := if v=3 ∧ 5≤b then 5 else v+4

def numberWide (b v : Nat) :=
  if v=3 then (if b=4 then 2 else 10*b-12)
  else 2*half b ((v-5)/2)

theorem exactWide (hb : 4≤b) (hv : 3≤v) (odd : v%2=1) :
    Card (Shows b v (lengthWide b v)) (numberWide b v) := by
  by_cases e : v=3
  · subst v
    by_cases f : b=4
    · subst b;exact sevenCount
    have g : 5≤b := by omega
    simpa [lengthWide,numberWide,g,f] using tripleCount g
  rw [numberWide,lengthWide,ite_eq_right e,ite_eq_right (fun h => e h.1)]
  have h := count hb ((v-5)/2)
  rw [show 2*((v-5)/2)+5=v by omega] at h
  exact h

#print axioms exactWide
end Ribbon.Farey.AltCount
