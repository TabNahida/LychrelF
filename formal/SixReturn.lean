import BlockCertificate
import RunInvariant

/-!
Positive witnesses in the six-step census. The integer is part of
the statement. Every round gives a strict Lychrel number, and the
ordinary digit length grows by the stated amount at every round.
-/
namespace SixReturn
open Coded

def Witness (b g L n : Nat) : Prop :=
  ∃ (hb : 1 < b) (W : Nat → Nat), W 0 = n ∧
    ∀ k, Lychrel hb (W k) ∧ iterate hb (W k) 6 = W (k+1) ∧
      (digits hb (W k)).length = L + g*k

theorem paired {b : Nat} (hb : 1 < b) {p : RunCertificate.Row} {xs : List RunCertificate.Row}
    (len : xs.length = 5) (ok : RunCertificate.chain b 1 p p xs = true) :
    Witness b 2 (RunInvariant.size p) (p.num b 0) := by
  refine ⟨hb, p.num b, rfl, ?_⟩
  intro k
  have h := RunCertificate.traverse hb (RunCertificate.legal ok) ok k
  rw [len] at h
  exact ⟨RunCertificate.checked hb ok k, h.1,
    RunInvariant.row_width hb (RunCertificate.legal ok) k⟩

theorem single {b g : Nat} (hb : 1 < b) {p : BlockCertificate.Row}
    {xs : List BlockCertificate.Row} (len : xs.length = 5)
    (ok : BlockCertificate.chain b 1 g p p xs = true) :
    Witness b g (p.w+p.v) (p.num b 1 0) := by
  refine ⟨hb, fun k => p.num b 1 (g*k), by simp, ?_⟩
  intro k
  have h := BlockCertificate.traverse hb ok (g*k)
  rw [len] at h
  refine ⟨BlockCertificate.checked hb ok _, ?_, ?_⟩
  · simp only [Nat.mul_succ]
    exact h.1
  · rw [(BlockCertificate.meaning hb (BlockCertificate.legal ok) (g*k)).2.2.2]
    omega

#print axioms SixReturn.paired
#print axioms SixReturn.single

end SixReturn
