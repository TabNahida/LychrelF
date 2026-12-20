import StripFill
import EarlyQuartet
import ExactTrack

/-! Reduction of the equality case to a language on the first
palindrome. A leading run of four visits forces its digits into {0,1}. -/
namespace FourPhase.Strip
open Middle Orbit Prefix Early Exacts
variable {n : Nat}

def Placed (n : Nat) := hit n = 1 ∧ Placement (x n) 0

theorem clean {t : Plan} (h : Plays n (1::t)) : Clean n ∧ Plays (next n) t := by
  rw [Plays] at h
  have u : hit (next n) ≤ 1 := by unfold hit; split <;> decide
  exact ⟨⟨Nat.le_antisymm u h.2.1,h.1.symm⟩,h.2.2⟩

theorem binary (p : 0 < n) (w : Winner n) : Bits (x n) ∧ x n 0=1 := by
  have a := clean w.2
  have b := clean a.2
  have c := clean b.2
  have r := (at_four p ⟨w.1,a.1,b.1,c.1⟩).1
  have v : 0 < x n 0 := by rw [symmetric w.1]; exact leading p
  exact ⟨r,Nat.le_antisymm (r _) v⟩

theorem translate (p : 0 < n) (z : hit n = 1) :
    Plays n route ↔ PathFrom (x n) 0 (mode 0) := by
  change Plays n plan ↔ _
  rw [← path_iff p basic.2.2.1,Middle.Path,PathFrom,basic.1,Early.double z]
  simp only [Nat.zero_add]
  rfl

theorem convert (c : Complete) (p : 0 < n) : Winner n ↔ Placed n := by
  constructor
  · intro h
    obtain ⟨b,u⟩ := binary p h
    have z : ZeroFrom (x n) (size n) := fun _ l => padded _ _ l
    exact ⟨h.1,(path_rule c b u ⟨_,z⟩).mp ((translate p h.1).mp h.2)⟩
  · rintro ⟨z,t⟩
    exact ⟨z,(translate p z).mpr (sufficient (to_trail t (by decide : 0 < 2)))⟩

#print axioms FourPhase.Strip.binary
#print axioms FourPhase.Strip.translate
#print axioms FourPhase.Strip.convert
end FourPhase.Strip
