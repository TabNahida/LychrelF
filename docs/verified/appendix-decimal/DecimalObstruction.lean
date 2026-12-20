import DecimalLayers
namespace FourPhase
set_option maxRecDepth 20000
set_option maxHeartbeats 64000000
theorem checked_three : check three = true := by decide +kernel
theorem checked_six : check six = true := by decide +kernel

/-- The alternating middle in decimal cannot follow three ordinary
    steps and an overflow forever in a fixed-boundary return.
    No bound on either the radial depth or the temporal period is used. -/
theorem no_entry (k : Nat) :
    ¬ Path k (flat outside) (flat three) ∧ ¬ Path k (flat outside) (flat six) :=
  ⟨exclude checked_three k, exclude checked_six k⟩

#print axioms FourPhase.checked_three
#print axioms FourPhase.checked_six
#print axioms FourPhase.no_entry
end FourPhase
