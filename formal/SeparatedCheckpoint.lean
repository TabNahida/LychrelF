import SeparatedCopies

/-! A checkpoint can replace the width bound on *later* rows.
The guard here is a hypothesis about all finite middles. It is supplied
separately, as is the initial exclusion for the actual reference. -/
namespace Separated
open Ordinary (orbit rev)
open Middle (width pair)
variable {b x h t d u i : Nat}
set_option maxHeartbeats 3000000

def quiet (b x t : Nat) :=
  ∀ i, i ≤ t → orbit b x i ≠ rev b (orbit b x i)

/-- After the checkpoint the two ends need only have the listed sums.
The word being tested must have disjoint ends. -/
def guarded (hb : 1 < b) (x h u : Nat) :=
  ∀ y, 0 < y → 2*h ≤ width hb y →
    (∀ i, i < h → pair hb y i = pair hb x i) →
    ∀ i, 0 < i → i ≤ u → orbit b y i ≠ rev b (orbit b y i)

private theorem restart (b x t u : Nat) :
    orbit b x (t+u) = orbit b (orbit b x t) u := by
  induction u with
  | zero => rfl
  | succ i ih =>
    rw [Nat.add_succ,orbit,ih,orbit.eq_2 b (orbit b x t)]

private theorem alive {b x : Nat} (p : 0 < x) (t : Nat) :
    0 < orbit b x t := by
  induction t with
  | zero => exact p
  | succ t ih => rw [orbit]; omega

theorem checkpoint (hb : 1 < b) (p : 0 < x) (first : quiet b x t)
    (room : width hb (orbit b x t) ≤ d) (known : h ≤ width hb (orbit b x t))
    (second : guarded hb (orbit b x t) h u) :
    quiet b (twin b x d) (t+u) := by
  intro i hi
  by_cases k : i ≤ t
  · exact fun e => first i k ((twin_preserves hb p room k).2.2.mp e)
  have c := twin_preserves hb p room (Nat.le_refl t)
  have y : 0 < orbit b (twin b x d) t := alive (by unfold twin; omega) t
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
  rw [restart]
  exact second _ y (by omega) (fun i v => c.2.1 i (by omega)) j (by omega) (by omega)

end Separated
