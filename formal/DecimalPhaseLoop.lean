import DecimalPhasePath

/-!
Read the full phase and, in the alternating case, the eight-step
clock. Every assertion concerns the actual reverse-and-add map.
-/
namespace DecimalPhase
open Ordinary (orbit)
set_option maxHeartbeats 800000

theorem phase {i x p : Nat} (h : repeats i x p) {t : Nat} (le : t ≤ p) :
    label (orbit 10 x t) = advance i t ∧ A (orbit 10 x t) = leading (advance i t) := by
  by_cases z : t = 0
  · subst t
    exact (onLoop h 0 h.2.1).1
  have e := (onLoop h (t-1) (by omega)).2.1
  change V3 (advance i (t-1+1)) (orbit 10 x (t-1+1)) at e
  rw [show t-1+1 = t by omega] at e
  exact e

theorem samePhase {i j x y p q t u : Nat} (h : repeats i x p) (k : repeats j y q)
    (left : t ≤ p) (right : u ≤ q) (equal : triple (orbit 10 x t) = triple (orbit 10 y u)) :
    advance i t = advance j u := by
  rw [←(phase h left).1, ←(phase k right).1]
  simp only [triple,Prod.mk.injEq] at equal
  unfold label
  rw [equal.1,equal.2.1,equal.2.2]

theorem inside {i x p t : Nat} (f : follows i x p) (lo : 32 ≤ t) (hi : t+32 ≤ p) (room : 64 < p) :
    label (orbit 10 x t) = advance i t ∧ A (orbit 10 x t) = leading (advance i t) := by
  by_cases lt : t+32 < p
  · exact (interior f lo lt).1
  by_cases front : 32 < t
  · have e := (interior (t:=t-1) f (by omega) (by omega)).2.1
    change V3 (advance i (t-1+1)) (orbit 10 x (t-1+1)) at e
    rw [show t-1+1 = t by omega] at e
    exact e
  omega

theorem altPhase {i : Nat} (small : i < 2) (t : Nat) : advance i t < 2 := by
  induction t with
  | zero => exact small
  | succ t ih =>
    rw [advance]
    unfold turn
    split <;> first | omega | split <;> first | omega | split <;> omega

theorem altStep {i x t : Nat} (pos : 0 < x) (small : i < 2) (a : edge i x t) :
    triple (orbit 10 x t) = alt (slot (orbit 10 x t)) ∧
    slot (orbit 10 x (t+1)) = (slot (orbit 10 x t)+1)%8 ∧
    orbit 10 x (t+1) ≠ Ordinary.rev 10 (orbit 10 x (t+1)) := by
  have u := altPhase small t
  have k := a.2.2 u
  exact ⟨k.1,k.2.2,different (positive pos t) u a⟩

theorem clock {i x p : Nat} (h : repeats i x p) (small : i < 2) {t : Nat} (le : t ≤ p) :
    slot (orbit 10 x t) = (slot x+t)%8 := by
  induction t with
  | zero =>
    have b : slot x < 8 := by unfold slot dial; split <;> split <;> first | omega | split <;> first | omega | split <;> omega
    exact (Nat.mod_eq_of_lt b).symm
  | succ t ih =>
    rw [(altStep h.1.2.1 small (onLoop h t le)).2.1,ih (by omega)]
    omega

theorem alternating {i x p : Nat} (h : repeats i x p) (small : i < 2) :
    8 ∣ p ∧ ∀ t, t < p → triple (orbit 10 x t) = alt ((slot x+t)%8) ∧
      orbit 10 x (t+1) ≠ Ordinary.rev 10 (orbit 10 x (t+1)) := by
  constructor
  · have c := clock h small (Nat.le_refl p)
    have k := h.2.2.2
    simp only [triple,Prod.mk.injEq] at k
    unfold slot at c
    rw [k.1,k.2.1] at c
    omega
  intro t lt
  have a := altStep h.1.2.1 small (onLoop h t lt)
  rw [←clock h small (Nat.le_of_lt lt)]
  exact ⟨a.1,a.2.2⟩

theorem alternatingInterior {i x p t : Nat} (f : follows i x p) (small : i < 2)
    (lo : 32 ≤ t) (hi : t+32 < p) :
    triple (orbit 10 x t) = alt (slot (orbit 10 x t)) ∧
    slot (orbit 10 x (t+1)) = (slot (orbit 10 x t)+1)%8 ∧
    orbit 10 x (t+1) ≠ Ordinary.rev 10 (orbit 10 x (t+1)) :=
  altStep f.2.1 small (interior f lo hi)

end DecimalPhase
