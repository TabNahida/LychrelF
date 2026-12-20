import StripProgram

/-! Explicit paths in the reverse direction. A prescribed next
boundary fixes every high carry, so no search is needed here. -/
namespace FourPhase.Strip
open Middle

def pairOK : Plan → Nat → Nat → Nat → Bool
  | [], _, b, _ => b == 0
  | t::w, a, b, x =>
    decide (x ≤ 18 ∧ good t a x (top b) ∧ bot b = (x+bot a)/10 ∧
        hold b = store t x (top b)) &&
    pairOK w (a/64) (b/64) (lo a x + hi t a x (top b))

theorem pair_sound {w : Plan} {a b x : Nat} (h : pairOK w a b x = true) :
    b ∈ advance w a x := by
  induction w generalizing a b x with
  | nil => simp only [pairOK,beq_iff_eq] at h; simp [advance,h]
  | cons t w ih =>
    rw [pairOK,Bool.and_eq_true] at h
    obtain ⟨l,g,e,v⟩ := of_decide_eq_true h.1
    exact (arc l).mpr ⟨g,e,v,ih h.2⟩

def passes (a : Nat) : List Nat → List Nat → Nat → Bool
  | [], [], b => a == b
  | x::xs, v::vs, b => pairOK plan a v x && passes v xs vs b
  | _, _, _ => false

theorem passes_sound {xs vs : List Nat} {a b : Nat}
    (ok : passes a xs vs b = true) : Chain plan a xs b := by
  induction xs generalizing a vs with
  | nil =>
    cases vs
    · exact beq_iff_eq.mp ok
    · contradiction
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [passes,Bool.and_eq_true] at ok
      exact ⟨v,pair_sound ok.1,ih ok.2⟩

def Bridge (m d : Nat) := Chain plan (mode m) (sums (run m d)) (mode d)

#print axioms FourPhase.Strip.pair_sound
#print axioms FourPhase.Strip.passes_sound
end FourPhase.Strip
