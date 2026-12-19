import Repdigits

/-! Sharp finite bounds below two minima. The exclusions are ordinary
kernel reductions. Infinite avoidance comes from the symbolic families. -/
open Ordinary
namespace VanLandingham

/-- Short-circuit after a hit, always testing the *next* integer. -/
def hits (b x : Nat) : Nat → Bool
  | 0 => false
  | u+1 =>
    let y := x + rev b x
    y == rev b y || hits b y u

theorem hits_correct {x b u : Nat} (h : hits b x u = true) :
    ∃ t, t ≤ u ∧ First b x t := by
  induction u generalizing x with
  | zero => simp [hits] at h
  | succ u ih =>
    let y := x + rev b x
    by_cases pal : y = rev b y
    · exact ⟨1,by omega,by decide,pal,by omega⟩
    have later : hits b y u = true := by
      simpa [hits,y,show x + rev b x ≠ rev b (x + rev b x) from pal] using h
    obtain ⟨t,le,ht,eq,early⟩ := ih later
    refine ⟨t+1,by omega,by omega,by rw [shift]; exact eq,?_⟩
    rintro (_|i) hi lt
    · omega
    rw [shift]
    cases i with
    | zero => exact pal
    | succ i => exact early _ (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem smaller_four : ∀ i : Fin 254, hits 4 (i.val+1) 16 = true := by decide +kernel

theorem smaller_two : ∀ i : Fin 21, hits 2 (i.val+1) 5 = true := by decide +kernel

theorem gap_four : ∀ i : Fin 62, ((i.val+256 == 290) || hits 4 (i.val+256) 17) = true := by
  decide +kernel

theorem at_time {n b t : Nat}
    (hit : orbit b n (t+1) = rev b (orbit b n (t+1)))
    (before : ∀ i : Fin t, orbit b n (i.val+1) ≠ rev b (orbit b n (i.val+1))) :
    First b n (t+1) := by
  refine ⟨by omega,hit,?_⟩
  rintro (_|i) hi lt
  · omega
  exact before ⟨i,by omega⟩

theorem sharp : First 2 20 5 ∧ First 4 199 16 := by
  constructor <;> apply at_time <;> decide +kernel

theorem binary_minimum :
    Coded.Lychrel (b:=2) (by decide) 22 ∧ Lychrel 2 22 ∧
    (∀ n, Lychrel 2 n → 22 ≤ n) ∧
    (∀ n, 0 < n → n < 22 → ∃ t, t ≤ 5 ∧ First 2 n t) := by
  have s : Coded.Lychrel (b:=2) (by decide) 22 :=
    PowerBases.five_seed (r:=0) (by decide)
  have small (n : Nat) (hn : 0 < n) (lt : n < 22) : ∃ t, t ≤ 5 ∧ First 2 n t := by
    have h : hits 2 (n-1+1) 5 = true := smaller_two ⟨n-1,by omega⟩
    rw [Nat.sub_add_cancel hn] at h
    exact hits_correct h
  refine ⟨s,of_strict s,?_,small⟩
  intro n h
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨_,_,p⟩ := small n h.1 lt
  exact Repdigits.excludes p h

/-- A palindrome that satisfies the positive-time definition. -/
theorem quaternary :
    Lychrel 4 255 ∧ ¬Coded.Lychrel (b:=4) (by decide) 255 ∧
    orbit 4 255 6 = orbit 4 318 8 := by
  exact ⟨Repdigits.long (r:=1) (b:=4) (by decide) (by decide) 0,
    Repdigits.not_strict (b:=4) (by decide) 3,
    Repdigits.merge (r:=1) (b:=4) (by decide) (by decide) 0⟩

theorem quaternary_minimum :
    Lychrel 4 255 ∧ (∀ n, Lychrel 4 n → 255 ≤ n) ∧
    (∀ n, 0 < n → n < 255 → ∃ t, t ≤ 16 ∧ First 4 n t) := by
  have small (n : Nat) (hn : 0 < n) (lt : n < 255) : ∃ t, t ≤ 16 ∧ First 4 n t := by
    have h : hits 4 (n-1+1) 16 = true := smaller_four ⟨n-1,by omega⟩
    rw [Nat.sub_add_cancel hn] at h
    exact hits_correct h
  refine ⟨quaternary.1,?_,small⟩
  intro n h
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨_,_,p⟩ := small n h.1 lt
  exact Repdigits.excludes p h

/-- In the strict convention the only possible smaller input than 318
is 290. This statement makes no decision about its infinite trajectory. -/
theorem strict_quaternary_bounds :
    Coded.Lychrel (b:=4) (by decide) 318 ∧
    ∀ n, Coded.Lychrel (b:=4) (by decide) n → n = 290 ∨ 318 ≤ n := by
  refine ⟨PowerBases.five_seed (r:=1) (by decide),?_⟩
  intro n strict
  have good := of_strict strict
  have lower := quaternary_minimum.2.1 n good
  by_cases eq : n = 255
  · subst n
    exact False.elim (quaternary.2.1 strict)
  by_cases lt : n < 318
  · have h : ((n-256+256 == 290) || hits 4 (n-256+256) 17) = true :=
      gap_four ⟨n-256,by omega⟩
    rw [Nat.sub_add_cancel (by omega : 256 ≤ n),Bool.or_eq_true,beq_iff_eq] at h
    rcases h with same|checked
    · exact Or.inl same
    obtain ⟨_,_,p⟩ := hits_correct checked
    exact False.elim (Repdigits.excludes p good)
  · exact Or.inr (by omega)

#print axioms VanLandingham.sharp
#print axioms VanLandingham.binary_minimum
#print axioms VanLandingham.quaternary
#print axioms VanLandingham.quaternary_minimum
#print axioms VanLandingham.strict_quaternary_bounds

end VanLandingham
