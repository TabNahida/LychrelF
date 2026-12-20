import EarlyTrace

/-!
A schedule lists the additions after its initial palindrome.
The low bit of each symbol requires a visit. The other bit says
whether a new leading digit must be inserted.
-/
namespace FourPhase.Middle
open Orbit Ordinary Early
abbrev Plan := List Nat

def Plays : Nat → Plan → Prop
  | _, [] => True
  | n, t::w => t/2 = δ n ∧ t%2 ≤ hit (next n) ∧ Plays (next n) w

def count : Plan → Nat
  | [] => 0
  | t::w => t%2 + count w

theorem shift (n l : Nat) : term n (l+1) = term (next n) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [show term n (l+1+1) = next (term n (l+1)) by rfl,ih]; rfl

theorem split (n l : Nat) : hits n (l+1) = hit (next n) + hits (next n) l := by
  induction l with
  | zero => exact Nat.add_comm _ _
  | succ l ih =>
    rw [hits,ih,show hits (next n) (l+1) = hits (next n) l + hit (orbit 10 (next n) (l+1)) from hits.eq_2 ..,Nat.add_assoc]
    rw [show orbit 10 n (l+1+1) = orbit 10 (next n) (l+1) from shift ..]

theorem contributes {n : Nat} {w : Plan} (p : Plays n w) : count w ≤ hits n w.length := by
  induction w generalizing n with
  | nil => exact Nat.le_refl _
  | cons t w ih =>
    rw [Plays] at p
    rw [List.length_cons,count,split]
    exact Nat.add_le_add p.2.1 (ih p.2.2)

def permits (n : Nat) (options : List Plan) := ∃ w ∈ options, Plays n w

def residual (d : Nat) (A : List Plan) :=
  A.filterMap fun w => match w with
    | [] => none
    | t::v => if t=d then some v else none

theorem back {n : Nat} {A : List Plan}
    (p : permits (next n) (residual (2*δ n + hit (next n)) A)) : permits n A := by
  obtain ⟨v,m,q⟩ := p
  obtain ⟨w,h,e⟩ := List.mem_filterMap.mp m
  have b : hit (next n) ≤ 1 := by unfold hit; split <;> decide
  cases w with
  | nil => contradiction
  | cons t w =>
    simp only at e
    split at e
    · rename_i a
      have hw := Option.some.inj e
      subst v
      exact ⟨t::w,h,by rw [Plays]; exact ⟨by omega,by omega,q⟩⟩
    · contradiction

def v5 : List Plan := [[2,1,1,1,1],[1,1,1,2,1]]
def v6 : List Plan := [[0,1,2,1,1,1,1]]
def v7 : List Plan :=
   [[1,2,1,2,0,3,1,1,1],[1,1,2,1,2,0,3,1,1],[1,1,1,2,1,2,0,3,1]]
def v8 : List Plan := [[1,1,2,1,2,0,3,1,1,1],[1,1,1,2,1,2,0,3,1,1]]

#print axioms FourPhase.Middle.contributes
#print axioms FourPhase.Middle.back
end FourPhase.Middle
