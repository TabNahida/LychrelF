import MidData

/-! A count upper bound and a pruned enumeration of extremal schedules.
The start state of an inclusive record is a palindrome, so all three
pair sums at that state are even. -/
namespace FourPhase.Middle
open Orbit Ordinary Early

def raw (v : Triple) := table v.a v.b >>> (44*v.c)
def lane (p i : Nat) := (p >>> (4*i))%16
def cap (v : Triple) := lane (raw v)

def checkpoint (p : Nat) : Bool :=
  decide (lane p 5 ≤ 4 ∧ lane p 7 ≤ 5 ∧ lane p 9 ≤ 6 ∧ lane p 10 ≤ 7)

def valid (p q m i : Nat) : Bool := decide (m + lane q i ≤ lane p (i+1))
def edge (v : Triple) (e : Nat) : Bool :=
  let w := v.move e
  (List.range 10).all (valid (raw v) (raw w) (v.mirror w))

def audit (v : Triple) : Nat → Nat → List Plan → Bool
  | 0, r, A => decide (r = 0 → [] ∈ A)
  | t+1, r, A =>
    if cap v (t+1) < r then true else
    [0,1].all fun e =>
      let w := v.move e
      [0,1].all fun m =>
        if m > v.mirror w then true else
        audit w t (r-m) (residual (2*v.inc e+m) A)

def Even (v : Triple) := v.a%2=0 ∧ v.b%2=0 ∧ v.c%2=0
instance (v : Triple) : Decidable (Even v) := by unfold Even; infer_instance

def Tests (v : Triple) : Bool :=
  if Even v then
    (audit v 5 4 v5 && audit v 7 5 v6) && (audit v 9 6 v7 && audit v 10 7 v8)
  else true

def scan (a : Nat) : Bool :=
  (List.range 19).all fun b => (List.range 19).all fun c =>
    let v : Triple := ⟨a,b,c⟩
    (checkpoint (raw v) && (edge v 0 && edge v 1)) && Tests v

def Checks := ((List.range 18).map (·+1)).all scan = true

theorem checked_row (ok : Checks) {v : Triple} (good : v.Good) :
    (checkpoint (raw v) = true ∧ edge v 0 = true ∧ edge v 1 = true) ∧ Tests v = true := by
  obtain ⟨a,b,c⟩ := v
  change 1 ≤ a ∧ a < 19 ∧ b < 19 ∧ c < 19 at good
  have ax : a ∈ (List.range 18).map (·+1) :=
    List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  have s := List.all_eq_true.mp ok a ax
  have g := List.all_eq_true.mp s b (List.mem_range.mpr good.2.2.1)
  have t := List.all_eq_true.mp g c (List.mem_range.mpr good.2.2.2)
  simp only [Bool.and_eq_true] at t
  exact t

theorem upper (ok : Checks) {t n : Nat} (p : 0 < n) (l : t ≤ 10) : hits n t ≤ cap (view n) t := by
  induction t generalizing n with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have row := (checked_row ok (state p)).1.2
    have edge_ok : edge (view n) (h n 3) = true := by
      rcases (show h n 3 = 0 ∨ h n 3 = 1 by have : h n 3 ≤ 1 := bit_bound ..; omega) with z|z
      · rw [z]; exact row.1
      · rw [z]; exact row.2
    have s := of_decide_eq_true (List.all_eq_true.mp edge_ok t (List.mem_range.mpr l))
    change (view n).mirror ((view n).move (h n 3)) + cap ((view n).move (h n 3)) t ≤
        cap (view n) (t+1) at s
    rw [(transition p).2] at s
    rw [split]
    exact Nat.le_trans (Nat.add_le_add (detectable n) (ih (by unfold next; omega) (by omega))) s

theorem enumerated (ok : Checks) {n t r : Nat} {A : List Plan} (p : 0 < n)
    (l : t ≤ 10) (c : audit (view n) t r A = true) (g : r ≤ hits n t) : permits n A := by
  induction t generalizing n r A with
  | zero =>
    rw [hits] at g
    exact ⟨[],(of_decide_eq_true c) (by omega),trivial⟩
  | succ t ih =>
    have cap_ok := Nat.le_trans g (upper ok p l)
    rw [audit,ite_eq_right (by omega)] at c
    have b : hit (next n) ≤ 1 := by unfold hit; split <;> decide
    have x := List.all_eq_true.mp c (h n 3) (bit (bit_bound ..))
    have y := List.all_eq_true.mp x (hit (next n)) (bit b)
    obtain ⟨e,w⟩ := transition p
    rw [e,w,ite_eq_right (Nat.not_lt.mpr (detectable _))] at y
    rw [split] at g
    exact back (ih (by unfold next; omega) (by omega) y (by omega))

#print axioms FourPhase.Middle.upper
#print axioms FourPhase.Middle.enumerated
end FourPhase.Middle
