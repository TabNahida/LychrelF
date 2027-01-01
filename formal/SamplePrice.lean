import SampleSum

/-! One continuation inequality controls every finite stopping horizon,
even if the next type is chosen on the basis of earlier observations.
A label includes the sign of the next marker, its gap parity and residue. -/
namespace DecimalSample

abbrev Label := Fin 36
def labels := List.finRange 36

structure Game (S A : Type) where
  unit : Nat
  price : S → Nat
  charge : S → A → Label → Nat
  allowed : S → A → Label → Option S → Prop
  cover : ∀ i a r j, allowed i a r (some j) → price j ≤ charge i a r
  budget : ∀ i a, 36*unit + sumAt labels (charge i a) ≤ 36*price i

variable {S A : Type} (g : Game S A)

def due : Option S → Nat
  | none => 0
  | some s => g.price s

/-- Each live branch incurs one unit now. The children are charged at
the next smaller horizon. Totals use denominator 36^n. -/
inductive Expenditure : Nat → Option S → Nat → Prop
  | initial (s : Option S) : Expenditure 0 s 0
  | stopped (n : Nat) : Expenditure n none 0
  | pay {n : Nat} {i : S} (a : A) (next : Label → Option S) (cost : Label → Nat)
      (choice : ∀ r, g.allowed i a r (next r))
      (children : ∀ r, Expenditure n (next r) (cost r)) :
      Expenditure (n+1) (some i) (36^(n+1)*g.unit + sumAt labels cost)

theorem dominated {i : S} {a : A} {r : Label} {s : Option S}
    (p : g.allowed i a r s) : due g s ≤ g.charge i a r := by
  cases s with
  | none => exact Nat.zero_le _
  | some j => exact g.cover i a r j p

theorem continuation {n c : Nat} {s : Option S} (w : Expenditure g n s c) :
    c ≤ 36^n * due g s := by
  induction w with
  | initial | stopped => exact Nat.zero_le _
  | @pay n i a next cost valid children ih =>
    have h : sumAt labels cost ≤ sumAt labels (fun r => 36^n * g.charge i a r) :=
      sumAt_le _ fun r => Nat.le_trans (ih r) (Nat.mul_le_mul_left _ (dominated g (valid r)))
    rw [sumAt_times] at h
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans (Nat.add_le_add_left h _)
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (g.budget i a))

/-- Testable local sufficient conditions for pricing all finite gaps.
The last letter is accounted for by 'stop', including the empty gap. -/
structure GapProof (S : Type) where
  edge : S → Nat → S → Prop
  terminal : S → Nat
  bound : S → Nat → Nat → Nat
  stop : ∀ s, terminal s ≤ bound s 0 0
  extend : ∀ i j x u v, edge i x j →
    bound j (u%2) (v%9) ≤ bound i ((u+1)%2) ((v+x)%9)

inductive ReadGap (p : GapProof S) : S → S → Nat → Nat → Prop
  | empty (i : S) : ReadGap p i i 0 0
  | cons {i j k : S} {x u v : Nat} (step : p.edge i x j)
      (rest : ReadGap p j k u v) : ReadGap p i k (u+1) (v+x)

theorem price_gap (p : GapProof S) {i j : S} {u v : Nat} (r : ReadGap p i j u v) :
    p.terminal j ≤ p.bound i (u%2) (v%9) := by
  induction r with
  | empty i => exact p.stop i
  | cons step _ ih => exact Nat.le_trans ih (p.extend _ _ _ _ _ step)

end DecimalSample
