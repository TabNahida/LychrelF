import NineOpenRate

/-! The usual centre is empty. For an odd total width use a single
literal digit after taking one pair off the outside of a three-digit
middle. Every needed node admits two sums with eleven ordered splits. -/
namespace Nine.Open
open Coded (value mirrorSum)
open PellMiddle
open PellRows (face)
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def small : Nat → Nat → W → List W → Bool
  | 0, _, _, _ => true
  | _+1, _, _, [] => false
  | t+1, u, w, v::vs =>
      (v.length == w.length) && (mirrorSum w + a u == b u*scale w+value v) &&
      small t (u/64) (saved u ++ v) vs

private theorem pass {u t : Nat} {w : W} {vs : List W} (h : small t u w vs=true) :
    path t u 0 w := by
  induction t generalizing u w vs with
  | zero => exact ⟨w,by simp⟩
  | succ t ih =>
    cases vs with
    | nil => simp [small] at h
    | cons v vs =>
      simp only [small,Bool.and_eq_true,beq_iff_eq] at h
      exact ⟨_,⟨v,h.1.1,h.1.2,rfl⟩,ih h.2⟩

structure Tip where
  u : Nat
  v : Nat
  q : Nat
  d : D
  vs : List W

def Tip.ok (z : Tip) (x : Node) :=
  z.u ∈ x.states ∧ link 9 z.u z.v z.q=true ∧ small 9 z.v [z.d] z.vs=true

instance (z : Tip) (x : Node) : Decidable (z.ok x) := by unfold Tip.ok; infer_instance

def leaf (z : Tip) : W → Prop := face [z.q] (fun w => w=[z.d])

theorem leaf_count (z : Tip) : tally 3 (leaf z) = splits z.q := by
  have a := PellRows.count 1 [z.q] (fun w => w=[z.d])
  have c (P : W → Prop) (e : ∀ i : D, P [i] ↔ i=z.d) : tally 1 P = 1 := by
    rw [tally]
    have h (i : D) : (if P [i] then 1 else 0 : Nat) = if i=z.d then 1 else 0 := by
      by_cases t : i=z.d <;> simp [e,t]
    simp only [h]
    have g : ∀ d ∈ List.finRange 10,
        ((List.finRange 10).map fun i => if i=d then 1 else 0).sum=1 := by decide +kernel
    exact g z.d (List.mem_finRange z.d)
  rw [c _ (by simp),Nat.mul_one,PellRows.prod,PellRows.prod,Nat.mul_one] at a
  exact a

theorem leaf_ok {z : Tip} {x : Node} {w : W} (h : z.ok x) (l : w.length=3)
    (m : leaf z w) : accepts 1 x w := by
  obtain ⟨i,j,w,rfl⟩ := PellCut.unpad w (by omega)
  rw [leaf,PellRows.pair,PellRows.face] at m
  obtain ⟨q,rfl⟩ := m
  exact ⟨z.u,h.1,lift i j q.symm h.2.1 (pass h.2.2)⟩

theorem tips {x : Node} (z v : Tip)
    (h : z.ok x ∧ v.ok x ∧ z.q ≠ v.q ∧ splits z.q+splits v.q=11) :
    11 ≤ total 1 1 x := by
  have d (w : W) (_ : w.length=3) (a : leaf z w) (b : leaf v w) : False :=
    h.2.2.1 (a.1.symm.trans b.1)
  rw [← h.2.2.2,← leaf_count,← leaf_count,← PellCount.split _ _ _ d]
  apply PellLengths.mono
  intro w l e
  exact e.elim (leaf_ok h.1 l) (leaf_ok h.2.1 l)

end Nine.Open
