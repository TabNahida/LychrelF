import PellFront

namespace PellFront
open Coded (Word value fromLow lead digits)
open Guard.Budget (ten)
open Middle (pair width high low upper next)
open DecimalDelay (add out block seen)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def short (q r : List Nat) :=
  (q=[7,13,12] ∧ r=[8,4,3]) ∨ (q=[7,13,17] ∧ r=[8,4,7]) ∨
  (q=[7,18,2] ∧ r=[8,8,3]) ∨ (q=[7,18,7] ∧ r=[8,8,7])

instance (q r : List Nat) : Decidable (short q r) := by unfold short; infer_instance

private theorem leaf : ∀ q ∈ kept 4, ∀ a ∈ [0,1], ∀ b ∈ [0,1], ∀ c ∈ [0,1],
    accepts q a b c = true →
    (add q 0 a).top = 0 ∧
    ((gain q a b c = 0 ∧ q=[1,13,7,16] ∧ (add q 0 a).full=[2,3,8,6]) ∨
     (gain q a b c = 1 ∧ short (q.take 3) ((add q 0 a).full.take 3))) := by
  rw [table]
  decide +kernel

theorem front {x n : Nat} (p : 0 < x) (e : T (T (T x)) = target n) :
    W (T x) = W x ∧
    ((W x = n+8 ∧ seen x 4 = [1,13,7,16] ∧ block (high ten (T x)) 0 4 = [2,3,8,6]) ∨
     (W x = n+7 ∧ short (seen x 3) (block (high ten (T x)) 0 3))) := by
  have h := prune p e 4 (by decide)
  -- The first choice of carry also determines the first output digits.
  have bit (y : Nat) : upper ten y 4 ∈ [0,1] := by
    have := Middle.hi_bit ten y 4
    simp; omega
  let a := upper ten x 4
  let b := upper ten (T x) 4
  let c := upper ten (T (T x)) 4
  have act := actual p e 4 (by decide)
  obtain ⟨z,u⟩ := leaf (seen x 4) h a (bit x) b (bit (T x)) c (bit (T (T x))) act.1
  have top : upper ten x 0 = 0 := by
    have r := DecimalDelay.columns p 0 4
    rw [Nat.zero_add,show Middle.lower ten x 0 = 0 by rfl] at r
    unfold seen at z
    change (add (block (pair ten x) 0 4) 0 (upper ten x 4)).top = 0 at z
    rw [r] at z
    exact z
  have full := DecimalDelay.full p 4
  rw [top,Nat.add_zero] at full
  have hlen : W (T x) = W x := by
    rw [W,T,(Middle.grows ten x p).1,top,Nat.add_zero]
  refine ⟨hlen,?_⟩
  have k : W x+gain (seen x 4) a b c = n+8 := act.2
  have actualHead : (add (seen x 4) 0 a).full = block (high ten (T x)) 0 4 := full
  rw [actualHead] at u
  rcases u with ⟨g,q,r⟩|⟨g,z⟩
  · exact .inl ⟨by omega,q,r⟩
  · unfold seen at z
    rw [DecimalDelay.take _ _ (by decide : 3 ≤ 4),DecimalDelay.take _ _ (by decide : 3 ≤ 4)] at z
    exact .inr ⟨by omega,z⟩

end PellFront
