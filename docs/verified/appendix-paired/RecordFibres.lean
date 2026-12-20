import RecordLanguage
import RecordCuts

/-!
Realize every selected row and every test column at the same lengths.
The word on either side lists grouped bits. For a split pair the two
individual digits are supplied separately. Failed pair constraints
contribute zero. The optional single centre digit must be fixed to 0.
-/
namespace RecordRank

def join (a : Nat) (x y : Bool) : Option (List Bool) :=
  if a=0 then some []
  else if a=1 then (if x == y then some [x] else none)
  else if x && y then none else some [x || y]

def slice (a : Nat) (odd : Bool) (u : List Bool) (x y : Bool) (v : List Bool) : Bool :=
  match join a x y with
  | none => false
  | some w => finish odd (seen (u ++ w ++ v))

theorem block_rule (a : Nat) (odd : Bool) (u : List Bool) (x y : Bool) (v : List Bool) :
    slice a odd u x y v = true ↔
      ∃ w, join a x y = some w ∧ Half odd (u ++ w ++ v) := by
  unfold slice
  cases join a x y <;> simp [← placement,accepts]

theorem continue_word {u : List Bool} (h : u ≠ []) (v : List Bool) :
    seen (u ++ v) = run (seen u) v := by
  cases u with
  | nil => contradiction
  | cons a u =>
    cases a
    · exact (dead v).symm
    · exact append 22 u v

theorem reduction (a : Nat) (odd : Bool) {u : List Bool} {r : Nat}
    (h : u ≠ []) (e : seen u = r%26) (y : Bool) (v : List Bool) :
    slice a odd u (decide (26 ≤ r)) y v = finish odd (run (next a r y) v) := by
  by_cases e0 : a=0
  · simp [slice,join,next,e0,continue_word h,e]
  by_cases e1 : a=1 <;> cases y <;> cases hr : decide (26 ≤ r) <;>
    simp [slice,join,next,e0,e1,hr,List.append_assoc,continue_word h,e,run,dead] <;>
    cases odd <;> rfl

def probes (a l k : Nat) (odd : Bool) (r j : Nat) :=
  if j < rows a then
    slice a odd (left (r%26) l) (decide (26 ≤ r)) (decide (26 ≤ j)) (probe (j%26) ++ pad k)
  else false

theorem lengths (r j l k : Nat) :
    (left (r%26) l).length = 52+l ∧ (probe (j%26) ++ pad k).length = 36+k := by
  exact ⟨(reachable (Nat.mod_lt r (by decide)) l).1,
    (response (Nat.mod_lt j (by decide)) (Nat.le_refl 26) k false).1⟩

theorem evaluated (a l k : Nat) (odd : Bool) : probes a l k odd = liftEntry a k odd := by
  funext r j
  unfold probes liftEntry
  split
  · have h := reachable (Nat.mod_lt r (by decide : 0 < 26)) l
    have ne : left (r%26) l ≠ [] := by
      intro e
      rw [e] at h
      have g := h.1
      simp at g
      omega
    exact reduction a odd ne h.2 _ _
  · rfl

theorem at_cut {a : Nat} (ha : a < 3) (l k : Nat) (odd : Bool)
    {K : Type u} {z : K} {add : K → K → K}
    (unit : ∀ b, add z b = b) (cancel : ∀ b d, add b d = d → b = z)
    (c : Nat → K) (h : ∀ j, dot z add c (probes a l k odd) j (pivots a) = z) :
    (pivots a).length = bound a ∧ ((pivots a).map Prod.fst).Nodup ∧
    ∀ p ∈ pivots a, c p.1 = z := by
  rw [evaluated] at h
  exact ⟨(count ha).1,(count ha).2.2,basis ha k odd unit cancel c h⟩

#print axioms RecordRank.block_rule
#print axioms RecordRank.reduction
#print axioms RecordRank.lengths
#print axioms RecordRank.evaluated
#print axioms RecordRank.at_cut
end RecordRank
