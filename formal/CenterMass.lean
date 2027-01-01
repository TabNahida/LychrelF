import CenterScreen

/-! Single positions and pairs in the mask transform linearly under
the sum over all one hundred enclosing digit pairs. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

def flag (b : Bool) : Nat := if b then 1 else 0

def degree (m : Mask) := flag (m .a)+flag (m .b)+flag (m .c)+flag (m .d)
def diag (m : Mask) := flag (m .a && m .b)
def row (m : Mask) := flag (m .a && m .d)+flag (m .b && m .c)
def col (m : Mask) := flag (m .a && m .c)+flag (m .b && m .d)
def regular (m : Mask) := decide (degree m≤2) && !(m .c && m .d)
def used (m : Mask) := flag (live m)

def pairs : List (D × D) :=
  (List.finRange 10).flatMap fun a => (List.finRange 10).map (fun b => (a,b))

theorem pairs_all (p : D × D) : p ∈ pairs := by
  obtain ⟨a,c⟩ := p
  simp [pairs]

theorem pairs_once : pairs.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.Pairwise.map _ (fun _ _ ne e => ne (Prod.mk.inj e).2) (List.nodup_finRange _)
  · refine List.Pairwise.imp ?_ (List.nodup_finRange _)
    intro a b ne x h y g eq
    obtain ⟨u,_,hu⟩ := List.mem_map.mp h
    obtain ⟨v,_,hv⟩ := List.mem_map.mp g
    exact ne (Prod.mk.inj (hu.trans (eq.trans hv.symm))).1

def send (m : Mask) (p : D × D) := extend m p.1.val p.2.val

def next_mass (f : Mask → Nat) (m : Mask) := (pairs.map (fun p => f (send m p))).sum

def rule (m : Mask) : Bool :=
  !regular m || (
    degree m == used m + diag m + row m + col m &&
    next_mass degree m == 19*degree m &&
    next_mass diag m == 10*diag m &&
    next_mass col m == 18*row m &&
    next_mass row m == 9*col m &&
    pairs.all (fun p => regular (send m p)))

def makeMask (a b c d : Bool) : Mask
  | .a => a
  | .b => b
  | .c => c
  | .d => d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem local_rule (m : Mask) : rule m=true := by
  have start (a b c d : Bool) : rule (makeMask a b c d)=true := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  have h : m = makeMask (m .a) (m .b) (m .c) (m .d) := by
    funext s
    cases s <;> rfl
  rw [h]
  exact start _ _ _ _

theorem update {m : Mask} (ok : regular m=true) :
    degree m = used m + diag m + row m + col m ∧
    next_mass degree m = 19*degree m ∧ next_mass diag m = 10*diag m ∧
    next_mass col m = 18*row m ∧ next_mass row m = 9*col m ∧
    ∀ p, regular (send m p)=true := by
  have h := local_rule m
  simpa only [rule,ok,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    beq_iff_eq,List.all_eq_true,pairs_all,true_implies,and_assoc] using h

#print axioms update
end DecimalObstruction
