import CenterTotals

/-! Numbers of decimal middles realizing a given boundary state.
The four counts need not be disjoint. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000

def bit (s : Cut) (m : Mask) := flag (m s)

def moves (m : Mask) : Bool :=
  !regular m || (
    next_mass (bit .a) m == 10*bit .a m+9*bit .c m &&
    next_mass (bit .b) m == 10*bit .b m+9*bit .d m &&
    next_mass (bit .c) m == 9*bit .b m+9*bit .d m+bit .c m &&
    next_mass (bit .d) m == 9*bit .a m+9*bit .c m+bit .d m)

set_option maxHeartbeats 40000000 in
theorem moves_ok (m : Mask) : moves m=true := by
  have start (a b c d : Bool) : moves (makeMask a b c d)=true := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  have h : m=makeMask (m .a) (m .b) (m .c) (m .d) := by funext s; cases s <;> rfl
  rw [h]
  exact start _ _ _ _

def countAt (n : Nat) (s : Cut) := total n (bit s)

theorem bit_moves (n : Nat) :
    countAt (n+2) .a=10*countAt n .a+9*countAt n .c ∧
    countAt (n+2) .b=10*countAt n .b+9*countAt n .d ∧
    countAt (n+2) .c=9*countAt n .b+9*countAt n .d+countAt n .c ∧
    countAt (n+2) .d=9*countAt n .a+9*countAt n .c+countAt n .d := by
  have h (m : Mask) (ok : regular m=true) := moves_ok m
  simp only [moves,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,beq_iff_eq] at h
  have j (m : Mask) (ok : regular m=true) := (h m ok).resolve_left (by simp [ok])
  unfold countAt
  refine ⟨?_,?_,?_,?_⟩
  · rw [advance n (g:=fun m => 10*bit .a m+9*bit .c m) (fun m ok => (j m ok).1.1.1)]
    unfold total
    rw [plus_eq,times_eq,times_eq]
  · rw [advance n (g:=fun m => 10*bit .b m+9*bit .d m) (fun m ok => (j m ok).1.1.2)]
    unfold total
    rw [plus_eq,times_eq,times_eq]
  · rw [advance n (g:=fun m => 9*bit .b m+9*bit .d m+bit .c m) (fun m ok => (j m ok).1.2)]
    unfold total
    rw [plus_eq,plus_eq,times_eq,times_eq]
  · rw [advance n (g:=fun m => 9*bit .a m+9*bit .c m+bit .d m) (fun m ok => (j m ok).2)]
    unfold total
    rw [plus_eq,plus_eq,times_eq,times_eq]

theorem cut_even (k : Nat) :
    2*countAt (2*k) .a=19^k+1 ∧ 2*countAt (2*k) .b=19^k+1 ∧
    2*countAt (2*k) .c+1=19^k ∧ 2*countAt (2*k) .d+1=19^k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have := bit_moves (2*k)
    rw [Nat.mul_succ,Nat.pow_succ]
    omega

theorem cut_odd (k : Nat) (s : Cut) : countAt (2*k+1) s=5*19^k := by
  induction k generalizing s with
  | zero => cases s <;> decide +kernel
  | succ k ih =>
    have := bit_moves (2*k+1)
    rw [Nat.mul_succ,Nat.pow_succ,show 2*k+2+1=2*k+1+2 by omega]
    simp only [ih] at this
    cases s <;> omega

theorem fixed_cut (n : Nat) (s : Cut) :
    ∃ ws : List W, ws.Nodup ∧ (∀ v, v∈ws ↔ v.length=n ∧ Arrives s v) ∧
      ws.length=countAt n s := by
  refine ⟨(levels n).filter (fun w => state w s), List.Pairwise.filter _ (once n),?_,
    filter_count _ (fun m => m s)⟩
  intro v
  rw [List.mem_filter,listed,state,scan_ok _ v (Nat.le_refl _) s]

#print axioms cut_even
#print axioms fixed_cut
end DecimalObstruction
