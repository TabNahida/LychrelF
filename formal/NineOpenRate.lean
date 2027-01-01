import NineOpen

/-! Reuse the finite graph and its lower vector with a different
terminal condition. The first lower estimate can be supplied at any
level up to the last entry of a node. -/
namespace Nine.Open
open PellMiddle
open PellCut (sums)
open PellRows (face)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {R : Node → Prop} {x : Node} {n r c d k j : Nat} {es : Edges}

private theorem cost (q : Nat) (h : q < 19) : splits q = wt q := by
  have z : ∀ i ∈ List.range 19, splits i = wt i := by decide +kernel
  exact z q (List.mem_range.mpr h)

private theorem suffix (v : good x k es = true) (n r : Nat) :
    score (total r n) es ≤
      tally (2*(n+1)+r) (fun w => k ≤ sums w 0 ∧ accepts (n+1) x w) := by
  induction es generalizing k with
  | nil => exact Nat.zero_le _
  | cons a es ih =>
    obtain ⟨q,y⟩ := a
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at v
    let P := face [q] (accepts n y)
    let Q := fun w => q+1 ≤ sums w 0 ∧ accepts (n+1) x w
    let L := 2*(n+1)+r
    have e : tally L P = wt q*total r n y := by
      have h := PellRows.count (2*n+r) [q] (accepts n y)
      simp only [List.length_cons,List.length_nil,PellRows.prod,Nat.mul_one,cost q v.1.1.2] at h
      rw [show L=2*n+r+2 by unfold L; omega]; exact h
    have d (w : W) (_ : w.length=L) (h : P w) (f : Q w) : False := by
      have a := f.1
      rw [h.1] at a
      omega
    rw [score,← e]
    apply Nat.le_trans (Nat.add_le_add_left (ih v.2) _)
    rw [← PellCount.split L P Q d]
    apply PellLengths.mono
    intro w len h
    rcases h with a|a
    · exact ⟨by rw [a.1]; exact v.1.1.1,move v.1.2 (by unfold L at len; omega) a⟩
    · exact ⟨Nat.le_trans v.1.1.1 (Nat.le_trans (by omega) a.1),a.2⟩

theorem step {f : Node → Nat} (v : good x 0 es = true) (a : along R es)
    (u : ∀ y, R y → c*f y ≤ total r n y) :
    c*score f es ≤ total r (n+1) x := by
  apply Nat.le_trans _ (Nat.le_trans (suffix v n r) (PellLengths.mono (fun _ _ h => h.2)))
  clear v
  induction es with
  | nil => simp [score]
  | cons h es ih =>
    obtain ⟨q,y⟩ := h
    rw [score,score,Nat.mul_add,Nat.mul_left_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (u y a.1)) (ih a.2)

private theorem rank (v : seedTest x es d=true) (j : Nat) (h : j < d) :
    entry (j+1) x ≤ score (entry j) es := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [seedTest,Bool.and_eq_true,decide_eq_true_eq] at v
    by_cases e : j=d
    · exact e.symm ▸ v.1
    · exact ih v.2 (by omega)

theorem transfer (h : ∀ y, R y → Closed 0 d 17 1 R y)
    (le : j ≤ d) (start : ∀ y, R y → c*entry j y ≤ total r j y) (n : Nat) :
    ∀ y, R y → c*(17^n*entry d y) ≤ total r (d+n) y := by
  have finite (m : Nat) (b : j+m ≤ d) : ∀ y, R y → c*entry (j+m) y ≤ total r (j+m) y := by
    induction m with
    | zero => exact start
    | succ m ih =>
      intro y hy
      obtain ⟨_,es,a,v⟩ := h y hy
      simp only [verify,Bool.and_eq_true] at v
      rw [← Nat.add_assoc] at b ⊢
      exact Nat.le_trans (Nat.mul_le_mul_left c (rank v.1.2 (j+m) b))
        (step v.1.1 a (ih (by omega)))
  induction n with
  | zero =>
    have f := finite (d-j) (by omega)
    rw [Nat.add_sub_of_le le] at f
    simpa using f
  | succ n ih =>
    intro y hy
    obtain ⟨_,es,a,v⟩ := h y hy
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,Nat.one_mul] at v
    have u (i : Node) (e : R i) : c*17^n * entry d i ≤ total r (d+n) i := by
      rw [Nat.mul_assoc]
      exact ih i e
    rw [← Nat.add_assoc,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc c]
    rw [Nat.mul_assoc (c*17^n)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ v.2) (step v.1.1 a u)

end Nine.Open
