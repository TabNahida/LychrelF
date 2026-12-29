import CrowdFees

/-!
Pull each surviving window back at its own right endpoint. For the
extra area of the first window we also pull back the start of the run.
-/
namespace DecimalCrowds
open DecimalRoots
open scoped Classical
variable {x i j l n t : Nat}

theorem union_bound {p q r : Nat → Prop} (h : ∀ i, i<n → p i → q i ∨ r i) :
    tally n p ≤ tally n q + tally n r := by
  unfold tally
  rw [← acc_add]
  apply acc_le
  intro i hi
  by_cases a : p i
  · rw [yes a]
    rcases h i hi a with b|b
    · rw [yes b]; omega
    · rw [yes b]; omega
  rw [no a]
  omega

def window (x l i : Nat) := Bar x i l

theorem windows (p : 0 < x) (w : n ≤ W x) (l : Nat) :
    tally n (window (T x) l) + E x * tally n (tip x l) ≤
      tally n (window x l) + tally n (Fresh x l) := by
  have g : tally n (window (T x) l) ≤ tally n (window x (l+E x)) + tally n (Fresh x l) := by
    apply union_bound
    intro i hi a
    rcases retreat p (by omega : i < W x) a with b|⟨d,s,h⟩
    · exact Or.inl b
    right
    exact ⟨a,by rwa [show i-l=d by omega]⟩
  rcases (show E x=0 ∨ E x=1 by have := eb x; omega) with e|e
  · simpa only [e,Nat.zero_mul,Nat.add_zero] using g
  have s : tally n (window x (l+1)) + tally n (tip x l) ≤ tally n (window x l) := by
    apply tally_add
    intro i
    by_cases b : window x (l+1) i
    · have a : ¬ tip x l i := fun u => u.2 b
      rw [no a,Nat.add_zero]
      exact mark_le fun h => bar_small h (by omega)
    rw [no b,Nat.zero_add]
    exact mark_le And.left
  rw [e] at g ⊢
  omega

noncomputable def prior (x l i : Nat) :=
  if Bar x i (l+1) ∧ E x=0 then i-1 else i

theorem inherits (p : 0<x) (w : i < W x) (pos : 0 < l)
    (e : tip (T x) l i) (noInit : ¬ Initial x l i) :
    tip x (l+E x) (prior x l i) := by
  have old : Bar x i (l+E x) := by
    rcases retreat p w e.1 with b|⟨a,z,d⟩
    · exact b
    exact False.elim (noInit ⟨⟨e.1,by rwa [show i-l=a by omega]⟩,e⟩)
  have short : ¬ Bar x i (l+2) := by
    rintro ⟨a,z,d⟩
    have f := erosion (l:=l) (show a+l+3 ≤ W x by omega) d
    exact left_gap e ⟨a+1,rfl,f⟩ (by omega) (by omega)
  unfold prior
  split
  next h =>
    rw [h.2,Nat.add_zero]
    simpa only [show l+1-l=1 by omega] using (previous (k:=l) (l:=l+1) (i:=i) (x:=x) ⟨h.1,short⟩ (by omega)).2.1
  next h =>
    refine ⟨old,?_⟩
    intro a
    have := eb x
    by_cases z : E x=0
    · rw [z] at a
      exact h ⟨a,z⟩
    rw [show l+E x+1=l+2 by omega] at a
    exact short a

theorem starts (p : 0 < x) (w : n ≤ W x) (pos : 0 < l) :
    tally n (tip (T x) l) ≤ tally n (tip x (l+E x)) + tally n (Initial x l) := by
  let old := fun i => tip (T x) l i ∧ ¬ Initial x l i
  have a : tally n (tip (T x) l) ≤ tally n old + tally n (Initial x l) := by
    apply union_bound
    intro i _ e
    by_cases b : Initial x l i
    · exact Or.inr b
    exact Or.inl ⟨e,b⟩
  apply Nat.le_trans a
  apply Nat.add_le_add_right
  apply inject (prior x l)
  · intro i hi h
    exact ⟨by unfold prior; split <;> omega,inherits p (by omega) pos h.1 h.2⟩
  intro i hi b j hj c eq
  have u (k) : prior x l k ≤ k ∧ k ≤ prior x l k+1 := by unfold prior; split <;> omega
  have := u i
  have := u j
  by_cases f : i<j
  · exact False.elim (left_gap c.1 b.1.1 f (by omega))
  by_cases g : j<i
  · exact False.elim (left_gap b.1 c.1.1 g (by omega))
  omega

theorem inventory (p : 0<x) (w : n ≤ W x) (l t : Nat) :
    sheet x n t l tip ≤ n + totalAt x n t l Fresh := by
  suffices h : tally n (window (O x t) l) + sheet x n t l tip ≤ n + totalAt x n t l Fresh by
    omega
  induction t with
  | zero => simpa only [sheet,sample,totalAt,area,acc_zero,Nat.add_zero] using (limit n (window (O x 0) l))
  | succ t ih =>
    have b := windows (ow x t p) (Nat.le_trans w (width_between x t).1) l
    unfold sheet totalAt area at *
    dsimp only at ih
    simp only [sample_next,acc_next,succ]
    omega

theorem starts_total (p : 0<x) (w : n ≤ W x) (pos : 0<l) (t : Nat) :
    sheet x n t l tip ≤ sheet x n t (l+1) tip + tally n (tip x l) + totalAt x n t l Initial := by
  suffices h : tally n (tip (O x t) l) + sheet x n t l tip ≤
      sheet x n t (l+1) tip + tally n (tip x l) + totalAt x n t l Initial by omega
  induction t with
  | zero =>
    rw [show O x 0=x from rfl]
    simp only [sheet,sample,totalAt,area,acc_zero,Nat.add_zero,Nat.zero_add,Nat.le_refl]
  | succ t ih =>
    have b := starts (ow x t p) (Nat.le_trans w (width_between x t).1) pos
    unfold sheet totalAt area at *
    dsimp only at ih
    rw [sample_next,sample_next,acc_next,succ]
    rcases (show E (O x t)=0 ∨ E (O x t)=1 by have := eb (O x t); omega) with e|e <;>
      simp only [e,Nat.add_zero,Nat.one_mul,Nat.zero_mul] at b ⊢ <;> omega

#print axioms starts_total
end DecimalCrowds
