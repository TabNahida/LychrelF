import DecimalSplits
import PositiveSteps

/-!
Quantitative one-step merging at every sufficiently large scale, for
every positive seed. No hypothesis about eventual palindromes is needed
for the root counts. The implication in the last theorem uses only
avoidance at strictly positive times.
-/
namespace DecimalRoots
variable {x n p k d r t : Nat}
open VanLandingham (append_at)

def Family (x k : Nat) (f : Fin (2^k) → Nat) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
  ∀ i, W (f i) = W x ∧ T (f i) = T x ∧ Root (f i)

theorem many_roots (m : Many x (k+2)) (r : Ready x) : ∃ f, Family x k f := by
  obtain ⟨p,h⟩ := r
  obtain ⟨g,ok,inc⟩ := reserve m p
  let b := fun (v : Fin (2^k)) (i : Nat) => ∃ j, j<k ∧ g j=i ∧ v.val.testBit j = true
  let f := fun v => seed x p (b v)
  have bit (v : Fin (2^k)) (j : Nat) (jk : j < k) :
      H (f v) (g j) = min 9 (Q x (g j)) ↔ v.val.testBit j = true := by
    obtain ⟨a,b0,b1⟩ := ok j jk
    apply (read h (b v) a b0 b1).trans
    constructor
    · rintro ⟨i,ik,e,v⟩
      have eq : i=j := by
        by_cases l : i<j
        · have := inc i j l jk
          omega
        by_cases u : j<i
        · have := inc j i u ik
          omega
        omega
      rwa [eq] at v
    · exact fun y => ⟨j,jk,rfl,y⟩
  refine ⟨f,?_,fun v => roots h (b v)⟩
  intro v w eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases ik : i<k
  · have e := bit v i ik
    rw [eq,bit w i ik] at e
    exact Bool.eq_iff_iff.mpr e.symm
  · have u := Nat.pow_le_pow_right (n:=2) (by decide) (show k ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt u),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt u)]

theorem width_between (x t : Nat) :
    W x ≤ W (O x t) ∧ W (O x t) ≤ W x+t := by
  induction t with
  | zero => change W x ≤ W x ∧ W x ≤ W x+0; omega
  | succ t ih =>
    have h : W (O x t) ≤ W (T (O x t)) ∧ W (T (O x t)) ≤ W (O x t)+1 :=
      Middle.length_step ten _
    rw [succ]; omega

theorem later (p : 0<x) (d : Nat) : ∃ t, d ≤ W (O x t) := by
  have inc (t : Nat) : t < O x t := by
    induction t with
    | zero => exact p
    | succ t ih =>
      have g : O x t < O x (t+1) := (Ordinary.increasing ten p t).2
      omega
  refine ⟨10^d,?_⟩
  have u : O x (10^d) < 10^W (O x (10^d)) := Middle.within ten _
  have l := inc (10^d)
  apply Classical.byContradiction
  intro h
  have := Nat.pow_le_pow_right (n:=10) (i:=W (O x (10^d))) (j:=d) (by decide) (by omega)
  omega

theorem visit (p : 0<x) (start : W x ≤ d) : ∃ t, W (O x t) = d := by
  obtain ⟨t,h⟩ := later p d
  induction t with
  | zero => exact ⟨0, Nat.le_antisymm start h⟩
  | succ t ih =>
    by_cases earlier : d ≤ W (O x t)
    · exact ih earlier
    have := plus _ (ow x t p)
    have := eb (O x t)
    rw [succ] at h
    exact ⟨t+1, by rw [succ]; omega⟩

theorem arrive (p : 0<x) (start : W x < d) :
    ∃ t, W (O x (t+1)) = d ∧ E (O x t) = 1 := by
  obtain ⟨t,h⟩ := later p d
  induction t with
  | zero => change d ≤ W x at h; omega
  | succ t ih =>
    by_cases earlier : d ≤ W (O x t)
    · exact ih earlier
    have := plus _ (ow x t p)
    have := eb (O x t)
    rw [succ] at h
    exact ⟨t,by rw [succ]; omega,by omega⟩

theorem wave (p : 0<n) (wide : 2*span (k+2)+2 ≤ d) (start : W n + span (k+2) ≤ d) :
    ∃ t f, d-span (k+2) ≤ W (O n t) ∧ W (O n t) ≤ d+2 ∧ Family (O n t) k f := by
  have pos : 0 < span (k+2) := by unfold span; omega
  obtain ⟨i,a⟩ := visit (d:=d-span (k+2)) p (by omega)
  have b := ow n i p
  obtain ⟨j,c,e⟩ := arrive (d:=d) b (by omega)
  obtain ⟨s,le,m⟩ := harvest (r:=k+2) b e (by omega) (by omega)
  have lo := (width_between (O n i) s).1
  have hi : W (O (O n i) s) ≤ d := by
    have hit : O (O n i) (s+(j+1-s)) = O (O (O n i) s) (j+1-s) :=
      append_at ten rfl _
    rw [show s+(j+1-s)=j+1 by omega] at hit
    rw [hit] at c
    have := (width_between (O (O n i) s) (j+1-s)).1
    omega
  obtain ⟨u,bound,ms,rs⟩ := prepare (ow _ s b) (by omega) m
  obtain ⟨f,hf⟩ := many_roots ms rs
  have e1 : O n (i+s+u) = O (O n (i+s)) u := append_at ten rfl _
  have e2 : O n (i+s) = O (O n i) s := append_at ten rfl _
  have := width_between (O (O n i) s) u
  refine ⟨i+s+u,f,?_⟩
  rw [e1,e2]
  exact ⟨by omega,by omega,hf⟩

theorem transfer (h : VanLandingham.Lychrel 10 n) (root : Root x)
    (join : T x = T (O n t)) : Coded.Lychrel ten x := by
  apply (VanLandingham.strict_iff ten).mpr
  refine ⟨(VanLandingham.next_iff ten root.1).mpr ?_,Ne.symm root.2.1⟩
  change Coded.Lychrel ten (T x)
  rw [join,← succ]
  refine (Ordinary.equivalence ten _).mpr ⟨ow n _ h.1,?_⟩
  intro u
  have hit : O n (t+1+u) = O (O n (t+1)) u := append_at ten rfl _
  have e := h.2 (t+1+u) (by omega)
  change O n _ ≠ Ordinary.rev 10 (O n _) at e
  rwa [hit] at e

theorem conditional (h : VanLandingham.Lychrel 10 n)
    (wide : 2*span (k+2)+2 ≤ d) (start : W n + span (k+2) ≤ d) :
    ∃ t f, d-span (k+2) ≤ W (O n t) ∧ W (O n t) ≤ d+2 ∧
      Family (O n t) k f ∧ ∀ i, Coded.Lychrel ten (f i) := by
  obtain ⟨t,f,lo,hi,g⟩ := wave h.1 wide start
  exact ⟨t,f,lo,hi,g,fun i => transfer h (g.2 i).2.2 (g.2 i).2.1⟩

#print axioms many_roots
#print axioms wave
#print axioms transfer
#print axioms conditional
end DecimalRoots
