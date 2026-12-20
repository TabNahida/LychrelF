import EarlyWide

/-! Exact ninth-visit records for both counting conventions. -/
namespace FourPhase.Early
open Orbit

def Ninth (n : Nat) := hit n = 1 ∧ Wide (x n)
def OnTime (n : Nat) := Four n ∧ Clean (n4 n) ∧ Four (n8 n)
variable {n : Nat}

theorem schedule {t : Nat} (h : 11 ≤ t) (g : hit n = 1)
    (a : Follows n 1 t) : OnTime n := by
  exact ⟨⟨g,a 0 (by omega),a 1 (by omega),a 2 (by omega)⟩,a 4 (by omega),
         ⟨(a 7 (by omega)).1,a 8 (by omega),a 9 (by omega),a 10 (by omega)⟩⟩

theorem read_words (p : 0 < n) (h : OnTime n) : Ninth n :=
  ⟨h.1.1,necessary p h.1 h.2.1 (at_four (n:=n8 n) (pos_step p 8) h.2.2).1⟩

theorem form (p : 0 < n) (d : Ninth n) :
    OnTime n ∧ x (n8 n) = quad (x n) := by
  have g := four_of_bits p d.1 (simple_wide d.2).1
  have b := exact_nine p g d.2
  exact ⟨⟨g,b.1,b.2.1⟩,b.2.2⟩

theorem up {i j : Nat} (a : j ≤ visits n i) : j ≤ visits n (i+1) := by
  unfold visits at *
  rw [hits]; omega

theorem yes {i j : Nat} (a : j ≤ visits n i) (m : hit (term n (i+1)) = 1) :
    j+1 ≤ visits n (i+1) := by
  unfold visits at *
  rw [hits]
  unfold term at m
  omega

theorem enough (a : OnTime n) : 9 ≤ visits n 11 := by
  have p : 1 ≤ visits n 0 := by rw [visits,a.1.1,hits]; exact Nat.le_refl _
  have b := yes p a.1.2.1.1
  have c := yes b a.1.2.2.1.1
  have d := yes c a.1.2.2.2.1
  have e := yes (up d) a.2.1.1
  have f := yes (up (up e)) a.2.2.1
  have g := yes f a.2.2.2.1.1
  have h := yes g a.2.2.2.2.1.1
  exact yes h a.2.2.2.2.2.1

theorem first_nine (p : 0 < n) :
    (9 ≤ visits n 11 ↔ Ninth n) ∧ (9 ≤ hits n 12 ↔ Ninth (next n)) := by
  have r : ∀ m, 0 < m → (9 ≤ visits m 11 ↔ Ninth m) := by
    intro m u
    constructor
    · intro b
      have a := inclusive u (show Day 0 11 9 by unfold Day; decide) b
      exact read_words u (schedule (Nat.le_refl 11) a.1 a.2.2)
    · intro b
      exact enough (form u b).1
  exact ⟨r n p,by rw [← passed (n:=n) 11]; exact r _ (later p)⟩

theorem no_pair {f : Seq} (w : Wide f) (j : Nat) (s : f j = 1) :
    f (j+1)=0 ∧ f (j+2)=0 ∧ f (j+3)=0 := by
  have v := local_wide w (j+3)
  simp only [delay] at v
  omega

theorem wide_iff (f : Seq) :
    Wide f ↔ Bits f ∧ (∀ j, f j=1 → f (j+1)=0 ∧ f (j+2)=0 ∧ f (j+3)=0) := by
  refine ⟨fun w => ⟨(simple_wide w).1,no_pair w⟩,?_⟩
  rintro ⟨u,z⟩ j
  cases j with
  | zero => exact u 0
  | succ j =>
    cases j with
    | zero =>
      have := u 1; have := u 0; have := z 0
      simp [quad,tri,delay] at *; omega
    | succ j =>
      cases j with
      | zero =>
        have := u 2; have := u 1; have := u 0; have := z 0; have := z 1
        simp [quad,tri,delay] at *; omega
      | succ j =>
        have := u j; have := u (j+1); have := u (j+2); have := u (j+3)
        have := z j; have := z (j+1); have := z (j+2)
        simp [quad,tri,delay,Nat.add_assoc] at *; omega

#print axioms FourPhase.Early.schedule
#print axioms FourPhase.Early.form
#print axioms FourPhase.Early.first_nine
#print axioms FourPhase.Early.wide_iff
end FourPhase.Early
