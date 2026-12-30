import MarkFeedback
import PositiveSteps

/-! Transfer of finite exclusions to arbitrary decimal orbits.
    The 53 finite checks are explicit hypotheses, not axioms. -/
namespace DecimalMark
open DecimalStrip (factor O ten)
set_option maxHeartbeats 1600000
variable {x k p l r b a m t i n : Nat}

def Cycle (k t : Nat) := DecimalSignal.mode 1 ((k+t)%53)

/-- l and r count the additions before and after a marked addition.
    The matching schedule includes that addition. -/
def Free (p l r : Nat) :=
  ∀ x m k, 0<x → l≤m → (k+m)%53=p →
    Schedule x (m-l) (m+r+1) (Cycle k) → ¬Marked x m

def Clear (b : Nat) :=
  ∀ p, p<53 → ∃ l r, l≤b ∧ r≤b ∧ Free p l r

theorem safe (cert : Clear b) (pos : 0<x) (w : Schedule x a n (Cycle k))
    (past : a+b≤m) (future : m+b<n) : ¬Marked x m := by
  obtain ⟨l,r,u,v,h⟩ := cert _ (Nat.mod_lt (k+m) (by decide : 0<53))
  apply h x m k pos (by omega) rfl
  intro t s e
  exact w t (by omega) (by omega)

theorem defect (h : Free p l r) (pos : 0<x) (u : l≤m)
    (v : (k+m)%53=p) (pal : Marked x m) :
    ∃ i, m-l≤i ∧ i≤m+r ∧ factor (O x i)≠Cycle k i := by
  apply Classical.byContradiction
  intro e
  apply h x m k pos u v _ pal
  intro t d y
  exact Classical.byContradiction (fun z => e ⟨t,d,by omega,z⟩)

theorem shift (x n t : Nat) : O (O x n) t = O x (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change O (O x n) t+Ordinary.rev 10 (O (O x n) t)=O x (n+t)+Ordinary.rev 10 (O x (n+t))
    rw [ih]

/-- A one-sided eventual schedule would already produce examples in
    both conventions. Earlier palindrome visits are allowed. -/
theorem tail (cert : Clear b) (pos : 0<x)
    (w : ∀ t, a≤t → factor (O x t)=Cycle k t) :
    VanLandingham.Lychrel 10 (O x (a+b)) ∧ Coded.Lychrel ten (O x (a+b+1)) := by
  have f : ∀ m, a+b≤m → ¬Marked x m := by
    intro m h
    apply safe cert pos (n:=m+b+1) (k:=k) _ h (by omega)
    exact fun t l _ => w t l
  constructor
  · refine ⟨DecimalStrip.pos pos _,?_⟩
    rintro (_|t) ht
    · omega
    change O (O x (a+b)) (t+1)≠Ordinary.rev 10 (O (O x (a+b)) (t+1))
    rw [shift]
    exact f (a+b+t) (by omega)
  · apply (Ordinary.equivalence ten _).mpr
    refine ⟨DecimalStrip.pos pos _,?_⟩
    intro t
    change O (O x (a+b+1)) t ≠ Ordinary.rev 10 (O (O x (a+b+1)) t)
    rw [shift,show a+b+1+t=a+b+t+1 by omega]
    exact f (a+b+t) (by omega)

/-- A finite check of the initial outputs would transfer the conclusion
    back to the original start. -/
theorem original (cert : Clear b) (pos : 0<x)
    (w : ∀ t, a≤t → factor (O x t)=Cycle k t)
    (early : ∀ m, m<a+b → ¬Marked x m) : VanLandingham.Lychrel 10 x := by
  refine ⟨pos,?_⟩
  rintro (_|t) ht
  · omega
  by_cases h : t<a+b
  · exact early t h
  apply safe cert pos (a:=a) (n:=t+b+1) (m:=t) (k:=k) _ (by omega) (by omega)
  exact fun i l _ => w i l

end DecimalMark
