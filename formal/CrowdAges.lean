import CrowdBlocks

namespace DecimalCrowds
open DecimalRoots
variable {x n s t i a b l : Nat}

theorem laterWidth (x : Nat) (le : s ≤ t) : W (O x s) ≤ W (O x t) := by
  have z : O x (s+(t-s)) = O (O x s) (t-s) := VanLandingham.append_at ten rfl _
  rw [show s+(t-s)=t by omega] at z
  rw [z]
  exact (width_between _ _).1

theorem twice (p : 0<x) (w : 0<W x) (t : Nat) :
    W (O x t) < W (O x (t+1)) ∨ 2*Q (O x t) 0 ≤ Q (O x (t+1)) 0 := by
  have a := ow _ t p
  let y := O x t
  have u : 0<W y := Nat.lt_of_lt_of_le w (width_between x t).1
  change W y < W (T y) ∨ 2*Q y 0 ≤ Q (T y) 0
  rw [plus y a]
  by_cases e : E y=0
  · right
    have hm := hi y 0 u
    change Q y 0 + _ = 10 * E y + H (T y) (0+E y) at hm
    simp only [e, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hm
    have h0 : Middle.lower ten y 0 = 0 := rfl
    have lm := lo y 0
    rw [h0] at lm
    have := wh (T y) 0
    have := wl (T y) 0
    rw [total (T y)]
    omega
  · left; omega

theorem five (p : 0<x) (w : 0<W x) (le : s+5 ≤ t) : W (O x s) < W (O x t) := by
  have h (u : Nat) (su : s ≤ u) (ut : u+1 ≤ t) :
      W (O x s) < W (O x t) ∨ 2*Q (O x u) 0 ≤ Q (O x (u+1)) 0 := by
    have := laterWidth x su
    have := laterWidth x ut
    have := twice p w u
    omega
  have first : 0 < H (O x s) 0 := Middle.leading ten (ow x s p)
  have lo : 0 < Q (O x s) 0 := by rw [total]; omega
  have := h s (by omega) (by omega)
  have m1 := h (s+1) (by omega) (by omega)
  rw [show s+1+1=s+2 by omega] at m1
  have m2 := h (s+2) (by omega) (by omega)
  rw [show s+2+1=s+3 by omega] at m2
  have m3 := h (s+3) (by omega) (by omega)
  rw [show s+3+1=s+4 by omega] at m3
  have m4 := h (s+4) (by omega) (by omega)
  rw [show s+4+1=s+5 by omega] at m4
  have := qb (O x (s+5)) 0
  omega

theorem stepsWidth (p : 0<x) (w : 0<W x) (le : 5*n ≤ t) :
    W x+n ≤ W (O x t) := by
  induction n generalizing t with
  | zero => exact (width_between _ _).1
  | succ n ih =>
    have := ih (t:=5*n) (by omega)
    have := five (s:=5*n) (t:=t) p w (by omega)
    omega

-- If a length l+1 bar ends here, pull back to the most recent birth or
-- to the initial row. Track every extra site forced by width increases.
def Born (x b i l : Nat) :=
  b=0 ∨ ∃ a, i=a+l ∧ Live (O x (b-1)) a (l+1)

theorem history (p : 0<x) (room : i<W x) (ok : Bar (O x t) i l) :
    ∃ b, b≤t ∧ Born x b i l ∧ ∀ s, b≤s → s≤t →
      Bar (O x s) i (l+(W (O x t)-W (O x s))) := by
  induction t generalizing l with
  | zero =>
    refine ⟨0,by omega,Or.inl rfl,fun s _ u => ?_⟩
    rw [show s=0 by omega,Nat.sub_self]; exact ok
  | succ t ih =>
    have w := (width_between x t).1
    have z : W (O x (t+1)) = W (O x t)+E (O x t) := plus _ (ow x t p)
    rcases retreat (ow x t p) (by omega : i<W (O x t)) ok with f|g
    · obtain ⟨b,hb,atb,all⟩ := ih f
      refine ⟨b,by omega,?_,fun s bs st => ?_⟩
      · rcases atb with o|⟨a,ha,la⟩
        · exact Or.inl o
        refine Or.inr ⟨i-l,by omega,fun j hj => ?_⟩
        exact live_at la (by omega) (by omega)
      · by_cases h : s=t+1
        · rw [h,Nat.sub_self]; exact ok
        have u := laterWidth x (show s≤t by omega)
        exact bar_small (all s bs (by omega)) (by omega)
    · refine ⟨t+1,by omega,Or.inr g,fun s bs st => ?_⟩
      rw [show s=t+1 by omega,Nat.sub_self]
      exact ok

-- An exact length can occur at most five times in a stretch.
theorem latest (p : 0<x) (room : i+l<W x) (ok : Edge (O x t) i l) :
    ∃ b, b ≤ t ∧
      (∀ s, b ≤ s → s+5 ≤ t → ¬ Edge (O x s) i l) ∧
      (∀ s, s < b → b ≤ s+(l/2+1) → Cold (O x s) (i-l/2) l) := by
  obtain ⟨b,bt,born,all⟩ := history p (by omega : i<W x) ok.1
  refine ⟨b,bt,?_,?_⟩
  · intro s bs le hs
    have := five p (by omega) le
    exact hs.2 (bar_small (all s bs (by omega)) (by omega))
  · intro s sb near
    rcases born with z|⟨a,j,h⟩
    · omega
    have f : Live (O x (s+(b-1-s))) a (l+1) := by
      rw [show s+(b-1-s)=b-1 by omega]
      exact h
    exact exclusion room (by omega) j f

#print axioms latest
end DecimalCrowds
