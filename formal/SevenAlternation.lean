import SevenStripData

/-!
In the alternating case a stable cut forces the next outer cut to
agree, losing at most seven transitions on the left and four on the
right. No cycle or recurrence hypothesis is used.
-/
namespace Seven.Frame
open Seven.Strip

variable (r : Frame)

theorem transfer (z : r.Alternating) {j s : Nat}
    (d : j < r.W) (pos : 0 < s) (fit : s+12 ≤ r.N)
    (stable : ∀ t, t < 12 → r.cut (s+t) (j+1) = r.fixed (s+t)) :
    r.cut (s+7) j = r.fixed (s+7) := by
  apply Classical.byContradiction
  intro miss
  let a := fun k t => r.cut (s+t) k
  let m := fun t => decide (a j t ≠ a (j+1) t)
  have init : Path Strip.first 12 (a j) m := by
    refine ⟨fun t => 13*r.start (s+t)+r.q (s+t) j,?_⟩
    intro t ht
    have start := r.at_root (s+t) z (by omega) (by omega)
    rw [←stable t ht] at start
    have edge := r.lift (s+t) (first:=true) (by omega) d start
    simp only [← Nat.add_assoc s t 1]
    unfold Strip.first
    split
    next h =>
      refine List.mem_filter.mpr ⟨edge,?_⟩
      have hne : a j t ≠ a (j+1) t := by
        unfold a
        rw [stable t ht,h]
        exact miss
      exact decide_eq_true hne
    next => exact edge
  apply impossible (a:=a) tables init verify
  · intro t ht
    exact r.outside (s+t) (by omega)
  · intro es h n hd hn path
    obtain ⟨id,member⟩ := path
    refine ⟨fun t => 13*id t + r.q (s+t) h,?_⟩
    intro t ht
    simp only [← Nat.add_assoc s t 1]
    exact r.lift (s+t) (first:=false) (by omega) (by omega) (member t ht)

theorem reach (z : r.Alternating) (j t : Nat)
    (lo : 7*(r.W-j) < t) (hi : t+4*(r.W-j) < r.N) (atMost : j ≤ r.W) :
    r.cut t j = r.fixed t := by
  by_cases eq : j = r.W
  · subst j; exact r.bottom t (by omega) (by omega)
  have step := r.transfer z (j:=j) (s:=t-7) (by omega) (by omega) (by omega)
  rw [show t-7+7 = t by omega] at step
  apply step
  intro u hu
  exact reach z (j+1) (t-7+u) (by omega) (by omega) (by omega)
termination_by r.W-j
decreasing_by omega

theorem alternating_bound (z : r.Alternating) : r.N ≤ 11*r.W+2 := by
  apply Classical.byContradiction
  intro large
  let t := 7*r.W+1
  have clear (i : Nat) (a : t ≤ i) (b : i ≤ t+1) : r.phase i = 0 := by
    have := congrArg Label.c (r.reach z 0 i (by unfold t at *; omega)
      (by unfold t at *; omega) (by omega))
    simp only [cut,fixed] at this
    exact this.symm.trans (r.first i (by unfold t at *; omega)).1
  have := (r.flip t z (by unfold t; omega) (by unfold t; omega)).1
  have := clear t (by omega) (by omega)
  have := clear (t+1) (by omega) (by omega)
  omega

end Seven.Frame
