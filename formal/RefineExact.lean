import RefineFit

namespace DecimalRead.Refinement
open Guard.Budget (ten hiBound qBound)
set_option maxHeartbeats 2200000
variable {x k t d n : Nat} {q : Word}

def free (d : Nat) := refine empty (fun _ => d)

def Clear (x d n : Nat) :=
  ∀ k, k<n → ∀ q h, h<2 → ¬(prune (free d) (read x d) n).mark k q h

theorem valid (x d n : Nat) : Sound (prune (free d) (read x d) n) d (read x d) n :=
  (initial _ _ _).pass_valid rfl (fun _ => Nat.zero_le _) (fun _ => Nat.le_refl _)

theorem all_splits (a : Clear x d n) {y : Nat} (p : 0<y) (eq : read y d = read x d)
    (l : k<n) : O y (k+1) ≠ Ordinary.rev 10 (O y (k+1)) :=
  exclude (valid x d n) a p eq l

/-- The width gain offsets the lost column on a growing step. -/
theorem filled (hx : 0<x) (room : W x + (n-1) ≤ d)
    (l : t<n) (r : reachable (free d) (read x d) t q) :
    Small q d ∧ W (O x t) + (n-1-t) ≤ d ∧ Fits q (O x t) (W (O x t) + (n-1-t)) := by
  induction t generalizing q with
  | zero =>
    rw [reachable] at r
    subst q
    refine ⟨?_,room,?_⟩
    · intro i u
      rw [inside x u]; exact qBound x _
    intro i u
    change i<W x+(n-1-0) at u
    exact inside x (by omega)
  | succ t ih =>
    obtain ⟨p,h,z,b,_,eq⟩ := r
    obtain ⟨s,u,f⟩ := ih (by omega) z
    subst q
    have pos := at_pos hx t
    have g : W (O x (t+1)) = W (O x t) + G (O x t) := gain pos
    have e : G (O x t)<2 := hiBound _ _
    exact ⟨small_next p d h,by omega,
      f.next (r:=W (O x (t+1)) + (n-1-(t+1))) pos s b u (by omega) (by omega)⟩

/-- At sufficient depth, the fixed-width free-carry test is exact over
a finite horizon, despite testing interior bits independently at each step. -/
theorem complete (hx : 0<x) (room : W x + (n-1) ≤ d) :
    Clear x d n ↔ ∀ k, k<n → O x (k+1) ≠ Ordinary.rev 10 (O x (k+1)) := by
  constructor
  · exact fun a k l => all_splits a hx rfl l
  intro clean k l q h b mark
  obtain ⟨s,u,f⟩ := filled hx room l mark.1
  apply clean k l
  apply enough (at_pos hx k) s b mark.2.1 (by omega)
  intro i _ e
  exact f i (by omega)

/-- The starting integer must be the same at all horizons. -/
theorem all_times (hx : 0<x) :
    Coded.Lychrel ten (T x) ↔ ∀ n, Clear x (W x+(n-1)) n := by
  rw [Ordinary.equivalence]
  constructor
  · rintro ⟨_,a⟩ n
    apply (complete hx (Nat.le_refl _)).mpr
    intro k _
    have z := a k
    change O (T x) k ≠ Ordinary.rev 10 (O (T x) k) at z
    rw [along] at z
    exact z
  intro a
  refine ⟨pos hx,fun k => ?_⟩
  change O (T x) k ≠ Ordinary.rev 10 (O (T x) k)
  rw [along]
  exact (complete hx (Nat.le_refl _)).mp (a (k+1)) k (by omega)

end DecimalRead.Refinement
