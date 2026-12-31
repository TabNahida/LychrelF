import CrowdTwelfth

/-! The local slope is controlled by the upper neighbour alone.
At the largest admissible scale all births have stopped. -/
namespace DecimalRadii
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 2400000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

variable {K m : Nat} {f : Nat → Nat}

def Below (f : Nat → Nat) (i j : Nat) :=
  (f i)^12*(j-3)^7 ≤ (f j)^12*(i-3)^7

theorem chain (big : 4≤j) (lo : Below f i j) (hi : Below f j k) : Below f i k := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=7) (by omega : 0<j-3))
  calc
    (f i)^12*(k-3)^7*(j-3)^7 = (f i)^12*(j-3)^7*(k-3)^7 := by ac_rfl
    _ ≤ (f j)^12*(i-3)^7*(k-3)^7 := Nat.mul_le_mul_right _ lo
    _ = (f j)^12*(k-3)^7*(i-3)^7 := by ac_rfl
    _ ≤ (f k)^12*(j-3)^7*(i-3)^7 := Nat.mul_le_mul_right _ hi
    _ = (f k)^12*(i-3)^7*(j-3)^7 := by ac_rfl

theorem peak (f : Nat → Nat) (small : 4≤m) :
    ∃ j, 4≤j ∧ j≤m ∧ ∀ i, 4≤i → i≤m → Below f i j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases q : 4≤m
    · obtain ⟨j,l,h,top⟩ := ih q
      by_cases z : Below f j (m+1)
      · refine ⟨m+1,small,by omega,?_⟩
        intro i l₀ h₀
        by_cases edge : i=m+1
        · subst i; exact Nat.le_refl _
        exact chain l (top _ l₀ (by omega)) z
      refine ⟨j,l,by omega,?_⟩
      intro i l₀ h₀
      by_cases edge : i=m+1
      · subst i; unfold Below at z ⊢; omega
      exact top i l₀ (by omega)
    refine ⟨m+1,small,by omega,?_⟩
    intro i l h
    rw [show i=m+1 by omega]
    exact Nat.le_refl _

theorem limit_peak (cert : Gauge v) (p : 0<x) (space : 2*n+2≤W x)
    (g : 2*n≤gains x t) (small : K<n) (defm : K=10+m)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K)
    (h : 4≤j) (b : j≤m) (top : ∀ i, 4≤i → i≤m → Below (Y x n t K) i j) :
    j≤7 := by
  apply Classical.byContradiction
  intro no
  have pos : 0<Y x n t K j := by
    have := Nat.mul_pos (show 0<gains x t by omega) (show 0<K by omega)
    unfold Y
    omega
  have hi : Below (Y x n t K) (j+1) j := by
    by_cases a : j+1≤m
    · exact top _ (by omega) a
    have flat := (raw (x:=x) (n:=n) (t:=t) j K (fun s hs => few s (by omega))).2 (by omega)
    unfold Below
    rw [step_Y,flat,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have a : 10000*Y x n t K (half j) ≤ 6675*Y x n t K j :=
    small_scale (by omega : 0<j-3) (by decide : 0<2)
      (by unfold half; omega : 2*(half j-3)≤1*(j-3)) (by decide)
      (top (half j) (by unfold half; omega) (by unfold half; omega))
  have c : 10000*Y x n t K (delay j) ≤ 6101*Y x n t K j :=
    small_scale (by omega : 0<j-3) (by decide : 0<7)
      (by unfold delay; omega : 7*(delay j-3)≤3*(j-3)) (by decide)
      (top (delay j) (by unfold delay; omega) (by unfold delay; omega))
  unfold Below at hi
  rw [step_Y, show j+1-3=j-3+1 by omega] at hi
  have d := slope (by omega : 0<j-3) hi
  have e := Nat.mul_le_mul_right (C x n t j) (show j-4≤j-3 by omega)
  have y := recurrence cert p space (by omega : 4≤j) (by omega) (by omega) g few
  omega

theorem base_case (low : 4≤j) (high : j≤7) :
    (12+5*j)^12 ≤ 32^12*(j-3)^7 := by
  have a : j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl <;> decide

theorem small_Y (steps : t≤5*gains x t)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K)
    (low : 4≤j) (high : j≤7) :
    (Y x n t K j)^12 ≤ (32*(gains x t*K))^12*(j-3)^7 := by
  have a : F x n t j≤j*(5*(gains x t*K)) := by
    have b := Nat.mul_le_mul_right K steps
    rw [Nat.mul_assoc] at b
    rw [F,←acc_const]
    apply acc_le
    intro i _
    exact Nat.le_trans (raw i K (fun s hs => few s (by omega))).1 b
  have b : Y x n t K j ≤ (12+5*j)*(gains x t*K) := by
    rw [Y,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm j 5] at *
    omega
  calc
    _ ≤ ((12+5*j)*(gains x t*K))^12 := Nat.pow_le_pow_left b 12
    _ = (12+5*j)^12*(gains x t*K)^12 := Nat.mul_pow _ _ _
    _ ≤ (32^12*(j-3)^7)*(gains x t*K)^12 := Nat.mul_le_mul_right _ (base_case low high)
    _ = _ := by rw [Nat.mul_pow 32]; ac_rfl

theorem maximum (cert : Gauge v) (p : 0<x) (space : 2*n+2≤W x)
    (g : 2*n≤gains x t) (steps : t≤5*gains x t) (small : K<n) (defm : K=10+m)
    (big : 4≤m) (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    (Y x n t K m)^12 ≤ (32*(gains x t*K))^12*(m-3)^7 := by
  obtain ⟨j,l,h,top⟩ := peak (Y x n t K) big
  have b := limit_peak cert p space g small defm few l h top
  have a := small_Y steps few l b
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=7) (by omega : 0<j-3))
  apply Nat.le_trans (top m big (by omega))
  rw [Nat.mul_right_comm _ ((m-3)^7)]
  exact Nat.mul_le_mul_right _ a

#print axioms maximum

end DecimalRadii
