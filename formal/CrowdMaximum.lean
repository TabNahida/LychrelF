import CrowdFifth

/-! Maximum principle for the cumulative number of births. The last
possible scale has zero slope on its right, so the same local test
applies up to that endpoint. -/
namespace DecimalRenewal
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
set_option maxHeartbeats 2000000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

variable {K m : Nat} {f : Nat → Nat}

def Below (f : Nat → Nat) (i j : Nat) :=
  (f i)^5*(j-3)^3 ≤ (f j)^5*(i-3)^3

theorem chain (big : 4≤j) (lo : Below f i j) (hi : Below f j k) : Below f i k := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) (by omega : 0<j-3))
  calc
    (f i)^5*(k-3)^3*(j-3)^3 = (f i)^5*(j-3)^3*(k-3)^3 := by ac_rfl
    _ ≤ (f j)^5*(i-3)^3*(k-3)^3 := Nat.mul_le_mul_right _ lo
    _ = (f j)^5*(k-3)^3*(i-3)^3 := by ac_rfl
    _ ≤ (f k)^5*(j-3)^3*(i-3)^3 := Nat.mul_le_mul_right _ hi
    _ = (f k)^5*(i-3)^3*(j-3)^3 := by ac_rfl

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
    (g : 2*n≤gains x t) (small : K≤n) (defm : K=10+m)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K)
    (h : 4≤j) (b : j≤m) (top : ∀ i, 4≤i → i≤m → Below (Y x n t K) i j) :
    j≤8 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,hd⟩ : ∃ d, j=d+9 := ⟨j-9,by omega⟩
  subst j
  have lo := top (d+8) (by omega) (by omega)
  have hi : Below (Y x n t K) (d+10) (d+9) := by
    by_cases a : d+10≤m
    · exact top _ (by omega) a
    have flat := (raw (x:=x) (n:=n) (t:=t) (d+9) K (fun s hs => few s (by omega))).2 (by omega)
    unfold Below
    rw [show d+10=d+9+1 by omega,step_Y,flat,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have z : 1000*Y x n t K (delay (d+8)) ≤ 602*Y x n t K (d+9) := by
    have z := top (delay (d+8)) (by unfold delay; omega) (by unfold delay; omega)
    exact last_scale (by omega) (by unfold delay; omega) z
  have pos : 0<Y x n t K (d+9) := by
    have := Nat.mul_pos (show 0<gains x t by omega) (show 0<K by omega)
    unfold Y
    omega
  unfold Below at lo hi
  rw [show d+9-3=d+6 by omega,show d+8-3=d+5 by omega] at lo
  rw [show d+9-3=d+6 by omega,show d+10-3=d+7 by omega] at hi
  exact no_peak pos lo hi z (step_Y K (d+8) x n t).symm (step_Y K (d+9) x n t).symm
    (difference p (by omega) t (d+8)) (recurrence cert p space (by omega) (by omega) g few)

theorem base_case (low : 4≤j) (high : j≤8) :
    (12+5*j)^5 ≤ 32^5*(j-3)^3 := by
  have a : j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl <;> decide

theorem small_Y (steps : t≤5*gains x t)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K)
    (low : 4≤j) (high : j≤8) :
    (Y x n t K j)^5 ≤ (32*(gains x t*K))^5*(j-3)^3 := by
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
    _ ≤ ((12+5*j)*(gains x t*K))^5 := Nat.pow_le_pow_left b 5
    _ = (12+5*j)^5*(gains x t*K)^5 := Nat.mul_pow _ _ _
    _ ≤ (32^5*(j-3)^3)*(gains x t*K)^5 := Nat.mul_le_mul_right _ (base_case low high)
    _ = _ := by rw [Nat.mul_pow 32]; ac_rfl

theorem maximum (cert : Gauge v) (p : 0<x) (space : 2*n+2≤W x)
    (g : 2*n≤gains x t) (steps : t≤5*gains x t) (small : K≤n) (defm : K=10+m)
    (big : 4≤m) (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    (Y x n t K m)^5 ≤ (32*(gains x t*K))^5*(m-3)^3 := by
  obtain ⟨j,l,h,top⟩ := peak (Y x n t K) big
  have b := limit_peak cert p space g small defm few l h top
  have a := small_Y steps few l b
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) (by omega : 0<j-3))
  apply Nat.le_trans (top m big (by omega))
  rw [Nat.mul_right_comm _ ((m-3)^3)]
  exact Nat.mul_le_mul_right _ a

#print axioms maximum

end DecimalRenewal
