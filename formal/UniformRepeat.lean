import UniformRails

/-! Aligned bits recover the actual earlier time period. -/
namespace Cadence.Uniform
set_option maxHeartbeats 4400000
variable {a g d j l t q n : Nat} {m : Int} {F : Flow a g d m}

theorem regain {z : Nat → Int} (cyc : Cyclic g z) (pg : 0<g)
    (step : ∀ i, z i<z (i+t) → z (i+1)<z (i+1+t)) (i : Nat) : z (i+t) ≤ z i := by
  apply Int.le_of_not_gt
  intro h
  apply cyc.compare pg i t
  intro k
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc]; exact step _ ih

namespace Rail
variable (v : Rail F)

theorem simple (dep : j<d) (nz : ∀ i, ¬ m ∣ F.x (j+1) i) (i : Nat) :
    (a:Int)*F.x (j+1) i = F.x (j+1) (i+1) - a*F.x j i +
      m*(2*v.R j i+v.f j (i+1)) := by
  have k := v.change j i dep
  have ⟨u,w⟩ := v.aligned dep nz i
  rw [u,w] at k
  grind

theorem narrow (dep : j<d) (nz : ∀ i, ¬ m ∣ F.x (j+1) i)
    (prior : v.Repeats j t) : F.Spread (j+1) t := by
  intro r u w
  have c : Cyclic g (F.x (j+1)) := fun i => F.cyclic _ i dep
  obtain ⟨i,hi⟩ := (c.diff (t*u) (t*w)).high F.groups
  have lim := hi (i+1)
  have link := Int.mul_le_mul_of_nonneg_left (hi r)
    (show 0≤(a:Int)-1 by have := F.large; omega)
  apply Int.le_trans link
  have hp (k : Nat) :
      (a:Int)*F.x (j+1) (i+t*k) = F.x (j+1) (i+1+t*k) - a*F.x j i +
        m*(2*v.R j i+v.f j (i+t*k+1)) := by
    rw [v.simple dep nz,prior.r.roll,prior.x.roll,Nat.add_right_comm]
  have f1 := (v.grows j (i+t*u+1) dep).2
  have f0 := (v.grows j (i+t*w+1) dep).1
  have edge := Int.mul_le_mul_of_nonneg_left
    (show v.f j (i+t*u+1)-v.f j (i+t*w+1) ≤ 1 by omega) (Int.le_of_lt F.pos)
  rw [Int.mul_one] at edge
  rw [Int.sub_mul,Int.one_mul,Int.mul_sub,hp u,hp w]
  simp only [Int.mul_sub,Int.mul_add] at edge ⊢
  omega

theorem recoverX (dep : j<d) (nz : ∀ i, ¬ m ∣ F.x (j+1) i)
    (prior : v.Repeats j t) (turn : F.Turn (j+1) t) : Cyclic t (F.x (j+1)) := by
  intro i
  have w := v.narrow dep nz prior
  have u := w i 1 0
  have r := w i 0 1
  simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero] at u r
  obtain ⟨k,hk⟩ := turn _ i (Nat.le_refl _)
  have pos := F.pos
  have ap := F.large
  by_cases zero : k=0
  · rw [zero,Int.mul_zero] at hk
    omega
  have enough := Int.mul_le_mul_of_nonneg_right
    (show (2:Int)≤(a:Int)-1 by omega) (Int.le_of_lt F.pos)
  by_cases hp : 0<k
  · rw [hk] at u
    have low := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (Int.le_of_lt F.pos)
    rw [Int.mul_one] at low
    have := Int.mul_le_mul_of_nonneg_left low (show 0≤(a:Int)-1 by omega)
    omega
  · have low := Int.mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (Int.le_of_lt F.pos)
    have eq : m ≤ F.x (j+1) i-F.x (j+1) (i+t) := by rw [Int.mul_neg,Int.mul_one] at low; omega
    have := Int.mul_le_mul_of_nonneg_left eq (show 0≤(a:Int)-1 by omega)
    omega

theorem recoverF (dep : j<d) (nz : ∀ i, ¬ m ∣ F.x (j+1) i)
    (prior : v.Repeats j t) (rep : Cyclic t (F.x (j+1))) : Cyclic t (v.f j) := by
  have succ (i : Nat) : v.f j (i+1+t)=v.f j (i+1) := by
    have h := v.simple dep nz (i+t)
    rw [rep i,prior.x i,prior.r i,Nat.add_right_comm i t 1,rep (i+1)] at h
    have w := v.simple dep nz i
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt F.pos)
    simp only [Int.mul_add] at h w
    omega
  intro i
  by_cases z : i=0
  · subst i
    have pg := F.groups
    have y := succ (g-1)
    rw [Nat.sub_add_cancel pg,Nat.add_comm g t,(v.outer j dep).1 t] at y
    rw [Nat.zero_add,y]
    simpa using (v.outer j dep).1 0
  · simpa [Nat.sub_add_cancel (show 1≤i by omega)] using succ (i-1)

theorem recoverZ (dep : j<d) (nz : ∀ i, ¬ m ∣ F.x (j+1) i)
    (prior : v.Repeats j t) (rep : Cyclic t (v.f j)) :
    Cyclic t (v.z (j+1)) ∧ Cyclic t (v.R (j+1)) := by
  have single (i : Nat) :
      v.z (j+1) (i+1+t)-v.z (j+1) (i+1) =
        a*(v.z (j+1) (i+t)-v.z (j+1) i)+v.R (j+1) (i+t)-v.R (j+1) i := by
    have w := v.offset j (i+t) dep
    have y := v.offset j i dep
    rw [(v.aligned dep nz _).1,(v.aligned dep nz _).2,prior.z i,prior.e i,prior.c i,prior.r i,
       rep i,Nat.add_right_comm i t 1,rep (i+1)] at w
    rw [(v.aligned dep nz _).1,(v.aligned dep nz _).2] at y
    rw [w,y]
    grind
  have lower (i : Nat) : 0≤v.R (j+1) i ∧ v.R (j+1) i<a :=
    ⟨(v.bounds _ i dep).2.2.2.1,(v.bounds _ i dep).2.2.2.2.1⟩
  have cz := v.wrap (j+1) dep
  have eq : Cyclic t (v.z (j+1)) := by
    intro i
    apply Int.le_antisymm
    · apply regain cz F.groups _ i
      intro k h
      have step := Int.mul_le_mul_of_nonneg_left
        (show 1≤v.z (j+1) (k+t)-v.z (j+1) k by omega) (show 0≤(a:Int) by omega)
      rw [Int.mul_one] at step
      have := lower k
      have := lower (k+t)
      have := single k
      omega
    · have w : Cyclic g (fun k => -v.z (j+1) k) := by intro k; dsimp; rw [cz k]
      apply Int.le_of_neg_le_neg
      apply regain w F.groups _ i
      intro k h
      have step := Int.mul_le_mul_of_nonneg_left
        (show v.z (j+1) (k+t)-v.z (j+1) k ≤ -1 by omega) (show 0≤(a:Int) by omega)
      rw [Int.mul_neg,Int.mul_one] at step
      have := lower k
      have := lower (k+t)
      have := single k
      omega
  refine ⟨eq,?_⟩
  intro i
  have w := single i
  rw [eq (i+1),eq i,Int.sub_self,Int.sub_self,Int.mul_zero] at w
  omega

theorem copy (dep : j≤d) (nz : ∀ h, 0<h → h≤j → ∀ i, ¬m ∣ F.x h i)
    (turn : F.Turn j t) : v.Repeats j t := by
  induction j with
  | zero => exact v.outermost _
  | succ j ih =>
    have prior := ih (by omega) (fun h p k => nz h p (by omega)) (fun h i k => turn h i (by omega))
    have good := nz (j+1) (by omega) (by omega)
    have x := v.recoverX dep good prior turn
    have f := v.recoverF dep good prior x
    obtain ⟨z,r⟩ := v.recoverZ dep good prior f
    refine ⟨x,z,r,?_,?_⟩
    · intro i
      rw [(v.aligned dep good _).1,(v.aligned dep good i).1,f i]
    · intro i
      rw [(v.aligned dep good _).2,(v.aligned dep good i).2,prior.r i]
end Rail
end Cadence.Uniform
