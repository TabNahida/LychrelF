import PellCollar

/-! Count paths P m with prescribed initial and final state 00. A path
ending in 11 would give a different carry at the central block. -/
namespace PellCollar
open PellMiddle
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem same0 (P : W → Prop) (g : Nat) (w : W) (i j : D) :
    path P 0 0 (g+1) (pad i j w) ↔ i.val+j.val = 4 ∧ path P 0 1 g w := by
  rw [step]
  constructor
  · rintro ⟨l,h,u,v⟩
    unfold Edge at u
    obtain ⟨rfl,rfl⟩ : l = 0 ∧ h = 1 := by omega
    exact ⟨by omega,v⟩
  · rintro ⟨eq,v⟩
    exact ⟨0,1,by rw [eq,Edge]; decide,v⟩

theorem same1 (P : W → Prop) (g : Nat) (w : W) (i j : D) :
    path P 1 1 (g+1) (pad i j w) ↔ i.val+j.val = 14 ∧ path P 1 0 g w := by
  rw [step]
  constructor
  · rintro ⟨l,h,u,v⟩
    unfold Edge at u
    obtain ⟨rfl,rfl⟩ : l = 1 ∧ h = 0 := by omega
    exact ⟨by omega,v⟩
  · rintro ⟨eq,v⟩
    exact ⟨1,0,by rw [eq,Edge]; decide,v⟩

theorem cross0 (P : W → Prop) (g : Nat) (w : W) (i j : D) :
    path P 0 1 (g+1) (pad i j w) ↔
      (i.val+j.val = 9 ∧ path P 0 1 g w) ∨ (i.val+j.val = 14 ∧ path P 1 1 g w) := by
  rw [step]
  constructor
  · rintro ⟨l,h,u,v⟩
    unfold Edge at u
    have : h = 1 := by omega
    subst h
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · exact .inl ⟨by omega,v⟩
    · exact .inr ⟨by omega,v⟩
  · rintro (⟨eq,v⟩|⟨eq,v⟩)
    · exact ⟨0,1,by rw [eq,Edge]; decide,v⟩
    · exact ⟨1,1,by rw [eq,Edge]; decide,v⟩

theorem cross1 (P : W → Prop) (g : Nat) (w : W) (i j : D) :
    path P 1 0 (g+1) (pad i j w) ↔
      (i.val+j.val = 9 ∧ path P 1 0 g w) ∨ (i.val+j.val = 4 ∧ path P 0 0 g w) := by
  rw [step]
  constructor
  · rintro ⟨l,h,u,v⟩
    unfold Edge at u
    have : h = 0 := by omega
    subst h
    rcases (show l = 1 ∨ l = 0 by omega) with rfl | rfl
    · exact .inl ⟨by omega,v⟩
    · exact .inr ⟨by omega,v⟩
  · rintro (⟨eq,v⟩|⟨eq,v⟩)
    · exact ⟨1,0,by rw [eq,Edge]; decide,v⟩
    · exact ⟨0,0,by rw [eq,Edge]; decide,v⟩


noncomputable def paths (P : W → Prop) (m g a b : Nat) := tally (2*g+m) (path P a b g)

theorem matrix (P : W → Prop) (m : Nat) (g : Nat) :
    paths P m (g+1) 0 0 = 5*paths P m g 0 1 ∧
    paths P m (g+1) 1 1 = 5*paths P m g 1 0 ∧
    paths P m (g+1) 0 1 = 10*paths P m g 0 1+5*paths P m g 1 1 ∧
    paths P m (g+1) 1 0 = 10*paths P m g 1 0+5*paths P m g 0 0 := by
  have w4 : splits 4 = 5 := by decide +kernel
  have w9 : splits 9 = 10 := by decide +kernel
  have w14 : splits 14 = 5 := by decide +kernel
  unfold paths
  rw [show 2*(g+1)+m=2*g+m+2 by omega,one _ 4 _ _ (same0 P g),one _ 14 _ _ (same1 P g),
      two _ 9 14 _ _ _ (by decide) (cross0 P g),two _ 9 4 _ _ _ (by decide) (cross1 P g),
      w4,w9,w14]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem start (P : W → Prop) (m : Nat) : paths P m 0 0 0 = tally m P ∧
    paths P m 0 1 1 = 0 ∧ paths P m 0 0 1 = 0 ∧ paths P m 0 1 0 = 0 := by
  have a : path P 0 0 0 = P := by funext w; simp [path]
  have b : path P 1 1 0 = fun _ => False := by funext w; simp [path]
  have c : path P 0 1 0 = fun _ => False := by funext w; simp [path]
  have d : path P 1 0 0 = fun _ => False := by funext w; simp [path]
  unfold paths
  rw [a,b,c,d,show 2*0+m=m by simp,empty]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem totals (P : W → Prop) (m g : Nat) :
    paths P m g 0 0 + paths P m g 1 1 = tally m P*diagonal g ∧
    paths P m g 0 1 + paths P m g 1 0 = tally m P*off g ∧
    paths P m g 0 0 + tally m P*5^g*g = paths P m g 1 1 + tally m P*5^g ∧
    paths P m g 0 1 + tally m P*5^g*g = paths P m g 1 0 := by
  induction g with
  | zero =>
    obtain ⟨a,b,c,d⟩  := start P m
    rw [a,b,c,d]
    simp [diagonal,off,pell]
  | succ g ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨e,f,h,j⟩ := matrix P m g
    have r : diagonal (g+1) = 5*off g := by rw [diagonal,off,Nat.pow_succ]; grind
    have s : off (g+1) = 10*off g+5*diagonal g := by
      cases g with
      | zero => decide
      | succ i => simp only [off,diagonal,pell,Nat.pow_succ]; grind
    rw [e,f,h,j,r,s,Nat.pow_succ]
    grind

theorem count (P : W → Prop) (m g : Nat) :
    tally (2*g+m+6) (frame P g) = 56*paths P m g 0 0 := by
  have h := PellRows.marked (2*g+m) 7 [18,7] (path P 0 0 g)
  rw [PellRows.weights.2.2.2.1] at h
  exact h

theorem exact_frames (P : W → Prop) (m g : Nat) :
    tally (2*(g+1)+m+6) (frame P (g+1)) + 28*tally m P*5^(g+1)*g =
      28*tally m P*5^(g+1)*pell g := by
  obtain ⟨h,_,e,_⟩ := totals P m (g+1)
  rw [diagonal] at h
  rw [count]
  grind

theorem exact_count (g : Nat) :
    tally (2*(g+1)+9) (family (g+1)) + 224*5^(g+1)*g = 224*5^(g+1)*pell g := by
  have single (P : W → Prop) (k : ∀ j : D, P [j] ↔ j = 9) : tally 1 P = 1 := by
    rw [tally]
    have e (j : D) : (if P [j] then 1 else 0 : Nat) = if j=9 then 1 else 0 := by
      by_cases a : j=9 <;> simp [a,k]
    simp only [e]
    decide +kernel
  have mid := single (fun w => w=[9]) (by simp)
  have h : tally 3 core = 8 := by
    have r := PellRows.count 1 [7] (fun w => w=[9])
    rw [mid] at r
    exact r.trans (by decide +kernel)
  have t := exact_frames core 3 g
  rw [h] at t
  exact t

theorem pell_lower (g : Nat) : 5*(g+3) ≤ 3*pell (g+3) := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [show (g+1)+3=g+2+2 by omega,pell.eq_3 (g+2),show g+2+1=g+3 by omega]
    omega

theorem lower (g : Nat) :
    149*10^(53*(g+3)/49) ≤ tally (2*(g+4)+9) (family (g+4)) := by
  have a := exact_count (g+3)
  have b := Nat.mul_le_mul_left (5^(g+3)) (pell_lower g)
  have c := PellBound.floor (g+3) (by omega)
  rw [off] at c
  rw [Nat.pow_succ] at a
  grind

end PellCollar
