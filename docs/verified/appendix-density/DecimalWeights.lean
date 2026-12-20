import DecimalPacked

/-! Soundness of pruning by the maximum over all extensions. All bounds
refer to actual trajectories, including those starting at a single digit. -/
namespace FourPhase.Prefix.Numeric
open Orbit

variable {root t : Tree} {d b n m : Nat} {u₀ l₀ r₀ a : Nat} {f : Nat → Tree}

theorem inside (n j : Nat) : q n j ∈ List.range 19 := by
  have a : x n j < 10 := small _ _
  have b : y n j < 10 := small _ _
  rw [List.mem_range]
  unfold q
  omega

theorem first (pos : 0 < n) : q n 0 ∈ lead := by
  have a : q n 0 < 19 := List.mem_range.mp (inside _ _)
  have c : 0 < q n 0 := by have := leading pos; unfold q; omega
  exact List.mem_map.mpr ⟨q n 0 - 1,List.mem_range.mpr (by omega),by omega⟩

theorem local_ok {p : Nat} (ok : scan root a b (d+1) (.fork p f) u₀ l₀ r₀ = true)
    (n j : Nat) :
    (f (q n j)).cap ≤ p ∧
      scan root a b d (f (q n j)) (u₀+1) (l₀+10^u₀*q n j) (10*r₀+q n j) = true := by
  rw [scan] at ok
  have a := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (inside n j))
  exact ⟨Nat.ble_eq.mp a.1,a.2⟩

theorem leaf_read (p : Nat) (z : List Nat) : read (.leaf p) z = p := by cases z <;> rfl

theorem under (ok : scan root a b d t u₀ l₀ r₀ = true) (n j k : Nat) :
    read t (seg (q n) j k) ≤ t.cap := by
  induction d generalizing t u₀ l₀ r₀ k j with
  | zero =>
    cases t with
    | leaf p => simp only [leaf_read,Tree.cap,Nat.le_refl]
    | fork => simp [scan] at ok
  | succ d ih =>
    cases t with
    | leaf p => simp only [leaf_read,Tree.cap,Nat.le_refl]
    | fork p f =>
      cases k with
      | zero => exact Nat.le_refl _
      | succ k =>
        obtain ⟨u,v⟩ := local_ok ok n j
        rw [seg,read]
        exact Nat.le_trans (ih v (j+1) k) u

theorem refine (ok : scan root a b d t u₀ l₀ r₀ = true) (n j k r : Nat) :
    read t (seg (q n) j (k+r)) ≤ read t (seg (q n) j k) := by
  induction d generalizing t u₀ l₀ r₀ j k with
  | zero =>
    cases t with
    | leaf p => simp only [leaf_read,Nat.le_refl]
    | fork => simp [scan] at ok
  | succ d ih =>
    cases t with
    | leaf p => simp only [leaf_read,Nat.le_refl]
    | fork p f =>
      cases k with
      | zero => exact under ok n j _
      | succ k =>
        rw [Nat.succ_add,seg,seg,read,read]
        exact ih (local_ok ok n j).2 (j+1) k

def Charged (root : Tree) (a b n k p : Nat) :=
  b*hit (next n) + read root (seg (q (next n)) 0 k) ≤ a+p

theorem pay {k p : Nat} (pos : 0 < n)
    (ok : scan root a b d (.leaf p) k (low (q n) 0 k) (big (q n) 0 k) = true) :
    Charged root a b n k p := by
  have z := sound_cell pos root b k
  cases d <;> rw [scan] at ok <;> obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  all_goals
    have e : h n k ≤ 1 := bit_bound _ _
    refine Nat.le_trans z ?_
    rcases show h n k=0 ∨ h n k=1 by omega with s|s
    · rw [s,Nat.add_zero]; exact Nat.ble_eq.mp u
    · rw [s]; exact Nat.ble_eq.mp v

theorem descend (pos : 0 < n) (j : Nat)
    (ok : scan root a b d t j (low (q n) 0 j) (big (q n) 0 j) = true) :
    ∃ l, j ≤ l ∧ l ≤ j+d ∧ Charged root a b n l (read t (seg (q n) j d)) := by
  induction d generalizing t j with
  | zero =>
    cases t with
    | leaf p =>
      exact ⟨j, Nat.le_refl _, Nat.le_refl _, pay pos ok⟩
    | fork => simp [scan] at ok
  | succ d ih =>
    cases t with
    | leaf p =>
      rw [leaf_read]
      exact ⟨j, Nat.le_refl _, by omega, pay pos ok⟩
    | fork p f =>
      have a := (local_ok ok n j).2
      have e := low_succ (q n) 0 j
      have r := big_succ (q n) 0 j
      rw [Nat.zero_add] at e r
      rw [←e,←r] at a
      obtain ⟨l,u,v,x⟩ := ih (j+1) a
      rw [seg,read]
      exact ⟨l, by omega, by omega, x⟩

def price (f : Nat → Tree) (d n : Nat) := read (f (q n 0)) (seg (q n) 1 d)

theorem at_root (ok : Valid a b d m f) (pos : 0 < n) :
    (f (q n 0)).cap ≤ m ∧ scan (.fork m f) a b d (f (q n 0)) 1 (q n 0) (q n 0) = true := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (first pos))
  exact ⟨Nat.ble_eq.mp h.1,h.2⟩

theorem charge (ok : Valid a b d m f) (pos : 0 < n) :
    price f d n ≤ m ∧ b*hit (next n) + price f d (next n) ≤ a + price f d n := by
  have init := at_root ok pos
  refine ⟨Nat.le_trans (under init.2 n 1 d) init.1,?_⟩
  have z₁ : scan (.fork m f) a b d (f (q n 0)) 1 (low (q n) 0 1) (big (q n) 0 1) = true := by
    simp only [low,big,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero]; exact init.2
  obtain ⟨l,u,v,z⟩ := descend (d:=d) (t:=f (q n 0)) pos 1 z₁
  have c := (at_root ok (n:=next n) (by unfold next; omega)).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have e := refine c (next n) 1 k (d-k)
  rw [show k+(d-k) = d by omega] at e
  unfold Charged at z
  rw [seg,read] at z
  exact Nat.le_trans (Nat.add_le_add_left e _) z

theorem telescope (ok : Valid a b d m f) (pos : 0 < n) (s : Nat) :
    b*hits n s + price f d (Ordinary.orbit 10 n s) ≤ a*s + price f d n := by
  induction s with
  | zero => simp [hits,Ordinary.orbit]
  | succ s ih =>
    have a : 0 < Ordinary.orbit 10 n s := (Ordinary.increasing (b:=10) (by decide) pos s).1
    have u := (charge ok a).2
    rw [Nat.mul_succ,hits, Nat.mul_add,show Ordinary.orbit 10 n (s+1) = next (Ordinary.orbit 10 n s) by rfl]
    omega

theorem frequency (ok : Valid a b d m f) (pos : 0 < n) (s : Nat) :
    b * hits n s ≤ a*s + m := by
  have x := (charge ok pos).1
  have y := telescope ok pos s
  omega

#print axioms FourPhase.Prefix.Numeric.refine
#print axioms FourPhase.Prefix.Numeric.charge
#print axioms FourPhase.Prefix.Numeric.telescope
#print axioms FourPhase.Prefix.Numeric.frequency
end FourPhase.Prefix.Numeric
