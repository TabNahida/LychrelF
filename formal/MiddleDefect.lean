import MiddleFlat

/-!
An extreme digit and its first unequal pair, read from the centre
outwards. A growth step reduces the remaining separation by at least
one digit. The proof uses both low and high columns.
-/
namespace Middle
open Ordinary (orbit)
variable {b : Nat} (hb : 1 < b)

def Unequal (n e j : Nat) := pair hb n j ≠ 2*e

theorem room {n j e : Nat} (u : Flat hb n) (d : digit hb n = e)
    (half : 2*j ≤ width hb n+1) (defect : Unequal hb n e j) :
    2*j+4 ≤ width hb n := by
  apply Classical.byContradiction
  intro bad
  exact defect ((inside hb u half (by omega)).trans (by rw [d]))

theorem deepest {n e j : Nat} (u : Flat hb n) (d : digit hb n = e)
    (half : 2*j ≤ width hb n+1) (defect : Unequal hb n e j) :
    ∃ k, j ≤ k ∧ 2*k+4 ≤ width hb n ∧ Unequal hb n e k ∧ pair hb n (k+1) = 2*e := by
  have gap := room hb u d half defect
  by_cases a : pair hb n (j+1) = 2*e
  · exact ⟨j,Nat.le_refl _,gap,defect,a⟩
  obtain ⟨k,t,v,w,z⟩ := deepest u d (j:=j+1) (by omega) a
  exact ⟨k,by omega,v,w,z⟩
termination_by width hb n-j
decreasing_by omega

theorem lo_bit (n j : Nat) :
    (lower hb n j = 0 ∧ b*lower hb n j = 0) ∨
    (lower hb n j = 1 ∧ b*lower hb n j = b) := by
  rcases either hb (n:=n) (j:=j) with u|u <;> simp [u]

theorem hi_bit (n j : Nat) :
    (upper hb n j = 0 ∧ b*upper hb n j = 0) ∨
    (upper hb n j = 1 ∧ b*upper hb n j = b) := by
  rcases bit hb (n:=n) (j:=j) with u|u <;> simp [u]

theorem moves {n e j : Nat} (ext : e = 0 ∨ e = b-1)
    (gap : 2*j+4 ≤ width hb n) (d : Unequal hb n e j)
    (eq : pair hb n (j+1) = 2*e) :
    ∃ l, j+upper hb n 0 ≤ l ∧ l ≤ j+1 ∧ Unequal hb (next b n) e l := by
  have grow : upper hb n 0 ≤ 1 := bit_bound hb _ _
  by_cases h : Unequal hb (next b n) e (j+1)
  · exact ⟨j+1,by omega,by omega,h⟩
  refine ⟨j+upper hb n 0,by omega,by omega,?_⟩
  intro k
  have left : low hb (next b n) (j+1) = e := by
    have x : low hb (next b n) (j+1) < b := small hb _ _
    have y : high hb (next b n) (j+1) < b := small hb _ _
    unfold Unequal pair at h
    omega
  have right : high hb (next b n) (j+upper hb n 0) = e := by
    have x : low hb (next b n) (j+upper hb n 0) < b := small hb _ _
    have y : high hb (next b n) (j+upper hb n 0) < b := small hb _ _
    unfold pair at k
    omega
  have a := low_column hb n j
  have z := low_column hb n (j+1)
  have c := high_column hb n j (by omega)
  have f := high_column hb n (j+1) (by omega)
  have p : low hb (next b n) j < b := small hb _ _
  have q : high hb (next b n) (j+1+upper hb n 0) < b := small hb _ _
  have := lo_bit hb n (j+1)
  have := lo_bit hb n (j+1+1)
  have := hi_bit hb n (j+1)
  have := hi_bit hb n j
  have : lower hb n j ≤ 1 := bit_bound hb _ _
  have : upper hb n (j+1+1) ≤ 1 := bit_bound hb _ _
  unfold Unequal at d
  rcases ext with v|v <;> omega

theorem loss {n e j N : Nat} (ext : e = 0 ∨ e = b-1)
    (flat : span hb n N) (d : digit hb n = e)
    (half : 2*j ≤ width hb n+1) (defect : Unequal hb n e j) :
    width hb (orbit b n N)+2*j+4 ≤ 2*width hb n := by
  induction N generalizing n j with
  | zero =>
    have := room hb (n:=n) (flat 0 (by omega)) d half defect
    rw [orbit]
    omega
  | succ N ih =>
    have u : Flat hb n := flat 0 (by omega)
    have v : Flat hb (next b n) := flat 1 (by omega)
    have size := (grows hb n (positive hb (by have := u.1; omega))).1
    obtain ⟨k,jk,gap,h,i⟩ := deepest hb u d half defect
    obtain ⟨l,a,z,w⟩ := moves hb ext gap h i
    have tail : span hb (next b n) N := subspan hb (s:=1) flat (by omega)
    have endp := ih tail (persists hb ext u v d) (by omega) w
    rw [show N+1 = 1+N by omega,shift]
    change width hb (orbit b (next b n) N)+2*j+4 ≤ _
    omega

/-- If the word consists solely of the high extreme, its next low
digit is below the high extreme, seeding a defect by the next step. -/
theorem extreme_width {n N : Nat} (flat : span hb n N)
    (ext : digit hb n = 0 ∨ digit hb n = b-1) :
    width hb (orbit b n N)+2 ≤ 2*width hb n := by
  let e := digit hb n
  have u : Flat hb n := flat 0 (by omega)
  have := u.1
  have pos := positive hb (n:=n) (by omega)
  by_cases v : Unequal hb n e 0
  · have := loss hb ext flat rfl (by omega) v
    omega
  cases N with
  | zero => rw [orbit]; omega
  | succ k =>
    have high0 := leading hb pos
    have low0 : lower hb n 0 = 0 := rfl
    have col := low_column hb n 0
    have := lo_bit hb n (0+1)
    have x : low hb (next b n) 0 < b := small hb _ _
    have y : high hb (next b n) 0 < b := small hb _ _
    have hand : Unequal hb (next b n) e 0 := by
      unfold Unequal pair at v ⊢
      unfold pair at col
      unfold e at *
      omega
    have tail : span hb (next b n) k := subspan hb (s:=1) flat (by omega)
    have step := persists hb ext u (show Flat hb (next b n) from flat 1 (by omega)) rfl
    have h := loss hb ext tail step (by omega) hand
    rw [show k+1 = 1+k by omega,shift]
    change width hb (orbit b (next b n) k)+2 ≤ _
    have := length_step hb n
    omega

end Middle
