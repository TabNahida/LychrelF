import SevenEnds

/-!
When the matched digit is 0 or 6, follow the deepest pair that differs
from the background. Growth moves a defect at least one place inward.
Without growth the sum of the outside digits at least doubles.
-/
namespace Seven.Frame

variable (r : Frame) (e : Nat)

def band (s : Nat) :=
  if s < 2 then 0 else if s < 4 then 1 else if s < 8 then 2 else 3

theorem band_max (s : Nat) : band s ≤ 3 := by
  unfold band
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem grows {t : Nat} (ht : t < r.N) (g : r.bit t = 0) :
    band (r.q t 0) < band (r.q (t+1) 0) := by
  have a := r.low t ht 0 (by omega)
  have b := r.high t ht 0 (by omega)
  have := r.digits (t+1) ht 0 (by omega)
  have := r.first t (by omega)
  unfold bit at g
  simp only [g,Nat.add_zero] at b
  have p : 0 < r.q t 0 ∧ r.q t 0 < 7 ∧ 2*r.q t 0 ≤ r.q (t+1) 0 := by
    unfold q; omega
  unfold band
  split <;> split <;> repeat' first | omega | split

def Different (e t j : Nat) := r.q t j ≠ 2*e

theorem deepest {t j : Nat} (d : r.Different e t j) (lt : j < r.W) :
    ∃ k, j ≤ k ∧ k < r.W ∧ r.Different e t k ∧
      ∀ l, k < l → l < r.W → r.q t l = 2*e := by
  by_cases a : ∃ k, j < k ∧ k < r.W ∧ r.Different e t k
  · obtain ⟨k,b,c,f⟩ := a
    obtain ⟨l,u,v,w,z⟩ := deepest f c
    exact ⟨l,by omega,v,w,z⟩
  · refine ⟨j,Nat.le_refl _,lt,d,?_⟩
    intro l b c
    exact Classical.byContradiction (fun h => a ⟨l,b,c,h⟩)
termination_by r.W-j
decreasing_by omega

theorem moves (ext : e = 0 ∨ e = 6)
    {t j : Nat} (ht : t < r.N) (bg : r.d t = e)
    (lt : j < r.W) (d : r.Different e t j)
    (clear : ∀ l, j < l → l < r.W → r.q t l = 2*e) :
    ∃ k, j+r.bit t ≤ k ∧ k ≤ r.W ∧ r.Different e (t+1) k := by
  have a := r.low t ht j (by omega)
  have b := r.low t ht (j+1) (by omega)
  have c := r.high t ht j (by omega)
  have f := r.high t ht (j+1) (by omega)
  have := r.bits t j
  have := r.bits t (j+1)
  have := r.bits t (j+1+1)
  have := r.bits t 0
  have := r.digits t (by omega) j (by omega)
  have := r.digits (t+1) ht j (by omega)
  have := r.digits (t+1) ht (j+1) (by omega)
  have := r.digits (t+1) ht (j+r.h t 0) (by omega)
  have := r.digits (t+1) ht (j+1+r.h t 0) (by omega)
  have same : r.q t (j+1) = 2*e := by
    by_cases endp : j+1 = r.W
    · have := r.middle t (by omega) (j+1) (by omega) (by omega)
      unfold q; omega
    exact clear _ (by omega) (by omega)
  unfold Different q at d
  unfold q at same
  unfold bit
  by_cases inward : r.Different e (t+1) (j+1)
  · exact ⟨j+1,by omega,by omega,inward⟩
  refine ⟨j+r.h t 0,by omega,by omega,?_⟩
  unfold Different q at *
  rcases ext with h|h <;> omega

theorem progress (ext : e = 0 ∨ e = 6) (bg : ∀ t, 0 < t → t ≤ r.N → r.d t = e)
    {t j : Nat} (u : 0 < t) (v : t ≤ r.N) (lt : j < r.W) (d : r.Different e t j) :
    r.N+4*j+band (r.q t 0) < t+4*r.W := by
  by_cases endp : t = r.N
  · have := band_max (r.q t 0)
    omega
  obtain ⟨k,jk,kw,dk,clear⟩ := r.deepest e d lt
  obtain ⟨l,f,g,dl⟩ := r.moves e ext (by omega) (bg t u v) kw dk clear
  have h : l < r.W := by
    by_cases x : l = r.W
    · have := r.middle (t+1) (by omega) l (by omega) (by omega)
      have := bg (t+1) (by omega) (by omega)
      unfold Different q at dl
      omega
    omega
  have next := progress ext bg (by omega) (by omega) h dl
  by_cases m : r.bit t = 0
  · have := r.grows (by omega) m; omega
  · have := band_max (r.q t 0); omega
termination_by r.N-t
decreasing_by omega

theorem extreme_bound (ext : e = 0 ∨ e = 6)
    (bg : ∀ t, 0 < t → t ≤ r.N → r.d t = e) : r.N ≤ 4*r.W+1 := by
  by_cases tiny : r.N ≤ 1
  · omega
  have start : ∃ t j, 0 < t ∧ t ≤ 2 ∧ j < r.W ∧ r.Different e t j := by
    by_cases d : r.Different e 1 0
    · refine ⟨1,0,by omega,by omega,?_,d⟩
      by_cases w : r.W = 0
      · have := r.middle 1 (by omega) 0 (by omega) (by omega)
        have := bg 1 (by omega) (by omega)
        unfold Different q at d
        omega
      omega
    have := r.first 1 (by omega)
    have init := r.low 1 (by omega) 0 (by omega)
    rw [show 1+1 = 2 by decide,show 0+1 = 1 by decide] at init
    have := r.digits 2 (by omega) 0 (by omega)
    have := r.bits 1 1
    have dx : r.Different e 2 0 := by
      unfold Different q at *
      omega
    refine ⟨2,0,by omega,by omega,?_,dx⟩
    by_cases w : r.W = 0
    · have := r.middle 2 (by omega) 0 (by omega) (by omega)
      have := bg 2 (by omega) (by omega)
      unfold Different q at dx
      omega
    omega
  obtain ⟨t,j,u,v,h,d⟩ := start
  have := r.progress e ext bg u (by omega) h d
  omega

theorem duration (alt : r.Alternating → r.N ≤ 11*r.W+2) : r.N ≤ 11*r.W+2 := by
  by_cases n : 0 < r.N
  · rcases r.cases_digit n with a|b|c
    · exact alt a
    · have := r.extreme_bound 0 (by omega) b; omega
    · have := r.extreme_bound 6 (by omega) c; omega
  omega

end Seven.Frame
