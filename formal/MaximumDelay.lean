import MaximumCross

/-! A finite computation at one coefficient length can certify a
linear lower bound for every larger number of maximal digits. -/
namespace Maximum
open Middle (width)
open Ordinary (orbit rev)
variable {b : Nat} (hb : 1 < b)

theorem value_bound {D t : Nat} (base : 4 ≤ b) (hd : 0 < D) (ht : 0 < t)
    (pal : term b D t = rev b (term b D t)) :
    seed b (2*D) ≤ term b D t := by
  have hb : 1 < b := by omega
  exact Nat.le_of_not_gt (fun h => no_early hb base hd ht h pal)

theorem longer {D t : Nat} (base : 4 ≤ b) (hd : 0 < D) (ht : 0 < t)
    (pal : term b D t = rev b (term b D t))
    (eq : term b D t ≠ seed b (2*D)) : 2*D < width hb (term b D t) := by
  have bigger := value_bound base hd ht pal
  apply Classical.byContradiction
  intro v
  have := Nat.pow_le_pow_right (show 0 < b by omega)
      (show width hb (term b D t) ≤ 2*D by omega)
  have := Middle.within hb (term b D t)
  unfold seed at bigger eq
  omega

theorem even_length {D t : Nat} (base : 4 ≤ b) (hd : 0 < D) (ht : 0 < t)
    (even : D%2 = 0) (pal : term b D t = rev b (term b D t)) :
    2*D < width hb (term b D t) := longer hb base hd ht pal (no_even hb hd even)

theorem boost {D t s g : Nat} (base : 5 ≤ b) (hd : 0 < D) (ht : 0 < t)
    (pal : term b D t = rev b (term b D t)) (fit : g ≤ D)
    (check : width hb (coefficient hb s) = g) : s+2*D ≤ t+2*g := by
  let u := coefficient hb s
  have full := value_bound (by omega : 4 ≤ b) hd ht pal
  have large : term b D s < seed b (2*D) := by
    have h := Middle.within hb u
    have k := Nat.pow_le_pow_right (show 0 < b by omega)
      (show width hb u ≤ D by unfold u; omega)
    change _ < b^width hb u at h
    rw [follows hb hd (show width hb (coefficient hb s) ≤ D by omega),←square hb]
    exact Nat.mul_lt_mul_of_pos_right (show u+1 < b^D+1 by omega) (positive hb hd)
  have mono (m : Nat) (le : t ≤ m) : term b D t ≤ term b D m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases l : t = m+1
      · rw [l]; exact Nat.le_refl _
      have h : term b D m < term b D (m+1) := (Ordinary.increasing hb (positive hb hd) m).2
      exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt h)
  have lt : s < t := by
    apply Classical.byContradiction
    intro h
    have := mono s (by omega)
    omega
  have p : 0 < term b D s := (Ordinary.increasing hb (positive hb hd) s).1
  have eq : orbit b (term b D s) (t-s) = term b D t := by
    unfold term
    rw [←Middle.shift,Nat.add_sub_of_le (by omega)]
  have growth := growth hb base p (t-s)
  have m : width hb (term b D s) = D+g := by
    rw [follows hb hd (by omega),size hb hd (by omega),check]
  rw [eq,m] at growth
  have := rate_max hb (term b D s)
  by_cases e : term b D t = seed b (2*D)
  · have f := seed_length hb (D:=2*D) (by omega)
    have h : rate b (2*(b-1)) = 3 := by unfold rate; repeat' first | omega | split
    rw [e,f.1,f.2,h] at growth
    omega
  have := longer hb (by omega) hd ht pal e
  have := pal_score hb (n:=term b D t) (Ordinary.increasing hb (positive hb hd) t).1 pal
  omega

#print axioms Maximum.value_bound
#print axioms Maximum.even_length
#print axioms Maximum.boost
end Maximum
