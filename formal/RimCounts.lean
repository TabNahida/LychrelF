import RimPrecision

/-! The order within the groups is unnecessary for the inverse.
Only the counts in four carry rows enter the two recursions. -/
namespace Rim.Panel
set_option maxHeartbeats 3500000
variable {b d : Int} {g n : Nat} (z : Panel b g)

def C (j k : Nat) := sum (fun i => (z.a j i).c) k
def R (j k : Nat) := sum (fun i => (z.a j i).r) k
def E (j k : Nat) := sum (fun i => (z.a j i).e) k
def H (j k : Nat) := sum (z.f j) k

theorem totals (j k : Nat) :
    sum (fun i => z.score i (j+1)) k =
      -2*sum (fun i => z.score i j) k + z.C j k - z.R j k + z.H j k - z.E (j+1) k +
      (z.a j 0).r - (z.a j k).r ∧
    sum (z.inc j) k = z.C (j+1) k + z.R j k + 2*z.E (j+1) k - z.H j k := by
  unfold C R E H
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    simp only [sum]
    rw [score, change, jump, inc]
    omega

def symbol (j : Nat) : Int × Int :=
  (z.C j g - z.R j g + z.H j g - z.E (j+1) g,
   z.C (j+1) g + z.R j g + 2*z.E (j+1) g - z.H j g)

theorem read (j : Nat) :
    z.tally (j+1) = -2*z.tally j + (z.symbol j).1 ∧
    z.coeff (j+1) = -2*z.coeff j + (z.symbol j).2 := by
  have := z.totals j g
  rw [z.seam] at this
  unfold symbol tally
  rw [coeff]
  simp only
  omega

theorem origin : z.tally 0 = 0 ∧ z.coeff 0 = 0 := by
  suffices h : ∀ k, sum (fun i => z.score i 0) k = 0 from ⟨h g,rfl⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [sum, ih, score, Int.add_zero]

variable (y : Panel d g)

theorem same (h : ∀ j, j < n → z.symbol j = y.symbol j) :
    z.tally n = y.tally n ∧ z.coeff n = y.coeff n := by
  induction n with
  | zero => have := z.origin; have := y.origin; omega
  | succ n ih =>
    have x := z.read n
    rw [h n (by omega)] at x
    have := y.read n
    have := ih fun i hi => h i (by omega)
    omega

theorem identify (j : Nat) (hz : j+3 ≤ z.len) (hy : j+3 ≤ y.len) (p : b*b ≤ 2*2^j)
    (h : ∀ i, i < j+3 → z.symbol i = y.symbol i) : d = b := by
  have ⟨u,v⟩ := z.same y h
  apply z.short j hz p
  rw [u,v]
  exact y.fits (j+3) hy

theorem readLoop {s : Nat} (x : z.Closed s n) (a : y.Closed s n)
    (h : ∀ i, i < n → z.symbol i = y.symbol i) : d = b := by
  have ⟨u,v⟩ := z.same y h
  have small := x.1
  have ⟨t,k⟩ := z.same y (n := s) (fun i hi => h i (by omega))
  have q := (z.recover x).2
  rw [u,v,t,k] at q
  exact (y.recover a).2.trans q.symm

#print axioms identify
#print axioms readLoop
end Rim.Panel
