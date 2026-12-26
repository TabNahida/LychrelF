import SevenWindow

/-! Bounds on the length and location of an interruption in the
constant centre. Both potentials use just the two outside digits. -/
namespace Seven

def upperBand (s : Nat) :=
  if s < 2 then 3 else if s < 4 ∨ s = 7 then 2 else if s < 7 then 1 else 0

theorem upperBand_max (s : Nat) : upperBand s ≤ 3 := by
  unfold upperBand
  repeat' first | omega | split

def boundary (n : Nat) := low n 0 + high n 0
def bottom (n : Nat) := Frame.band (boundary n)
def top (n : Nat) := upperBand (boundary n)

theorem outside_step (n : Nat) (h : 0 < n) :
    1 + bottom n ≤ 3*upper n 0 + bottom (next n) ∧
    2*upper n 0 + top n ≤ 1 + top (next n) := by
  have len : 0 < width n := by
    have m := within n
    by_cases small : width n = 0
    · rw [small,Nat.pow_zero] at m; omega
    omega
  let s := boundary n
  let f := upper n 1
  let g := upper n 0
  have a : s = 7*lower n 1 + low (next n) 0 := by
    exact column n 0
  have b : s+f = 7*g + high (next n) g := by
    have e := high_column n 0 len
    simp only [Nat.zero_add] at e
    exact e
  have p : 0 < s := Nat.add_pos_right _ (leading h)
  have x : low n 0 < 7 := small _ _
  have y : high n 0 < 7 := small _ _
  have q : s < 13 := by unfold s boundary; omega
  have b1 : f ≤ 1 := bit_bound _ _
  have b2 : g ≤ 1 := bit_bound _ _
  have b3 : low (next n) 0 < 7 := small _ _
  have b4 : high (next n) g < 7 := small _ _
  have t : boundary (next n) = s%7 + (if g = 0 then s+f else 1) := by
    have e : low (next n) 0 = s%7 := by omega
    unfold boundary
    rw [e]
    split
    next r => rw [r] at b; omega
    next => rw [(grows n h).2 (by change g = 1; omega)]
  unfold bottom top
  rw [t]
  have cases : ∀ i ∈ List.range 13, ∀ c ∈ List.range 2,
      i ≠ 0 →
      let u := (i+c)/7
      let k := i%7 + (if u = 0 then i+c else 1)
      1 + Frame.band i ≤ 3*u + Frame.band k ∧
      2*u + upperBand i ≤ 1 + upperBand k := by decide +kernel
  have u := cases s (List.mem_range.mpr q) f (List.mem_range.mpr (by omega)) (by omega)
  dsimp only at u
  rw [show (s+f)/7 = g by omega] at u
  exact u

open Ordinary (orbit)
variable {m : Nat}

theorem duration (pos : 0 < m) (t : Nat) :
    t + 3*width m + bottom m ≤ 3*width (orbit 7 m t) + bottom (orbit 7 m t) ∧
    2*width (orbit 7 m t) + top m ≤ t + 2*width m + top (orbit 7 m t) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    have h := (Ordinary.increasing (b:=7) (by decide) pos t).1
    have a := outside_step _ h
    have b := (grows _ h).1
    change t+1+3*width m+bottom m ≤ 3*width (next (orbit 7 m t))+bottom (next (orbit 7 m t)) ∧
      2*width (next (orbit 7 m t))+top m ≤ t+1+2*width m+top (next (orbit 7 m t))
    omega

theorem length_bounds (pos : 0 < m) (t : Nat) :
    t+3*width m ≤ 3*width (orbit 7 m t)+3 ∧
    2*width (orbit 7 m t) ≤ t+2*width m+3 := by
  have h := duration pos t
  have a : bottom (orbit 7 m t) ≤ 3 := Frame.band_max _
  have b : top (orbit 7 m t) ≤ 3 := upperBand_max _
  omega

theorem shift (n s t : Nat) : orbit 7 n (s+t) = orbit 7 (orbit 7 n s) t := by
  induction t with
  | zero => simp [orbit]
  | succ t ih => rw [← Nat.add_assoc,orbit,ih]; rfl

theorem cross (pos : 0 < m) (K : Nat) (atMost : width m ≤ K) :
    ∃ t, t ≤ 3*K ∧ width (orbit 7 m t) = K := by
  have w : 0 < width m := by
    have h := within m
    by_cases q : width m = 0
    · rw [q,Nat.pow_zero] at h; omega
    omega
  have byTime (t : Nat) (endp : K ≤ width (orbit 7 m t)) :
      ∃ u, u ≤ t ∧ width (orbit 7 m u) = K := by
    induction t with
    | zero => exact ⟨0,by omega,Nat.le_antisymm atMost endp⟩
    | succ t ih =>
      by_cases h : K ≤ width (orbit 7 m t)
      · obtain ⟨u,a,b⟩ := ih h; exact ⟨u,by omega,b⟩
      have a : width (orbit 7 m (t+1)) ≤ width (orbit 7 m t)+1 := (length_step _).2
      exact ⟨t+1,by omega,by omega⟩
  apply byTime (3*K)
  have := length_bounds pos (3*K)
  omega

theorem longer (n t : Nat) : width n ≤ width (orbit 7 n t) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans ih (length_step _).1

end Seven
