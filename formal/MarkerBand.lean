import MarkerHit

/-!
A band of maximal pair sums. Only the two end pairs may be damaged.
The parameter e bounds each deficit by 2^e - 1. An ordinary step adds
one to e. At the threshold r, remove both end pairs and reset e.
A growth step shifts one end inward without increasing e.
-/
namespace Marker
open Middle (width low high lower upper pair next)
variable {b : Nat} (hb : 1 < b)

structure Band (n a z e : Nat) : Prop where
  fit : z < width hb n
  ends : ∀ j, a ≤ j → j ≤ z → 2*b-1 ≤ pair hb n j + 2^e
  inside : ∀ j, a < j → j < z → pair hb n j = 2*(b-1)

variable {a z e n j : Nat}

theorem peak (u i : Nat) : pair hb u i ≤ 2*(b-1) := by
  have : low hb u i < b := Middle.small hb _ _
  have : high hb u i < b := Middle.small hb _ _
  unfold pair
  omega

theorem full_band (v : z < width hb n)
    (f : ∀ i, a ≤ i → i ≤ z → pair hb n i = 2*(b-1)) : Band hb n a z 0 :=
  ⟨v,fun i l u => by have := f i l u; omega,fun i l u => f i (by omega) (by omega)⟩

theorem Band.large (d : Band hb n a z e) (cap : 2^e < b) (l : a ≤ j) (u : j ≤ z) :
    b ≤ pair hb n j := by have := d.ends j l u; omega

theorem Band.low (d : Band hb n a z e) (cap : 2^e < b) (l : a ≤ j) (u : j ≤ z) :
    pair hb n j + lower hb n j = b + Middle.low hb (next b n) j ∧
    (a < j → lower hb n j = 1) := by
  have c (i : Nat) (x : a ≤ i) (y : i ≤ z) : lower hb n (i+1) = 1 := by
    have := Middle.low_column hb n i
    have := Band.large hb d cap x y
    have : Middle.low hb (next b n) i < b := Middle.small hb _ _
    rcases Middle.lo_bit hb n (i+1) with h|h <;> omega
  refine ⟨?_,fun m => ?_⟩
  · have := Middle.low_column hb n j
    rwa [c j l u,Nat.mul_one] at this
  · have t := c (j-1) (by omega) (by omega)
    rwa [show j-1+1 = j by omega] at t

theorem Band.high (d : Band hb n a z e) (cap : 2^e < b) (l : a ≤ j) (u : j ≤ z) :
    pair hb n j + upper hb n (j+1) =
        b + Middle.high hb (next b n) (j+upper hb n 0) ∧
    (j < z → upper hb n (j+1) = 1) := by
  have f := d.fit
  have c (i : Nat) (x : a ≤ i) (y : i ≤ z) : upper hb n i = 1 :=
    Guard.explode hb (by omega) (Band.large hb d cap x y)
  refine ⟨?_,fun h => c (j+1) (by omega) h⟩
  have := Middle.high_column hb n j (by omega)
  rwa [c j l u,Nat.mul_one] at this

theorem Band.quiet (d : Band hb n a z e) (cap : 2^e < b)
    (room : a < z) (h : upper hb n 0 = 0) : Band hb (next b n) a z (e+1) := by
  have both (i : Nat) (l : a ≤ i) (u : i ≤ z) :
      2*pair hb n i + lower hb n i + upper hb n (i+1) =
      2*b + pair hb (next b n) i ∧
      (a < i → lower hb n i = 1) ∧ (i < z → upper hb n (i+1) = 1) := by
    obtain ⟨x,c⟩ := Band.low hb d cap l u
    obtain ⟨y,w⟩ := Band.high hb d cap l u
    simp only [h,Nat.add_zero] at y
    refine ⟨?_,c,w⟩
    unfold pair at *
    omega
  refine ⟨by have := d.fit; have := Middle.length_step hb n; omega,?_,?_⟩
  · intro i l u
    obtain ⟨t,x,y⟩ := both i l u
    have := d.ends i l u
    rw [Nat.pow_succ]
    by_cases q : a < i
    · have := x q; omega
    · have := y (by omega); omega
  · intro i l u
    obtain ⟨t,x,y⟩ := both i (by omega) (by omega)
    have := d.inside i l u
    have := x l
    have := y u
    omega

theorem Band.restart (d : Band hb n a z e) (room : a < z) :
    Band hb n (a+1) (z-1) 0 :=
  full_band hb (by have := d.fit; omega) fun i l u => d.inside i l (by omega)

theorem Band.rise (d : Band hb n a z e) (cap : 2^e < b)
    (room : a+2 ≤ z) (h : upper hb n 0 = 1) : Band hb (next b n) (a+1) z e := by
  have both (i : Nat) (l : a < i) (u : i ≤ z) :
      pair hb n i + pair hb n (i-1) + 2 = 2*b + pair hb (next b n) i := by
    obtain ⟨x,c⟩ := Band.low hb d cap (by omega) u
    obtain ⟨y,w⟩ := Band.high hb d cap (j:=i-1) (by omega) (by omega)
    have := c l
    have := w (by omega)
    rw [h,show i-1+1 = i by omega] at y
    rw [show i-1+1 = i by omega] at this
    unfold pair at *
    omega
  refine ⟨by have := d.fit; have := Middle.length_step hb n; omega,?_,?_⟩
  · intro i l u
    have := both i l u
    have := d.ends i (by omega) u
    have := d.ends (i-1) (by omega) (by omega)
    by_cases q : i < z
    · have := d.inside i l q; omega
    · have := d.inside (i-1) (by omega) (by omega); omega
  · intro i l u
    have := both i (by omega) (by omega)
    have := d.inside i (by omega) u
    have := d.inside (i-1) (by omega) (by omega)
    omega

end Marker
