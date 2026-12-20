import DecimalMirror

/-! Count palindrome visits at positive times, including repeat visits
    if the orbit is continued. Time zero is always excluded. -/
namespace FourPhase.Orbit
open Ordinary

def hit (n : Nat) : Nat := if n = rev 10 n then 1 else 0
def hits (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => hits n t + hit (orbit 10 n (t+1))

variable {n : Nat}

theorem detectable (n : Nat) :
    hit (next n) ≤ Triple.mirror (view n) (view (next n)) := by
  unfold hit
  split
  · rename_i h
    have same : dec (next n) = (dec (next n)).reverse := (palindrome (by decide) _).mp h
    have x₀ := column n 0
    have x₁ := column n 1
    have x₂ := column n 2
    have := small (dec (next n)) 0
    have := small (dec (next n)) 1
    have := small (dec (next n)) 2
    rw [show carry (dec n) 0 = 0 by rfl] at x₀
    simp only [show 0+1=1 by decide,show 1+1=2 by decide] at x₀ x₁
    unfold Triple.mirror view Triple.read x y
    rw [←same]
    dsimp
    rw [ite_eq_left (by omega)]
    exact Nat.le_refl _
  · exact Nat.zero_le _

theorem hit_charge (a : 100 ≤ n) :
    (view n).fee ≤ 7 ∧ hit (next n) + 4*δ n + (view (next n)).fee ≤ 2+(view n).fee := by
  have good : (view n).Good := Triple.good (fun _ => ⟨small _ _,small _ _⟩) (leading (by omega))
  have k := Triple.allowance good (show h n 3 ≤ 1 from bit_bound _ _)
  rw [(actual a).1,(actual a).2] at k
  have := detectable n
  omega

theorem hit_bound (a : 100 ≤ n) (t : Nat) :
    hits n t + 4*size (orbit 10 n t) + (view (orbit 10 n t)).fee ≤
      2*t + 4*size n + (view n).fee := by
  induction t with
  | zero => simp [hits,orbit]
  | succ t ih =>
    have v := (hit_charge (big a t)).2
    unfold δ at v
    rw [hits,show orbit 10 n (t+1) = next (orbit 10 n t) by rfl]
    omega

/-- Every t-step decimal orbit with n >= 100 and growth g has at most
    2t-4g+7 positive-time palindrome visits. Quantities are expressed
    without truncated subtraction. -/
theorem visits (a : 100 ≤ n) (t : Nat) :
    hits n t + 4*Ordinary.width 10 (orbit 10 n t) ≤ 2*t + 4*Ordinary.width 10 n + 7 := by
  have := hit_bound a t
  have := (hit_charge a).1
  rw [width,width]
  omega

theorem start :
    size 196 = 3 ∧ (view 196).price = 44 ∧ (view 196).fee = 3 := by
  have d : dec 196 = [6,9,1] := by simp [dec,Coded.digits]
  unfold size view Triple.read x y
  rw [d]
  decide +kernel

/-- A time-uniform finite-prefix statement. Neither inequality settles
    whether 196 has any positive-time palindrome. -/
theorem decimal_196 (t : Nat) :
    misses 196 t + 70*Ordinary.width 10 (orbit 10 196 t) ≤ 35*t + 254 ∧
    hits 196 t + 4*Ordinary.width 10 (orbit 10 196 t) ≤ 2*t + 15 := by
  have := start
  have := hit_bound (n:=196) (by decide) t
  have := estimate (n:=196) (by decide) t
  rw [width]
  omega

#print axioms FourPhase.Orbit.detectable
#print axioms FourPhase.Orbit.hit_bound
#print axioms FourPhase.Orbit.visits
#print axioms FourPhase.Orbit.decimal_196
end FourPhase.Orbit
