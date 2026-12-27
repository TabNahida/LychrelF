import CadenceFold

/-! Numerator growth when the initial denominator contains more copies
of an odd prime than the number of growth rows. -/
namespace Cadence
set_option maxHeartbeats 4500000
variable {g : Nat} {R : Rhythm g}

structure Scale (R : Rhythm g) (p G J : Int) where
  r : Int
  S : Int
  count : (g:Int) = G*r
  turn : R.D = G*S
  enough : p*J ∣ S
  first : ∃ w, R.A 0 = J*w ∧ UnitAt p w
  strip : UnitAt p r
  near : Pascal.Near p S G g

namespace Scale
variable {p G J : Int} (s : Scale R p G J) (u : Record R)

include s

theorem tail (n : Nat) : p*(J*G^(n+1)) ∣ R.D^(n+1) := by
  obtain ⟨v,hv⟩ := s.enough
  rw [s.turn,Int.mul_pow]
  refine ⟨s.S^n*v,?_⟩
  rw [Int.pow_succ s.S]
  grind

theorem higher (n : Nat) (y : Pascal.Row)
    (h : ∀ j, j ≤ n → u.line 0 j = J*G^j*y j) (unit : UnitAt p (y n)) :
    ∃ w, u.line 0 (n+1) = J*G^(n+1)*w ∧ UnitAt p w := by
  obtain ⟨a,ha⟩ := Pascal.leading s.near s.count y h
  rw [←s.turn] at ha
  obtain ⟨z,hz⟩ := u.folded (n+1) 0
  rw [ha,Int.pow_succ R.D (n+1)] at hz
  let b := s.r*y n + p*a
  have eq : u.line 0 (n+1) + R.B*(J*G^(n+1))*b = R.D^(n+1)*z := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt R.large)
    unfold b
    rw [Int.mul_add]
    calc
      _ = R.D*u.line 0 (n+1) + R.B*(R.D*(J*G^(n+1))*(s.r*y n+p*a)) := by ac_rfl
      _ = _ := by rw [hz]; ac_rfl
  obtain ⟨v,hv⟩ := s.tail n
  refine ⟨p*v*z - R.B*b,?_,?_⟩
  · rw [hv] at eq
    grind
  · apply (s.strip.times unit).congruent
    have hd : p ∣ R.D := by
      obtain ⟨t,e⟩ := s.enough
      refine ⟨G*J*t,?_⟩
      rw [s.turn,e]
      ac_rfl
    obtain ⟨t,e⟩ := hd
    refine ⟨v*z-R.B*a-t*(s.r*y n),?_⟩
    unfold b
    unfold Rhythm.D at e
    grind

theorem factor (n : Nat) :
    ∃ w, u.num (n+1) 0 = J*G^n*w ∧ UnitAt p w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [u.startNum,Int.pow_zero,Int.mul_one]
      exact s.first
    | succ n =>
      let y := fun j => if hj : j < n+1 then Classical.choose (ih j hj) else 0
      have hv (j : Nat) (hj : j ≤ n) : u.line 0 j = J*G^j*y j ∧ UnitAt p (y j) := by
        unfold y
        rw [dite_eq_left (show j<n+1 by omega)]
        exact Classical.choose_spec (ih j (by omega))
      exact s.higher u n y (fun j l => (hv j l).1) (hv n (Nat.le_refl _)).2

end Scale
end Cadence
