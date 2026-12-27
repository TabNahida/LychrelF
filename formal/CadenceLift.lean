import CadenceTurn

/-! Turn a finite carry sheet into a base-independent contrast.
Multiply all rational slopes through by one common denominator. -/
namespace Cadence
set_option maxHeartbeats 4500000

variable {g d : Nat} {R : Rhythm g} {b : Int}

namespace Record
variable (u : Record R)

def num : Nat → Nat → Int
  | 0, _ => 0
  | j+1, i => R.lift (fun k => R.D^j*u.L j (k%g) - R.a k*num j k) i

theorem recur (j i : Nat) : u.num j (i+g) = u.num j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [num,num]
    apply R.loop
    intro k
    rw [R.turn, ih, Nat.add_mod_right]

theorem next (j i : Nat) :
    u.num (j+1) (i+1) = R.a i*(u.num (j+1) i + R.D*u.num j i) -
      R.D^(j+1)*u.L j (i%g) := by
  let f := fun k => R.D^j*u.L j (k%g) - R.a k*u.num j k
  have loop (k : Nat) : f (k+g) = f k := by
    unfold f
    rw [R.turn,u.recur,Nat.add_mod_right]
  have h := R.transfer loop i
  change R.a i*u.num (j+1) i-u.num (j+1) (i+1) =
    R.D*(R.D^j*u.L j (i%g)-R.a i*u.num j i) at h
  rw [Int.pow_succ]
  grind

def slope (d j i : Nat) := R.D^(d-j)*u.num j i

theorem advance {j : Nat} (h : j < d) (i : Nat) :
    u.slope d (j+1) (i+1) = R.a i * (u.slope d (j+1) i + u.slope d j i)
      - R.D^d*u.L j (i%g) := by
  unfold slope
  have e : R.D^(d-j) = R.D^(d-(j+1))*R.D := by
    rw [← Int.pow_succ]
    congr 1
    omega
  have f : R.D^d = R.D^(d-(j+1))*R.D^(j+1) := by
    rw [← Int.pow_add,Nat.sub_add_cancel h]
  rw [u.next,e,f]
  grind

def contrast (p : 0 < d) : Contrast R (R.D^d) d where
  gap := Int.pow_pos R.large
  depth := p
  x := u.slope d
  cycle j i := by unfold slope; rw [u.recur]
  root i := by simp [slope,num]
  first i := by
    have h := u.advance p i
    rw [u.first,Int.mul_one,show u.slope d 0 i = 0 by simp [slope,num],Int.add_zero] at h
    exact h
  advance j i h := by
    rw [u.advance h i]
    refine ⟨-u.L j (i%g),?_⟩
    rw [Int.mul_neg]
    omega

end Record

namespace Readout
variable {u : Record R} (p : Readout u b d)

theorem periodic {j : Nat} (h : j < d) (i : Nat) :
    p.z (j+1) (i+1) = R.a i*(p.z (j+1) i+p.z j i) +
      u.K j (i%g)-b*u.L j (i%g) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < g
    · rw [Nat.mod_eq_of_lt hi]
      exact p.step j i h
    · have e := R.pos
      have ok := ih (i-g) (by omega)
      generalize k : i-g = t at ok
      rw [show i=t+g by omega,show t+g+1=t+1+g by omega,p.cycle,p.cycle,p.cycle,
          R.turn,Nat.add_mod_right,ok]

def residue (j i : Nat) := R.D^d*p.z j i - b*u.slope d j i

theorem residual {j : Nat} (h : j < d) (i : Nat) :
    p.residue (j+1) (i+1) = R.a i*(p.residue (j+1) i+p.residue j i) +
      R.D^d*u.K j (i%g) := by
  unfold residue
  rw [p.periodic h i,u.advance h i]
  grind

theorem cycleResidue (j i : Nat) : p.residue j (i+g) = p.residue j i := by
  unfold residue Record.slope
  rw [p.cycle,u.recur]

end Readout
end Cadence
