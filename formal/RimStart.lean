import RimGroup

/-! Rigidity of the first two radial layers and bounds on the third. -/
namespace Rim.Panel
set_option maxHeartbeats 3500000
variable {b : Int} {g : Nat} (z : Panel b g)

theorem outer (i : Nat) :
    z.q 0 i ≤ b-1 ∧ z.q 0 (i+1) = 2*z.q 0 i+(z.a 1 i).r-(b-1) ∧
    (z.a 1 i).c = 0 ∧ (z.a 1 i).e = 1 ∧ (z.a 1 i).z = z.q 0 (i+1)-1 := by
  have x := z.step 0 i (by have := z.depth; omega)
  have y := (z.step 0 (i+1) (by have := z.depth; omega)).bounds
  rw [z.start, z.lead] at x
  rw [z.start] at y
  exact x.beginning z.size (y.2.2.2.2.2.2.1 rfl)

theorem lower (i : Nat) : b-2 ≤ z.q 0 i := by
  suffices ∀ j k : Nat, z.q 0 k < b-2 → (j:Int) ≤ z.q 0 k by
    by_cases bad : z.q 0 i < b-2
    · have := this b.toNat i bad
      omega
    omega
  intro j
  induction j with
  | zero =>
    intro k _
    have := (z.step 0 k (by have := z.depth; omega)).bounds
    omega
  | succ j ih =>
    intro k hk
    have x := z.outer k
    have y := (z.step 0 k (by have := z.depth; omega)).bounds.2.1
    simp only [Side.ok, Nat.reduceAdd] at y
    have := ih (k+1) (by omega)
    omega

theorem high (i : Nat) (eq : z.q 0 i = b-1) :
    z.q 0 (i+1) = b-1 ∧ (z.a 1 i).r = 0 ∧ (z.a 1 i).z = b-2 := by
  have x := z.outer i
  have y := (z.outer (i+1)).1
  have a := (z.step 0 i (by have := z.depth; omega)).bounds.2.1
  simp only [Side.ok, Nat.reduceAdd] at a
  omega

theorem firstSum (i : Nat) : z.q 0 i = b-2 := by
  have lo := z.lower i
  have hi := (z.outer i).1
  by_cases top : z.q 0 i = b-1
  · obtain ⟨a, _, u⟩ := z.high i top
    obtain ⟨d, r, v⟩ := z.high (i+1) a
    have t := (z.high (i+1+1) d).2.1
    have h := z.step 1 i (by have := z.depth; omega)
    have h' := (z.step 1 (i+1+1) (by have := z.depth; omega)).bounds.2.2.2.2.2.2.1 t
    have w := z.outer (i+1)
    unfold Group at h
    exact False.elim ((z.step 1 (i+1) (by have := z.depth; omega)).noHigh z.size v w.2.2.1 r w.2.2.2.1 (by omega) h')
  omega

theorem first (i : Nat) :
    (z.a 1 i).r = 1 ∧ (z.a 1 i).z = b-3 ∧ (z.a 1 i).c = 0 ∧ (z.a 1 i).e = 1 := by
  have := z.outer i
  have := z.firstSum i
  have := z.firstSum (i+1)
  omega

theorem second (i : Nat) :
    (z.a 2 i).c = 1 ∧ z.f 1 i = (z.a 2 i).e ∧ 0 ≤ (z.a 2 i).z ∧ (z.a 2 i).z < b-1 := by
  obtain ⟨r,u,c,e⟩ := z.first i
  have t := (z.step 1 (i+1) (by have := z.depth; omega)).bounds.2.2.2.2.2.2.2 (z.first (i+1)).1
  exact (z.step 1 i (by have := z.depth; omega)).after z.size u c r e t

def jump (j i : Nat) : Int := z.f j i - (z.a (j+1) i).e
def change (j i : Nat) : Int := (z.a j i).c - (z.a j (i+1)).r + z.jump j i

theorem small (j i : Nat) (hj : j < z.len) :
    -2 ≤ z.change j i ∧ z.change j i ≤ 2 ∧
    z.jump j i - 1 ≤ z.change j i ∧ z.change j i ≤ z.jump j i + 1 := by
  have h := (z.step j i hj).bounds
  have y := (z.step j (i+1) hj).bounds.1
  unfold Side.ok at h y
  unfold change jump
  omega

theorem initial (i : Nat) :
    z.change 0 i = 0 ∧ z.change 1 i = -1 ∧
    0 ≤ z.change 2 i ∧ z.change 2 i ≤ 1 := by
  have h := (z.step 2 i (by have := z.depth; omega)).split z.size
  have t := (z.step 2 i (by have := z.depth; omega)).bounds
  have y := (z.step 2 (i+1) (by have := z.depth; omega)).bounds
  unfold Side.ok at t y
  have := z.first i
  have := z.first (i+1)
  have := z.second i
  unfold change jump
  rw [z.start,z.start,z.lead]
  simp only [Nat.reduceAdd, empty] at *
  omega

end Rim.Panel
