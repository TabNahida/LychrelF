import PhaseWord

/-! The first varying layer has exactly the binary-word denominator.
The high carry bits at that layer must form a nonconstant word. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

namespace Flow
variable (F : Flow a g d m)

theorem downOne (bd : F.Borders) (dep : j<d)
    (den : Den m (F.x j) r) (kill : F.Kills (j+1) n) : r ∣ n := by
  obtain ⟨p,_,gain,_⟩ := F.next bd dep (fun h hx => F.good bd (by omega))
  exact Nat.dvd_trans (Nat.dvd_mul_right ..) (F.ratio dep gain den kill)

theorem forward (dep : j<d) (old : F.Kills j n)
    (start : m ∣ (n:Int)*F.x (j+1) 0) : F.Kills (j+1) n := by
  intro i
  induction i with
  | zero => exact start
  | succ i ih =>
    apply ((F.step j i dep).scale n).pass
    rw [Int.mul_left_comm,Int.mul_add]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_add ih (old i))

end Flow

def Varies (g : Nat) (f : Nat → Int) :=
  (∀ i, bit (f i)) ∧ Cyclic g f ∧ ¬Cyclic 1 f

namespace Rail
variable (v : Rail F)

theorem wordDen (dep : j<d) (pos : 0<j) (turn : F.Turn j 1) :
    Den m (F.x (j+1)) (wordGap a g j (v.f j)) := by
  obtain ⟨r,pr⟩ := denominator F.pos (F.x j)
  have e := F.exact v.borders (Nat.le_of_lt dep) pr turn
  subst r
  refine ⟨wordGapPos F.base F.groups j _,?_,?_⟩
  · apply F.forward dep
    · intro i
      rw [wordGap,Int.natCast_mul,Int.mul_comm (((a-1)^j:Nat):Int),Int.mul_assoc]
      exact Int.dvd_mul_of_dvd_right (pr.kill i)
    · rw [wordGap,Int.natCast_mul,Int.natCast_pow]
      exact (v.wordRatioTest dep pos turn _).mp (Nat.dvd_refl _)
  · intro n kill
    obtain ⟨u,rfl⟩ := F.downOne v.borders dep pr kill
    refine Nat.mul_dvd_mul_left _ ((v.wordRatioTest dep pos turn _).mpr ?_)
    simpa only [Int.natCast_mul,Int.natCast_pow] using kill 0

theorem wordChanges (dep : j<d) (turn : F.Turn j 1) (next : ¬F.Turn (j+1) 1) :
    Varies g (v.f j) := by
  refine ⟨fun i => v.grows _ _ dep,(v.outer _ dep).1,?_⟩
  intro cyc
  have prv := v.repeats (Nat.le_of_lt dep) turn
  have z : Cyclic g (F.x (j+1)) := fun i => F.cyclic _ _ dep
  have rule (i : Nat) : F.x (j+1) (i+1+1)-F.x (j+1) (i+1) =
      (a:Int)*(F.x (j+1) (i+1)-F.x (j+1) i) := by
    have nz := (F.good v.borders dep).2 (by omega)
    rw [Int.mul_sub,v.simple dep nz,v.simple dep nz,prv.x i,prv.r i,cyc (i+1)]
    omega
  have same (i : Nat) : F.x (j+1) (i+1)=F.x (j+1) i := by
    have pa : 0<(a:Int) := by have := F.large; omega
    apply Int.le_antisymm
    · apply regain z F.groups _ i
      intro k h
      have y := Int.mul_pos pa (Int.sub_pos_of_lt h)
      rw [←rule] at y
      omega
    · apply Int.le_of_neg_le_neg
      have u : Cyclic g (fun i => -F.x (j+1) i) := by intro k; dsimp; rw [z k]
      apply regain u F.groups _ i
      intro k h
      have y := Int.mul_neg_of_pos_of_neg pa (show F.x (j+1) (k+1)-F.x (j+1) k<0 by omega)
      rw [←rule] at y
      omega
  apply next
  intro h i le
  by_cases u : h=j+1
  · rw [u]; exact Cong.of_eq (same i)
  · exact turn _ _ (by omega)

end Rail
end Cadence.Uniform
