import NinePower
import PaddedLevels

/-! From time 9 onward the entire orbit equals that of two spaced
copies of 196, even after they start to interact. Comparison with one
copy instead needs an explicit bound on its width. -/
namespace Nine
open Coded (value lead)
open Ordinary (orbit rev)
open PellMiddle
open PellLengths (match196 avoids)
open DecimalDelay.Padded196 (Clear start)
open Separated (twin)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {w : W} {g i L k t x r : Nat}

theorem before_nine (h : early t x) (l : i<t) :
    orbit 10 x i ≠ rev 10 (orbit 10 x i) := by
  induction t generalizing i x with
  | zero => omega
  | succ t ih =>
    cases i with
    | zero => exact h.1
    | succ i => rw [shift]; exact ih h.2 (by omega)

theorem nine : orbit 10 196 9 = 10755470 ∧ early 9 196 := by
  simp only [early]
  decide +kernel

theorem together (a : reaches g w) (l : 9 ≤ i) :
    orbit 10 (value w) i = orbit 10 (twin 10 196 (g+8)) i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  induction d with
  | zero =>
    have size : PellFront.W (orbit 10 196 9)=8 := by rw [nine.1]; decide +kernel
    rw [a.2.2,Separated.twin_orbit ten (by decide : 0 < 196)
          (show PellFront.W (orbit 10 196 9) ≤ g+8 by omega) (Nat.le_refl 9),
        nine.1,target,twin,Nat.mul_add,Nat.mul_one]
  | succ d ih =>
    rw [← Nat.add_assoc,orbit,orbit.eq_2 10 (twin 10 196 (g+8)),ih (by omega)]

theorem sync (a : reaches g w) (i : Nat) :
    orbit 10 (value w) i = rev 10 (orbit 10 (value w) i) ↔
      orbit 10 (twin 10 196 (g+8)) i = rev 10 (orbit 10 (twin 10 196 (g+8)) i) := by
  by_cases l : 9 ≤ i
  · rw [together a l]
  have size : PellFront.W (orbit 10 196 9)=8 := by rw [nine.1]; decide +kernel
  rw [(Separated.twin_preserves ten (by decide : 0 < 196)
    (show PellFront.W (orbit 10 196 9) ≤ g+8 by omega) (show i ≤ 9 by omega)).2.2]
  exact iff_of_false (before_nine a.2.1 (by omega)) (before_nine nine.2 (by omega))

theorem compare (a : reaches g w) (room : PellFront.W (orbit 10 196 r) ≤ g+8) :
    match196 r w := by
  refine ⟨a.1,?_⟩
  intro j h
  exact (sync a j).trans (Separated.twin_preserves ten (by decide : 0 < 196) room h).2.2

def ready (L : Nat) := 41 ≤ L ∨ (33 ≤ L ∧ L%2=1) ∨ L=29
def gap (L : Nat) := L-11-L%2
def exponent (L : Nat) := if L%2=0 then 123*L/200-8 else 121*L/200-8

theorem combine (e : evenResult) (o : oddResult) (s : 58 ≤ L ∨ (45 ≤ L ∧ L%2=1)) :
    10^exponent L ≤ tally L (reaches (gap L)) := by
  by_cases p : L%2=0
  · let n := L/2-29
    have t := e n
    rw [show 58+2*n=L by unfold n; omega,show 47+2*n=gap L by unfold gap n; omega] at t
    simpa [exponent,p] using t
  · let n := L/2-22
    have t := o n
    rw [show 45+2*n=L by unfold n; omega,show 33+2*n=gap L by unfold gap n; omega] at t
    simpa [exponent,p] using t

def bound (L : Nat) := 10^exponent L ≤ tally L (reaches (gap L))

theorem repeated (h : bound L)
    (room : PellFront.W (orbit 10 196 r) ≤ L-3-L%2) :
    10^exponent L ≤ tally L (match196 r) := by
  apply Nat.le_trans h
  apply PellLengths.mono
  exact fun _ _ a => compare a (by unfold gap; omega)

theorem padded (h : bound L) (s : ready L)
    (size : 2*k+6 ≤ L) (ok : Clear k t) : 10^exponent L ≤ tally L (avoids t) := by
  apply Nat.le_trans h
  apply PellLengths.mono
  intro w _ a
  refine ⟨a.1,?_⟩
  intro j h
  by_cases l : 9 ≤ j
  · let m := (L-6)/2
    obtain ⟨v,f⟩ := DecimalDelay.Padded196.reframe (show k ≤ m by unfold m; omega) []
    have d : start k v = twin 10 196 (gap L+8) := by
      unfold ready at s
      rw [f,DecimalDelay.Padded196.formula]
      simp [twin,value,Coded.fromLow,show 2*m+3=gap L+8 by unfold m gap; omega]
    rw [together a l,← d]
    exact ok v j (by omega) h
  · exact before_nine a.2.1 (by omega)

end Nine
