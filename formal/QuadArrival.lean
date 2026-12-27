import QuadThird

/-! Repeated literal layers at every depth, and an example meeting the second bound. -/
namespace Quaternary
open Coded Middle Shift Slow
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
variable {n k j : Nat}

def offset : Nat → Nat
  | 0 => 0
  | 1 => 9
  | _ => 11

def due (k : Nat) := 14*(k/3)+offset (k%3)

theorem cycleBound (k : Nat) : Bound (3*k) (14*k) := by
  induction k with
  | zero => exact noneYet
  | succ k ih =>
    rw [show 3*(k+1)=3+3*k by omega,show 14*(k+1)=14*k+14 by omega]
    exact threeByFourteen.add ih

theorem dueBound (k : Nat) : Bound k (due k) := by
  have b : Bound (k%3) (offset (k%3)) := by
    rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with h|h|h <;> rw [h]
    · exact noneYet
    · exact firstBound
    · exact twoByEleven
  have q : Bound (k%3+3*(k/3)) (14*(k/3)+offset (k%3)) := b.add (cycleBound (k/3))
  rw [show k%3+3*(k/3)=k by omega] at q
  intro w h
  exact q h

theorem grows (k : Nat) : due k < due (k+1) := by
  unfold due
  rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with h|h|h
  · rw [h,show (k+1)%3=1 by omega,offset,offset] <;> omega
  · rw [h,show (k+1)%3=2 by omega,offset,offset] <;> omega
  · rw [h,show (k+1)%3=0 by omega,offset,offset] <;> omega

theorem literal (a : Regime base 2 n) (l : due k≤j) :
    ∃ x, sample 4 2 n j=num 0 (pads x k) := by
  obtain ⟨w,e,h⟩ := track a
  cases k with
  | zero => exact ⟨w j,e j⟩
  | succ k =>
    have g := grows k
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨x,f⟩ := actual (((dueBound k) h).keep h (show due k≤j by omega))
        (h j) (((dueBound (k+1)) h).keep h l)
      exact ⟨x,(e _).trans (congrArg (num 0) f)⟩

theorem repeated (a : Regime base 2 n) :
    ∀ j, ∃ x, atTime 4 n (j*3)=num 0 (pads x (3*(j/14))) := by
  intro j
  apply literal a
  unfold due
  rw [show 3*(j/14)%3=0 by omega,offset]
  omega

theorem enter (size : 4≤width base n)
    (initial : ∀ i : Fin k, Held base (sample 4 2 n i.val) 2)
    (success : Test base 2 1 (sample 4 2 n k)) : Regime base 2 n := by
  refine ⟨size,fun i => ?_⟩
  by_cases l : i<k
  · exact initial ⟨i,l⟩
  have h := (success.regime (by decide)).2 (i-k)
  unfold sample at h ⊢
  rw [← sum,show k*(2+1)+(i-k)*(2+1)=i*(2+1) by omega] at h
  exact h

def secondSeed := 22511981363720587770864

theorem secondExample : Regime base 2 secondSeed := by
  apply enter (k:=11)
  · decide +kernel
  · unfold Held;decide +kernel
  · unfold Test Match;decide +kernel

theorem divisible (x : Tape) (k : Nat) : num 0 (pads x k) % 4^(k+2)=0 := by
  have multiple (k) : ∃ z, value (pads x k)=z*4^k := by
    induction k with
    | zero => exact ⟨_,by rw [Nat.pow_zero,Nat.mul_one,pads]⟩
    | succ k ih =>
      obtain ⟨z,e⟩ := ih
      refine ⟨3*4^(x.length+k)+z,?_⟩
      rw [pads,pad,frameVal,show (0:Digit).val=0 by rfl,show (3:Digit).val=3 by rfl,
        padsLen,e,Nat.add_zero,Nat.pow_succ (4:Nat) k,← Nat.mul_assoc,Nat.add_mul,
        show x.length+2*k=x.length+k+k by omega,Nat.pow_add 4 (x.length+k),← Nat.mul_assoc,Nat.add_mul,Nat.add_mul]
  obtain ⟨z,e⟩ := multiple k
  change ((4*4^(pads x k).length+value (pads x k))*16+0)%4^(k+2)=0
  rw [e,padsLen,Nat.add_zero,show x.length+2*k=x.length+k+k by omega,
    Nat.pow_add 4 (x.length+k),← Nat.mul_assoc,← Nat.add_mul,
    Nat.mul_assoc,Nat.pow_add 4 k 2]
  exact Nat.mul_mod_left _ _

theorem secondSharp : width base secondSeed=38 ∧ Lychrel base secondSeed ∧
    (∀ i, i<11 → ∀ x, sample 4 2 secondSeed i ≠ num 0 (pads x 2)) ∧
    (∃ x, sample 4 2 secondSeed 11=num 0 (pads x 2)) := by
  have v : ∀ i : Fin 11, sample 4 2 secondSeed i.val % 4^4 ≠ 0 := by decide +kernel
  refine ⟨by decide +kernel,secondExample.strict (by decide),?_,literal secondExample (by decide)⟩
  intro i l x e
  exact v ⟨i,l⟩ (by change sample 4 2 secondSeed i % _ = _;rw [e,divisible])

#print axioms literal
#print axioms secondSharp
end Quaternary
