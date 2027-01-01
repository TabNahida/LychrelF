import ThresholdBinomial

/-! The exact threshold for a vanishing proportion of nonroots, stated with integer quantifiers only. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

def exceeds (f : Nat → Nat) := ∀ c k, ∃ N, ∀ n, N≤n → c*2^n*n^k≤f n

def vanishes (r : Nat) (f : Nat → Nat) :=
  ∀ a : Nat, ∃ N, ∀ n, N≤n → ∀ P : W → Prop, stable P → (∀ w, P w → 0<lead w) →
    f n≤tally (2*n+2+r) P → a*tally (2*n+2+r) (hit P)≤tally (2*n+2+r) P

theorem exponential (k : Nat) : (5+k)*5^k≤5*6^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ 6]
    have d := Nat.mul_le_mul_right (5^k) (show (5+k+1)*5≤6*(5+k) by omega)
    rw [Nat.mul_assoc 6] at d
    rw [←Nat.mul_assoc,Nat.mul_right_comm,←Nat.mul_assoc 5]
    omega

theorem fraction {a : Nat} (k : Nat) (gain : 8*a*5^k≤6^k)
    (bound : 6^k*E≤4*5^k*S+6^k*(1800*2^n*(98*n)^k))
    (lots : (2*a*1800*98^k)*2^n*n^k≤S) : a*E≤S := by
  have x : 2*a*(4*5^k*S)≤6^k*S := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ gain)
    rw [show 8=2*4 by decide];ac_rfl
  have y : 2*a*(6^k*(1800*2^n*(98*n)^k))≤6^k*S := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left _ lots)
    rw [Nat.mul_pow 98 n];ac_rfl
  have b := Nat.mul_le_mul_left (2*a) bound
  rw [Nat.mul_add] at b
  have d := Nat.le_trans b (Nat.add_le_add x y)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<6) (n:=k))
  have e : 2*a*(6^k*E)=2*(6^k*(a*E)) := by ac_rfl
  omega

theorem sufficient {f : Nat → Nat} (p : exceeds f) (sm : r≤1) : vanishes r f := by
  intro a
  let k := 40*a
  have gain : 8*a*5^k≤6^k := by
    have h := exponential k
    have d := Nat.mul_le_mul_right (5^k) (show 5*(8*a)≤5+k by unfold k;omega)
    rw [Nat.mul_assoc] at d
    omega
  obtain ⟨u,base⟩ := p (2*a*1800*98^k) k
  refine ⟨u+1,?_⟩
  intro n h P s l z
  exact fraction k gain (polynomial s l (by omega) k sm) (Nat.le_trans (base n (by omega)) z)

theorem necessary {f : Nat → Nat} (p : vanishes r f) (sm : r≤1) : exceeds f := by
  intro c k
  obtain ⟨t,cap⟩ := p (4*3^(k+1)+1)
  refine ⟨t+2*(k+3)+c*2^(k+3)*factor (k+1),?_⟩
  intro n g
  have enough := dominates c k n (by omega) (by omega)
  have m := adequate (n-2) (k+1) r
  have b := cap n (by omega) _ m.1 (fun w z => (m.2 w z).1)
  have rows := lower (n-2) (k+1) r sm
  rw [show 2*(n-2)+6+r=2*n+2+r by omega] at rows
  rw [rows.2,rows.1,Nat.succ_mul (4*3^(k+1)),Nat.mul_comm (4*3^(k+1))] at b
  let z := pick (n-2) (k+1)*2^(n-2-(k+1))
  have l : z ≤ z*(4*3^(k+1)) := Nat.le_mul_of_pos_right z
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  unfold z at l
  omega

theorem threshold (r : Nat) (sm : r≤1) (f : Nat → Nat) :
    vanishes r f ↔ exceeds f :=
  ⟨fun p => necessary p sm,fun p => sufficient p sm⟩

#print axioms threshold
end DecimalThreshold
