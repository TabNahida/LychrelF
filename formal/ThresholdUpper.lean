import ThresholdGroup

/-! An adjustable bound. The coefficient 900 is for 90 leading choices and at most 10 central digits. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

def allowance (B n k S E M : Nat) :=
  B^n*(6^k*E) ≤ B^n*(4*5^k*S)+6^k*(B^k*M)

theorem one (h : stable P) (e : ∃ z, v=middle z) (a : q≤18) (g : qs∈profiles n) (p : 0<B) :
    allowance B n k (group P q qs v) (group (hit P) q qs v) ((firstPairs q).length * load B qs) := by
  have l := listed g
  unfold allowance
  rcases Nat.le_total k (rank qs) with big|small
  · have legal : legal (q::qs) := by
      intro i m
      rcases List.mem_cons.mp m with rfl|r
      · exact a
      exact l.1 _ r
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (many_splits h e legal big))
  have f := few_splits q P v p small
  rw [l.2] at f
  apply Nat.le_add_left_of_le
  rw [Nat.mul_left_comm (B^n),Nat.mul_left_comm (B^k),←Nat.mul_assoc (firstPairs q).length]
  exact Nat.mul_le_mul_left _ f

theorem collect {α : Type} (ls : List α) (s e m : α → Nat)
    (h : ∀ a∈ls, allowance B n k (s a) (e a) (m a)) :
    allowance B n k (add ls s) (add ls e) (add ls m) := by
  unfold allowance
  simp only [←left,←add_sum]
  exact add_le fun a i => h a i

theorem group_bound (h : stable P) (a : q≤18) (p : 0<B) (n k r : Nat) :
    allowance B n k
      (add (centers r) (fun v => add (profiles n) (fun qs => group P q qs v)))
      (add (centers r) (fun v => add (profiles n) (fun qs => group (hit P) q qs v)))
      ((centers r).length * ((firstPairs q).length * (2*B+98)^n)) := by
  rw [←total,←left (profiles n),←add_const (centers r)]
  exact collect _ _ _ _ fun v m => collect _ _ _ _ fun qs i => one h (short_centers m) a i p

theorem upper (h : stable P) (pos : ∀ w, P w → 0<lead w) (p : 0<B)
    (n k : Nat) (small : r≤1) :
    allowance B n k (tally (2*n+2+r) P) (tally (2*n+2+r) (hit P)) (900*(2*B+98)^n) := by
  rw [←grouped_positive n r small P pos,←grouped_positive n r small (hit P) (fun w i => pos w i.1)]
  have z := collect alphabet _ _ _ (fun q m => group_bound h
    (show q≤18 by have := List.mem_range.mp m;omega) p n k r)
  have a : add alphabet (fun q => (firstPairs q).length) = 90 := by decide +kernel
  rw [left alphabet,right alphabet,a] at z
  have c : (centers r).length ≤ 10 := by unfold centers;split <;> simp
  unfold allowance at *
  refine Nat.le_trans z (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ ?_)))
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms upper
end DecimalThreshold
