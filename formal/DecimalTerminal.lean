import Init

/-!
Incoming scores for a sequence of cuts followed by four complete rounds.
The finite tables certify the one-step inequalities and the terminal test.
This induction works for any number of earlier steps and any starting width.
-/
namespace DecimalTerminal

/-- The terminal test uses an outgoing upper bound, then exhausts every
case left strictly between the minimum and the incoming requirement. -/
theorem terminal {p m M W score needed : Int} (large : M ≤ m)
    (tight : M = m → W ≤ 0) (future : needed ≤ p*m+score)
    (excluded : M < m → p*(m-M) < W → needed ≤ p*m+score → False) :
    W ≤ p*(m-M) := by
  by_cases h : M = m
  · have := tight h
    rw [h,Int.sub_self,Int.mul_zero];omega
  · exact Int.le_of_not_gt (fun high => excluded (by omega) high future)

structure Scores (α : Type) where
  price : Int
  nonnegative : 0 ≤ price
  value : α → Int

namespace Scores
variable {α : Type} (s : Scores α)

/-- The arc bound is computed before the unknown middle is filled.
The actual width loss may be larger than the predicted loss. -/
inductive Walk : α → Int → α → Int → Int → Prop
  | done {x m} : Walk x m x m 0
  | move {x y z : α} {m n u a b l : Int}
      (loss : n+l ≤ m)
      (transfer : s.value x + a - s.price*l ≤ s.value y)
      (rest : Walk y n z u b) : Walk x m z u (a+b)

theorem accumulate {x y : α} {m n fee : Int} (path : s.Walk x m y n fee) :
    s.value x + fee + s.price*n ≤ s.value y + s.price*m := by
  induction path with
  | done => simp
  | move loss transfer rest ih =>
    have h := Int.mul_le_mul_of_nonneg_left loss s.nonnegative
    rw [Int.mul_add] at h
    omega

theorem bound {x y : α} {m n M fee : Int}
    (start : 0 ≤ s.value x) (path : s.Walk x m y n fee)
    (last : s.value y ≤ s.price*(n-M)) :
    fee + s.price*M ≤ s.price*m := by
  have h := s.accumulate path
  rw [Int.mul_sub] at last
  omega

end Scores

theorem eleven {R m r : Int} (width : m ≤ r)
    (charge : 4*(11*(R-4))+11*25 ≤ 11*m) : 4*R+9 ≤ r := by omega

theorem strict {R m r : Int} (width : m ≤ r)
    (charge : 4*(11*(R-4))+11*25 < 11*m) : 4*R+10 ≤ r := by omega

theorem weighted {R m r paid D : Int} (width : m ≤ r) (tail : D ≤ paid+4)
    (charge : 4*(11*(R-4))+11*paid+11*25 ≤ 11*m) :
    4*R+D+5 ≤ r := by omega

theorem twelve {R m r : Int} (width : m ≤ r)
    (charge : 12*(R-4)+12*19 ≤ 12*m) : R+15 ≤ r := by omega

#print axioms terminal
#print axioms Scores.accumulate
#print axioms Scores.bound
#print axioms eleven
#print axioms strict
#print axioms weighted
#print axioms twelve
end DecimalTerminal
