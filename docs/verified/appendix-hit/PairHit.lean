import PairWidth

/-! The two possible sorts of palindromic output. With unchanged
length every column is carry-free. When the length increases in a
base at least three, all pair sums are zero or b+1. -/
namespace PairRule
variable {b n : Nat} {hb : 1 < b}

def Flat (hb : 1 < b) (n : Nat) := ∀ j, q hb n j < b
def Tall (hb : 1 < b) (n : Nat) := ∀ j, q hb n j = 0 ∨ q hb n j = b+1

theorem flat_of (p : 0 < n) (z : growth hb n = 0) (m : Pal b (next b n)) :
    Flat hb n := by
  have same := (pal_iff hb _).mp m
  have clean (j : Nat) : carry hb n j = 0 ∧ high hb n j = 0 := by
    induction j with
    | zero => exact ⟨rfl,(start hb p).1.trans z⟩
    | succ j ih =>
      have a := column hb n j
      have c := other hb n j
      rw [ih.1] at a
      rw [z,ih.2,Nat.mul_zero,←same,Nat.add_zero j] at c
      have u := bit hb n (j+1)
      rcases (show carry hb n (j+1)=0 ∨ carry hb n (j+1)=1 by omega) with e|e <;>
        rw [e] at a <;> simp only [Nat.mul_zero,Nat.mul_one] at a <;> omega
  intro j
  have u := column hb n j
  rw [(clean j).1,(clean (j+1)).1,Nat.mul_zero] at u
  have := low_small hb (next b n) j
  omega

theorem flat_to (p : 0 < n) (a : Flat hb n) :
    growth hb n = 0 ∧ Pal b (next b n) ∧ x hb (next b n) = q hb n := by
  have no (j : Nat) : carry hb n j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [carry,ih,Nat.add_zero,Nat.div_eq_of_lt (a j)]
  have zero : growth hb n = 0 := (start hb p).1.symm.trans (no _)
  have l : x hb (next b n) = q hb n := by
    funext i
    have u := column hb n i
    rw [no,no,Nat.mul_zero] at u; omega
  refine ⟨zero,(pal_iff hb _).mpr ?_,l⟩
  rw [l]; funext j
  have u := other hb n j
  unfold high at u
  rw [no,no,zero,Nat.mul_zero,Nat.add_zero j] at u
  omega

theorem tall_of (p : 0 < n) (base : 3 ≤ b) (z : growth hb n = 1)
    (m : Pal b (next b n)) :
    Tall hb n ∧ ∀ j, x hb (next b n) j = carry hb n j + high hb n j := by
  have same := (pal_iff hb _).mp m
  have k (j : Nat) (e : x hb (next b n) j = carry hb n j + high hb n j) :
      (q hb n j = 0 ∨ q hb n j = b+1) ∧
        x hb (next b n) (j+1) = carry hb n (j+1) + high hb n (j+1) := by
    have a := column hb n j
    have c := other hb n j
    rw [e] at a
    rw [z,←same] at c
    have u := bit hb n (j+1)
    have v : high hb n j ≤ 1 := bit hb n _
    have w : high hb n (j+1) ≤ 1 := bit hb n _
    have d := low_small hb (next b n) (j+1)
    rcases (show carry hb n (j+1)=0 ∨ carry hb n (j+1)=1 by omega) with l|l <;>
      rcases (show high hb n j=0 ∨ high hb n j=1 by omega) with h|h <;>
      rw [l] at a <;> rw [h] at a c <;>
      simp only [Nat.mul_zero,Nat.mul_one] at a c <;> omega
  have d (j : Nat) : x hb (next b n) j = carry hb n j + high hb n j := by
    induction j with
    | zero => rw [same,(start hb p).2 z,carry,(start hb p).1,z]
    | succ j ih => exact (k j ih).2
  exact ⟨fun j => (k j (d j)).1,d⟩

def flag (hb : 1 < b) (n j : Nat) := if q hb n j = 0 then 0 else 1

theorem tall_carry (a : Tall hb n) (j : Nat) :
    carry hb n (j+1) = flag hb n j := by
  have c := bit hb n j
  rw [carry,flag]
  rcases a j with h|h
  · rw [h,ite_eq_left rfl,Nat.div_eq_of_lt (by omega)]
  · have u : 3 ≤ b := by
      have := low_small hb n j
      have := high_small hb n j
      unfold q at h; omega
    rw [h,ite_eq_right (by omega),show b+1+carry hb n j=1+carry hb n j + b*1 by omega,
        Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega)]

theorem tall_high (a : Tall hb n) (j : Nat) : high hb n j = flag hb n j := by
  by_cases l : j < len hb n
  · have h : q hb n (len hb n-1-j)=q hb n j := by
      unfold q x y len at *
      rw [reflect _ l,reflect _ (by omega),show (Coded.digits hb n).length-1-
          ((Coded.digits hb n).length-1-j)=j by omega,Nat.add_comm]
    rw [high,show len hb n-j=len hb n-1-j+1 by omega,tall_carry a,flag,h]
    rfl
  · have u : q hb n j = 0 := by
      have e : (Coded.digits hb n).length ≤ j := Nat.le_of_not_lt l
      rw [q,x,y,pad _ e,pad _ (by rw [List.length_reverse];exact e)]
    rw [high,show len hb n-j=0 by omega,carry,flag,u,ite_eq_left rfl]

theorem tall_to (p : 0 < n) (a : Tall hb n) :
    growth hb n = 1 ∧ Pal b (next b n) ∧
    ∀ j, x hb (next b n) j = carry hb n j + flag hb n j := by
  have start1 : flag hb n 0 = 1 := by
    have := lead hb p
    rw [flag,ite_eq_right (by unfold q; omega)]
  have z : growth hb n = 1 := (start hb p).1.symm.trans ((tall_high a 0).trans start1)
  have factor (j : Nat) : q hb n j = b*flag hb n j + flag hb n j := by
    unfold flag; rcases a j with h|h
    · rw [h,ite_eq_left rfl,Nat.mul_zero]
    · rw [h,ite_eq_right (by omega),Nat.mul_one]
  have u (j : Nat) : x hb (next b n) j = carry hb n j + flag hb n j := by
    have g := column hb n j
    rw [tall_carry a,factor] at g; omega
  refine ⟨z,(pal_iff hb _).mpr ?_,u⟩
  funext j
  rw [u]
  cases j with
  | zero => rw [carry,start1,(start hb p).2 z]
  | succ j =>
    have g := other hb n j
    rw [z,factor,tall_high a,tall_high a] at g
    rw [tall_carry a]; omega

#print axioms PairRule.flat_of
#print axioms PairRule.flat_to
#print axioms PairRule.tall_of
#print axioms PairRule.tall_carry
#print axioms PairRule.tall_high
#print axioms PairRule.tall_to
end PairRule
