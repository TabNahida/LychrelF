import LookTen

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Follow three pairs for five steps, then the ordinary two-pair masks. -/
def refined : Nat → Nat → Nat → Nat → Nat
  | 0,a,b,_ => possible mid 4 1 a b
  | n+1,a,b,c =>
    let go := fun i =>
      let h := up c i
      refined n (one a (up b h)) (two a b h) (three a b c i) <<< (up a (up b h)*2^(5+n))
    go 0 ||| go 1

theorem refine_true (hx : 0<x) (n : Nat) :
    (refined n (A x) (B x) (C x)).testBit (bits x (5+n)) = true := by
  induction n generalizing x with
  | zero => exact covers middle hx 1
  | succ n ih =>
    have v := ih (pos hx)
    rw [stepA hx,stepB hx,stepC hx,(highEq x 1 hx).1,(highEq x 2 hx).1] at v
    have u : G x=up (A x) (up (B x) (up (C x) (upper ten x 3))) := by
      rw [G,(highEq x 0 hx).1,(highEq x 1 hx).1,(highEq x 2 hx).1]
      rfl
    rw [refined,show bits x (5+(n+1)) = G x*2^(5+n)+bits (T x) (5+n) by rfl,
        u,Nat.testBit_or,Bool.or_eq_true]
    rcases Middle.bit ten (n:=x) (j:=3) with e|e
    · left
      rw [e,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,Bool.and_eq_true]
      rw [e] at v
      exact ⟨decide_eq_true (Nat.le_add_right _ _),v⟩
    · right
      rw [e,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,Bool.and_eq_true]
      rw [e] at v
      exact ⟨decide_eq_true (Nat.le_add_right _ _),v⟩

def rulesOut (a b c : Nat) :=
  let v := refined 5 a b c
  !(v.testBit 656 || v.testBit 663)

theorem last_check : each 2 (fun i => each 19 (fun b =>
    !(focus (14+i) b) || each 19 (rulesOut (14+i) b))) = true := by decide +kernel

theorem contains (p : 0<x) : language.testBit (bits x 10)=true := by
  by_cases neg : language.testBit (bits x 10)=true
  · exact neg
  have neg : language.testBit (bits x 10)=false := Bool.eq_false_iff.mpr neg
  exfalso
  have t := extract only_two (show bits x 10<1024 from bounded x 10)
  have err : bits x 10=656 ∨ bits x 10=663 := by
    simpa [suspect,weak p,neg] using t
  have s := focus_case p err
  have range : 14≤A x ∧ A x<16 := by
    have f := s
    simp [focus] at f
    omega
  have u := extract (extract last_check (show A x-14<2 by omega)) (show B x<19 from qBound x _)
  rw [Nat.add_sub_of_le range.1,s] at u
  have f := extract (f:=rulesOut (A x) (B x)) u (show C x<19 from qBound x _)
  have r := refine_true p 5
  change (refined 5 (A x) (B x) (C x)).testBit (bits x 10)=true at r
  rcases err with e|e <;> rw [e] at r <;> simp [rulesOut,r] at f

theorem ten_count : ((List.range 1024).filter language.testBit).length = 208 := by decide +kernel

end DecimalRead
