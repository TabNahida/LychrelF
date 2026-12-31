import ShortCycle

namespace DecimalRead.ShortPeriod
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 135000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

theorem constant : Maximum 1 4 := by
  refine ⟨?_,10,0,by decide,by decide,by decide,recorded.mpr (by decide +kernel)⟩
  intro x w n hx hw _ h
  have ok : each 1024 (fun z => !language.testBit z || (z/32 != 0 && z/32 != 31))=true := by
    decide +kernel
  have u := extract ok (show bits x 10<1024 from bounded x _)
  simp only [contains hx,Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne] at u
  have q : bits x 10 / 32 = bits x 5 := Pulse.firstBits x (by decide : 5≤10)
  rw [q] at u
  by_cases le : n≤4
  · exact le
  have f : bits x 5=stamp 1 w 5 := recorded.mp (fun i hi => h i (by omega))
  have a : w=0 ∨ w=1 := by omega
  rcases a with rfl|rfl
  · exact False.elim (u.1 (f.trans (by decide)))
  exact False.elim (u.2 (f.trans (by decide)))

theorem checked3 : each 8 (skip 3 14)=true := by decide +kernel

theorem best3 : Maximum 3 13 :=
  limit (w:=0b001) (x:=1002) checked3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem checked5 : each 32 (skip 5 41)=true := by decide +kernel

theorem best5 : Maximum 5 40 :=
  limit (w:=0b10001) (x:=100000019084039) checked5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem checked6 : each 64 (skip 6 20)=true := by decide +kernel

theorem best6 : Maximum 6 19 :=
  limit (w:=0b000101) (x:=160079690) checked6 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem checked8 : each 256 (skip 8 20)=true := by decide +kernel

theorem best8 : Maximum 8 19 :=
  limit (w:=0b00110001) (x:=1004591) checked8 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem checked10 : each 1024 (skip 10 39)=true := by decide +kernel

theorem best10 : Maximum 10 38 :=
  limit (w:=0b0010101001) (x:=105034903) checked10 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

end DecimalRead.ShortPeriod
