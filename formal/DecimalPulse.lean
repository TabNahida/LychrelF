import PulseC1
import PulseWord

namespace DecimalRead.Pulse
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

theorem exactTwo : Exact 2 0b01 2 := by
  refine ⟨short (by decide +kernel), 29, 1, ?_⟩
  unfold Visit
  decide +kernel

theorem lateTwo : Late 2 0b01 2 :=
  later (j:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem exactFour : Exact 4 0b0001 6 := by
  refine ⟨short (by decide +kernel), 29, 3, ?_⟩
  unfold Visit
  decide +kernel

theorem lateFour : Late 4 0b0001 6 :=
  later (j:=3) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem exactEleven : Exact 11 0b00001110001 6 := by
  refine ⟨short (by decide +kernel), 29, 6, ?_⟩
  unfold Visit
  decide +kernel

theorem lateEleven : Late 11 0b00001110001 6 :=
  later (j:=6) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem exactA : Exact 53 0b00001010100101010010100010001010100100111000011100011 44 := by
  refine ⟨rule (v:=19045778918037) (by decide +kernel) (fun _ hx h d => blockA hx h d), 202200202909009909, 24, ?_⟩
  unfold Visit
  decide +kernel

theorem lateA : Late 53 0b00001010100101010010100010001010100100111000011100011 10 :=
  later (j:=24) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem exactB : Exact 53 0b00010101001010101010101010101001001010101001010100101 17 := by
  refine ⟨rule (v:=141909) (by decide +kernel) (fun _ hx h d => blockB hx h d), 2009, 52, ?_⟩
  unfold Visit
  decide +kernel

theorem lateB : Late 53 0b00010101001010101010101010101001001010101001010100101 10 :=
  later (j:=52) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem exactThirtyFour : Exact 34 0b0001010101001001010101001010100101 12 := by
  refine ⟨rule (v:=4436) (by decide +kernel) (fun _ hx h d => blockC hx h d), 29, 33, ?_⟩
  unfold Visit
  decide +kernel

theorem lateThirtyFour : Late 34 0b0001010101001001010101001010100101 12 :=
  later (j:=33) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem exactTwentyOne : Exact 21 0b001001010101001010101 3 := by
  refine ⟨short (by decide +kernel), 29, 2, ?_⟩
  unfold Visit
  decide +kernel

theorem lateTwentyOne : Late 21 0b001001010101001010101 3 :=
  later (j:=2) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end DecimalRead.Pulse
