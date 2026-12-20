import StripProgram

/-! Generated exhaustive prefix partition. -/
namespace FourPhase.Strip
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

def part2_0 : Cover := (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 2)) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 2) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved2_0 : check 2 [0,0,0] part2_0 = true := by
  decide +kernel

def part2_1 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved2_1 : check 2 [0,0,1,0,0,0,0,0,0] part2_1 = true := by
  decide +kernel

def part2_2 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved2_2 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0] part2_2 = true := by
  decide +kernel

def part2_3 : Cover := (.branch part2_2 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved2_3 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0] part2_3 = true := by
  rw [part2_3,check,Bool.and_eq_true]
  constructor
  · exact proved2_2
  · decide +kernel

def part2_4 : Cover := (.branch part2_3 (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved2_4 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0] part2_4 = true := by
  rw [part2_4,check,Bool.and_eq_true]
  constructor
  · exact proved2_3
  · decide +kernel

def part2_5 : Cover := (.branch part2_4 (.leaf 3))
theorem proved2_5 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0] part2_5 = true := by
  rw [part2_5,check,Bool.and_eq_true]
  constructor
  · exact proved2_4
  · decide +kernel

def part2_6 : Cover := (.branch part2_5 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved2_6 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0] part2_6 = true := by
  rw [part2_6,check,Bool.and_eq_true]
  constructor
  · exact proved2_5
  · decide +kernel

def part2_7 : Cover := (.branch part2_6 (.leaf 3))
theorem proved2_7 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0,1,0,0] part2_7 = true := by
  rw [part2_7,check,Bool.and_eq_true]
  constructor
  · exact proved2_6
  · decide +kernel

def part2_8 : Cover := (.branch part2_7 (.leaf 3))
theorem proved2_8 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0,1,0] part2_8 = true := by
  rw [part2_8,check,Bool.and_eq_true]
  constructor
  · exact proved2_7
  · decide +kernel

def part2_9 : Cover := (.branch part2_8 (.leaf 3))
theorem proved2_9 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0,1] part2_9 = true := by
  rw [part2_9,check,Bool.and_eq_true]
  constructor
  · exact proved2_8
  · decide +kernel

def part2_10 : Cover := (.branch (.branch (.leaf 3) (.leaf 3)) part2_9)
theorem proved2_10 : check 2 [0,0,1,0,0,0,0,0,1,0,0,0] part2_10 = true := by
  rw [part2_10,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved2_9

def part2_11 : Cover := (.branch part2_10 (.leaf 3))
theorem proved2_11 : check 2 [0,0,1,0,0,0,0,0,1,0,0] part2_11 = true := by
  rw [part2_11,check,Bool.and_eq_true]
  constructor
  · exact proved2_10
  · decide +kernel

def part2_12 : Cover := (.branch part2_11 (.leaf 3))
theorem proved2_12 : check 2 [0,0,1,0,0,0,0,0,1,0] part2_12 = true := by
  rw [part2_12,check,Bool.and_eq_true]
  constructor
  · exact proved2_11
  · decide +kernel

def part2_13 : Cover := (.branch part2_12 (.leaf 3))
theorem proved2_13 : check 2 [0,0,1,0,0,0,0,0,1] part2_13 = true := by
  rw [part2_13,check,Bool.and_eq_true]
  constructor
  · exact proved2_12
  · decide +kernel

def part2_14 : Cover := (.branch part2_1 part2_13)
theorem proved2_14 : check 2 [0,0,1,0,0,0,0,0] part2_14 = true := by
  rw [part2_14,check,Bool.and_eq_true]
  constructor
  · exact proved2_1
  · exact proved2_13

def part2_15 : Cover := (.branch part2_14 (.leaf 3))
theorem proved2_15 : check 2 [0,0,1,0,0,0,0] part2_15 = true := by
  rw [part2_15,check,Bool.and_eq_true]
  constructor
  · exact proved2_14
  · decide +kernel

def part2_16 : Cover := (.branch part2_15 (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 2)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved2_16 : check 2 [0,0,1,0,0,0] part2_16 = true := by
  rw [part2_16,check,Bool.and_eq_true]
  constructor
  · exact proved2_15
  · decide +kernel

def part2_17 : Cover := (.branch part2_16 (.leaf 3))
theorem proved2_17 : check 2 [0,0,1,0,0] part2_17 = true := by
  rw [part2_17,check,Bool.and_eq_true]
  constructor
  · exact proved2_16
  · decide +kernel

def part2_18 : Cover := (.branch part2_17 (.leaf 3))
theorem proved2_18 : check 2 [0,0,1,0] part2_18 = true := by
  rw [part2_18,check,Bool.and_eq_true]
  constructor
  · exact proved2_17
  · decide +kernel

def part2_19 : Cover := (.branch part2_18 (.leaf 3))
theorem proved2_19 : check 2 [0,0,1] part2_19 = true := by
  rw [part2_19,check,Bool.and_eq_true]
  constructor
  · exact proved2_18
  · decide +kernel

def part2_20 : Cover := (.branch part2_0 part2_19)
theorem proved2_20 : check 2 [0,0] part2_20 = true := by
  rw [part2_20,check,Bool.and_eq_true]
  constructor
  · exact proved2_0
  · exact proved2_19

def part2_21 : Cover := (.branch part2_20 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 0) (.leaf 0)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved2_21 : check 2 [0] part2_21 = true := by
  rw [part2_21,check,Bool.and_eq_true]
  constructor
  · exact proved2_20
  · decide +kernel

theorem complete2 : ∃ tree, check 2 [letter 2] tree = true :=
  ⟨part2_21,proved2_21⟩

#print axioms FourPhase.Strip.complete2
end FourPhase.Strip
