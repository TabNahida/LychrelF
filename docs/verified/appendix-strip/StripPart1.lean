import StripProgram

/-! Generated exhaustive prefix partition. -/
namespace FourPhase.Strip
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

def part1_0 : Cover := (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 2)) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 2) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_0 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_0 = true := by
  decide +kernel

def part1_1 : Cover := (.branch part1_0 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 2)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_1 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_1 = true := by
  rw [part1_1,check,Bool.and_eq_true]
  constructor
  · exact proved1_0
  · decide +kernel

def part1_2 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_2 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part1_2 = true := by
  decide +kernel

def part1_3 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_3 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0] part1_3 = true := by
  decide +kernel

def part1_4 : Cover := (.branch part1_3 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_4 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0] part1_4 = true := by
  rw [part1_4,check,Bool.and_eq_true]
  constructor
  · exact proved1_3
  · decide +kernel

def part1_5 : Cover := (.branch part1_4 (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_5 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0] part1_5 = true := by
  rw [part1_5,check,Bool.and_eq_true]
  constructor
  · exact proved1_4
  · decide +kernel

def part1_6 : Cover := (.branch part1_5 (.leaf 3))
theorem proved1_6 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0] part1_6 = true := by
  rw [part1_6,check,Bool.and_eq_true]
  constructor
  · exact proved1_5
  · decide +kernel

def part1_7 : Cover := (.branch part1_6 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_7 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0] part1_7 = true := by
  rw [part1_7,check,Bool.and_eq_true]
  constructor
  · exact proved1_6
  · decide +kernel

def part1_8 : Cover := (.branch part1_7 (.leaf 3))
theorem proved1_8 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0] part1_8 = true := by
  rw [part1_8,check,Bool.and_eq_true]
  constructor
  · exact proved1_7
  · decide +kernel

def part1_9 : Cover := (.branch part1_8 (.leaf 3))
theorem proved1_9 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0] part1_9 = true := by
  rw [part1_9,check,Bool.and_eq_true]
  constructor
  · exact proved1_8
  · decide +kernel

def part1_10 : Cover := (.branch part1_9 (.leaf 3))
theorem proved1_10 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1] part1_10 = true := by
  rw [part1_10,check,Bool.and_eq_true]
  constructor
  · exact proved1_9
  · decide +kernel

def part1_11 : Cover := (.branch (.branch (.leaf 3) (.leaf 3)) part1_10)
theorem proved1_11 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0] part1_11 = true := by
  rw [part1_11,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved1_10

def part1_12 : Cover := (.branch part1_11 (.leaf 3))
theorem proved1_12 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0] part1_12 = true := by
  rw [part1_12,check,Bool.and_eq_true]
  constructor
  · exact proved1_11
  · decide +kernel

def part1_13 : Cover := (.branch part1_12 (.leaf 3))
theorem proved1_13 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0] part1_13 = true := by
  rw [part1_13,check,Bool.and_eq_true]
  constructor
  · exact proved1_12
  · decide +kernel

def part1_14 : Cover := (.branch part1_13 (.leaf 3))
theorem proved1_14 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1] part1_14 = true := by
  rw [part1_14,check,Bool.and_eq_true]
  constructor
  · exact proved1_13
  · decide +kernel

def part1_15 : Cover := (.branch part1_2 part1_14)
theorem proved1_15 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part1_15 = true := by
  rw [part1_15,check,Bool.and_eq_true]
  constructor
  · exact proved1_2
  · exact proved1_14

def part1_16 : Cover := (.branch part1_15 (.leaf 3))
theorem proved1_16 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part1_16 = true := by
  rw [part1_16,check,Bool.and_eq_true]
  constructor
  · exact proved1_15
  · decide +kernel

def part1_17 : Cover := (.branch part1_16 (.branch (.branch (.branch (.branch (.leaf 0) (.leaf 0)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_17 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_17 = true := by
  rw [part1_17,check,Bool.and_eq_true]
  constructor
  · exact proved1_16
  · decide +kernel

def part1_18 : Cover := (.branch part1_17 (.leaf 3))
theorem proved1_18 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_18 = true := by
  rw [part1_18,check,Bool.and_eq_true]
  constructor
  · exact proved1_17
  · decide +kernel

def part1_19 : Cover := (.branch part1_18 (.leaf 3))
theorem proved1_19 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_19 = true := by
  rw [part1_19,check,Bool.and_eq_true]
  constructor
  · exact proved1_18
  · decide +kernel

def part1_20 : Cover := (.branch part1_19 (.leaf 3))
theorem proved1_20 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_20 = true := by
  rw [part1_20,check,Bool.and_eq_true]
  constructor
  · exact proved1_19
  · decide +kernel

def part1_21 : Cover := (.branch part1_1 part1_20)
theorem proved1_21 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_21 = true := by
  rw [part1_21,check,Bool.and_eq_true]
  constructor
  · exact proved1_1
  · exact proved1_20

def part1_22 : Cover := (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_22 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0] part1_22 = true := by
  decide +kernel

def part1_23 : Cover := (.branch part1_22 (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_23 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0] part1_23 = true := by
  rw [part1_23,check,Bool.and_eq_true]
  constructor
  · exact proved1_22
  · decide +kernel

def part1_24 : Cover := (.branch part1_23 (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_24 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part1_24 = true := by
  rw [part1_24,check,Bool.and_eq_true]
  constructor
  · exact proved1_23
  · decide +kernel

def part1_25 : Cover := (.branch part1_24 (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_25 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part1_25 = true := by
  rw [part1_25,check,Bool.and_eq_true]
  constructor
  · exact proved1_24
  · decide +kernel

def part1_26 : Cover := (.branch part1_25 (.leaf 3))
theorem proved1_26 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part1_26 = true := by
  rw [part1_26,check,Bool.and_eq_true]
  constructor
  · exact proved1_25
  · decide +kernel

def part1_27 : Cover := (.branch part1_26 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_27 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_27 = true := by
  rw [part1_27,check,Bool.and_eq_true]
  constructor
  · exact proved1_26
  · decide +kernel

def part1_28 : Cover := (.branch part1_27 (.leaf 3))
theorem proved1_28 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_28 = true := by
  rw [part1_28,check,Bool.and_eq_true]
  constructor
  · exact proved1_27
  · decide +kernel

def part1_29 : Cover := (.branch part1_28 (.leaf 3))
theorem proved1_29 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_29 = true := by
  rw [part1_29,check,Bool.and_eq_true]
  constructor
  · exact proved1_28
  · decide +kernel

def part1_30 : Cover := (.branch part1_29 (.leaf 3))
theorem proved1_30 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_30 = true := by
  rw [part1_30,check,Bool.and_eq_true]
  constructor
  · exact proved1_29
  · decide +kernel

def part1_31 : Cover := (.branch part1_21 part1_30)
theorem proved1_31 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_31 = true := by
  rw [part1_31,check,Bool.and_eq_true]
  constructor
  · exact proved1_21
  · exact proved1_30

def part1_32 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 1)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_32 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_32 = true := by
  decide +kernel

def part1_33 : Cover := (.branch part1_32 (.leaf 3))
theorem proved1_33 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_33 = true := by
  rw [part1_33,check,Bool.and_eq_true]
  constructor
  · exact proved1_32
  · decide +kernel

def part1_34 : Cover := (.branch part1_33 (.leaf 3))
theorem proved1_34 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_34 = true := by
  rw [part1_34,check,Bool.and_eq_true]
  constructor
  · exact proved1_33
  · decide +kernel

def part1_35 : Cover := (.branch part1_34 (.leaf 3))
theorem proved1_35 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_35 = true := by
  rw [part1_35,check,Bool.and_eq_true]
  constructor
  · exact proved1_34
  · decide +kernel

def part1_36 : Cover := (.branch part1_31 part1_35)
theorem proved1_36 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_36 = true := by
  rw [part1_36,check,Bool.and_eq_true]
  constructor
  · exact proved1_31
  · exact proved1_35

def part1_37 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_37 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_37 = true := by
  decide +kernel

def part1_38 : Cover := (.branch part1_37 (.leaf 3))
theorem proved1_38 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_38 = true := by
  rw [part1_38,check,Bool.and_eq_true]
  constructor
  · exact proved1_37
  · decide +kernel

def part1_39 : Cover := (.branch part1_38 (.leaf 3))
theorem proved1_39 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_39 = true := by
  rw [part1_39,check,Bool.and_eq_true]
  constructor
  · exact proved1_38
  · decide +kernel

def part1_40 : Cover := (.branch part1_39 (.leaf 3))
theorem proved1_40 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_40 = true := by
  rw [part1_40,check,Bool.and_eq_true]
  constructor
  · exact proved1_39
  · decide +kernel

def part1_41 : Cover := (.branch part1_36 part1_40)
theorem proved1_41 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_41 = true := by
  rw [part1_41,check,Bool.and_eq_true]
  constructor
  · exact proved1_36
  · exact proved1_40

def part1_42 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_42 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_42 = true := by
  decide +kernel

def part1_43 : Cover := (.branch part1_42 (.leaf 3))
theorem proved1_43 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_43 = true := by
  rw [part1_43,check,Bool.and_eq_true]
  constructor
  · exact proved1_42
  · decide +kernel

def part1_44 : Cover := (.branch part1_43 (.leaf 3))
theorem proved1_44 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_44 = true := by
  rw [part1_44,check,Bool.and_eq_true]
  constructor
  · exact proved1_43
  · decide +kernel

def part1_45 : Cover := (.branch part1_44 (.leaf 3))
theorem proved1_45 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_45 = true := by
  rw [part1_45,check,Bool.and_eq_true]
  constructor
  · exact proved1_44
  · decide +kernel

def part1_46 : Cover := (.branch part1_41 part1_45)
theorem proved1_46 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_46 = true := by
  rw [part1_46,check,Bool.and_eq_true]
  constructor
  · exact proved1_41
  · exact proved1_45

def part1_47 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_47 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part1_47 = true := by
  decide +kernel

def part1_48 : Cover := (.branch part1_47 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_48 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part1_48 = true := by
  rw [part1_48,check,Bool.and_eq_true]
  constructor
  · exact proved1_47
  · decide +kernel

def part1_49 : Cover := (.branch part1_48 (.leaf 3))
theorem proved1_49 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part1_49 = true := by
  rw [part1_49,check,Bool.and_eq_true]
  constructor
  · exact proved1_48
  · decide +kernel

def part1_50 : Cover := (.branch part1_49 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_50 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_50 = true := by
  rw [part1_50,check,Bool.and_eq_true]
  constructor
  · exact proved1_49
  · decide +kernel

def part1_51 : Cover := (.branch part1_50 (.leaf 3))
theorem proved1_51 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_51 = true := by
  rw [part1_51,check,Bool.and_eq_true]
  constructor
  · exact proved1_50
  · decide +kernel

def part1_52 : Cover := (.branch part1_51 (.leaf 3))
theorem proved1_52 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_52 = true := by
  rw [part1_52,check,Bool.and_eq_true]
  constructor
  · exact proved1_51
  · decide +kernel

def part1_53 : Cover := (.branch part1_52 (.leaf 3))
theorem proved1_53 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_53 = true := by
  rw [part1_53,check,Bool.and_eq_true]
  constructor
  · exact proved1_52
  · decide +kernel

def part1_54 : Cover := (.branch part1_46 part1_53)
theorem proved1_54 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_54 = true := by
  rw [part1_54,check,Bool.and_eq_true]
  constructor
  · exact proved1_46
  · exact proved1_53

def part1_55 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_55 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_55 = true := by
  decide +kernel

def part1_56 : Cover := (.branch part1_55 (.leaf 3))
theorem proved1_56 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_56 = true := by
  rw [part1_56,check,Bool.and_eq_true]
  constructor
  · exact proved1_55
  · decide +kernel

def part1_57 : Cover := (.branch part1_56 (.leaf 3))
theorem proved1_57 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_57 = true := by
  rw [part1_57,check,Bool.and_eq_true]
  constructor
  · exact proved1_56
  · decide +kernel

def part1_58 : Cover := (.branch part1_57 (.leaf 3))
theorem proved1_58 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_58 = true := by
  rw [part1_58,check,Bool.and_eq_true]
  constructor
  · exact proved1_57
  · decide +kernel

def part1_59 : Cover := (.branch part1_54 part1_58)
theorem proved1_59 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_59 = true := by
  rw [part1_59,check,Bool.and_eq_true]
  constructor
  · exact proved1_54
  · exact proved1_58

def part1_60 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_60 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0] part1_60 = true := by
  decide +kernel

def part1_61 : Cover := (.branch part1_60 (.leaf 3))
theorem proved1_61 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0] part1_61 = true := by
  rw [part1_61,check,Bool.and_eq_true]
  constructor
  · exact proved1_60
  · decide +kernel

def part1_62 : Cover := (.branch part1_61 (.leaf 3))
theorem proved1_62 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0] part1_62 = true := by
  rw [part1_62,check,Bool.and_eq_true]
  constructor
  · exact proved1_61
  · decide +kernel

def part1_63 : Cover := (.branch part1_62 (.leaf 3))
theorem proved1_63 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1] part1_63 = true := by
  rw [part1_63,check,Bool.and_eq_true]
  constructor
  · exact proved1_62
  · decide +kernel

def part1_64 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) part1_63)
theorem proved1_64 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_64 = true := by
  rw [part1_64,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved1_63

def part1_65 : Cover := (.branch part1_64 (.leaf 3))
theorem proved1_65 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_65 = true := by
  rw [part1_65,check,Bool.and_eq_true]
  constructor
  · exact proved1_64
  · decide +kernel

def part1_66 : Cover := (.branch part1_65 (.leaf 3))
theorem proved1_66 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_66 = true := by
  rw [part1_66,check,Bool.and_eq_true]
  constructor
  · exact proved1_65
  · decide +kernel

def part1_67 : Cover := (.branch part1_66 (.leaf 3))
theorem proved1_67 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_67 = true := by
  rw [part1_67,check,Bool.and_eq_true]
  constructor
  · exact proved1_66
  · decide +kernel

def part1_68 : Cover := (.branch part1_59 part1_67)
theorem proved1_68 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_68 = true := by
  rw [part1_68,check,Bool.and_eq_true]
  constructor
  · exact proved1_59
  · exact proved1_67

def part1_69 : Cover := (.branch part1_68 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_69 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0] part1_69 = true := by
  rw [part1_69,check,Bool.and_eq_true]
  constructor
  · exact proved1_68
  · decide +kernel

def part1_70 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_70 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0] part1_70 = true := by
  decide +kernel

def part1_71 : Cover := (.branch part1_70 (.leaf 3))
theorem proved1_71 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0] part1_71 = true := by
  rw [part1_71,check,Bool.and_eq_true]
  constructor
  · exact proved1_70
  · decide +kernel

def part1_72 : Cover := (.branch part1_71 (.leaf 3))
theorem proved1_72 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0] part1_72 = true := by
  rw [part1_72,check,Bool.and_eq_true]
  constructor
  · exact proved1_71
  · decide +kernel

def part1_73 : Cover := (.branch part1_72 (.leaf 3))
theorem proved1_73 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1] part1_73 = true := by
  rw [part1_73,check,Bool.and_eq_true]
  constructor
  · exact proved1_72
  · decide +kernel

def part1_74 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) part1_73)
theorem proved1_74 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_74 = true := by
  rw [part1_74,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved1_73

def part1_75 : Cover := (.branch part1_74 (.leaf 3))
theorem proved1_75 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_75 = true := by
  rw [part1_75,check,Bool.and_eq_true]
  constructor
  · exact proved1_74
  · decide +kernel

def part1_76 : Cover := (.branch part1_75 (.leaf 3))
theorem proved1_76 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_76 = true := by
  rw [part1_76,check,Bool.and_eq_true]
  constructor
  · exact proved1_75
  · decide +kernel

def part1_77 : Cover := (.branch part1_76 (.leaf 3))
theorem proved1_77 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1] part1_77 = true := by
  rw [part1_77,check,Bool.and_eq_true]
  constructor
  · exact proved1_76
  · decide +kernel

def part1_78 : Cover := (.branch part1_69 part1_77)
theorem proved1_78 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0] part1_78 = true := by
  rw [part1_78,check,Bool.and_eq_true]
  constructor
  · exact proved1_69
  · exact proved1_77

def part1_79 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_79 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part1_79 = true := by
  decide +kernel

def part1_80 : Cover := (.branch part1_79 (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_80 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part1_80 = true := by
  rw [part1_80,check,Bool.and_eq_true]
  constructor
  · exact proved1_79
  · decide +kernel

def part1_81 : Cover := (.branch part1_80 (.leaf 3))
theorem proved1_81 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part1_81 = true := by
  rw [part1_81,check,Bool.and_eq_true]
  constructor
  · exact proved1_80
  · decide +kernel

def part1_82 : Cover := (.branch part1_81 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_82 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_82 = true := by
  rw [part1_82,check,Bool.and_eq_true]
  constructor
  · exact proved1_81
  · decide +kernel

def part1_83 : Cover := (.branch part1_82 (.leaf 3))
theorem proved1_83 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_83 = true := by
  rw [part1_83,check,Bool.and_eq_true]
  constructor
  · exact proved1_82
  · decide +kernel

def part1_84 : Cover := (.branch part1_83 (.leaf 3))
theorem proved1_84 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0] part1_84 = true := by
  rw [part1_84,check,Bool.and_eq_true]
  constructor
  · exact proved1_83
  · decide +kernel

def part1_85 : Cover := (.branch part1_84 (.leaf 3))
theorem proved1_85 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1] part1_85 = true := by
  rw [part1_85,check,Bool.and_eq_true]
  constructor
  · exact proved1_84
  · decide +kernel

def part1_86 : Cover := (.branch part1_78 part1_85)
theorem proved1_86 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0] part1_86 = true := by
  rw [part1_86,check,Bool.and_eq_true]
  constructor
  · exact proved1_78
  · exact proved1_85

def part1_87 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_87 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part1_87 = true := by
  decide +kernel

def part1_88 : Cover := (.branch part1_87 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_88 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part1_88 = true := by
  rw [part1_88,check,Bool.and_eq_true]
  constructor
  · exact proved1_87
  · decide +kernel

def part1_89 : Cover := (.branch part1_88 (.leaf 3))
theorem proved1_89 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part1_89 = true := by
  rw [part1_89,check,Bool.and_eq_true]
  constructor
  · exact proved1_88
  · decide +kernel

def part1_90 : Cover := (.branch part1_89 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_90 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_90 = true := by
  rw [part1_90,check,Bool.and_eq_true]
  constructor
  · exact proved1_89
  · decide +kernel

def part1_91 : Cover := (.branch part1_90 (.leaf 3))
theorem proved1_91 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0] part1_91 = true := by
  rw [part1_91,check,Bool.and_eq_true]
  constructor
  · exact proved1_90
  · decide +kernel

def part1_92 : Cover := (.branch part1_91 (.leaf 3))
theorem proved1_92 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0] part1_92 = true := by
  rw [part1_92,check,Bool.and_eq_true]
  constructor
  · exact proved1_91
  · decide +kernel

def part1_93 : Cover := (.branch part1_92 (.leaf 3))
theorem proved1_93 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1] part1_93 = true := by
  rw [part1_93,check,Bool.and_eq_true]
  constructor
  · exact proved1_92
  · decide +kernel

def part1_94 : Cover := (.branch part1_86 part1_93)
theorem proved1_94 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0] part1_94 = true := by
  rw [part1_94,check,Bool.and_eq_true]
  constructor
  · exact proved1_86
  · exact proved1_93

def part1_95 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_95 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0] part1_95 = true := by
  decide +kernel

def part1_96 : Cover := (.branch part1_95 (.leaf 3))
theorem proved1_96 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0] part1_96 = true := by
  rw [part1_96,check,Bool.and_eq_true]
  constructor
  · exact proved1_95
  · decide +kernel

def part1_97 : Cover := (.branch part1_96 (.leaf 3))
theorem proved1_97 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0] part1_97 = true := by
  rw [part1_97,check,Bool.and_eq_true]
  constructor
  · exact proved1_96
  · decide +kernel

def part1_98 : Cover := (.branch part1_97 (.leaf 3))
theorem proved1_98 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1] part1_98 = true := by
  rw [part1_98,check,Bool.and_eq_true]
  constructor
  · exact proved1_97
  · decide +kernel

def part1_99 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) part1_98)
theorem proved1_99 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0] part1_99 = true := by
  rw [part1_99,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved1_98

def part1_100 : Cover := (.branch part1_99 (.leaf 3))
theorem proved1_100 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0] part1_100 = true := by
  rw [part1_100,check,Bool.and_eq_true]
  constructor
  · exact proved1_99
  · decide +kernel

def part1_101 : Cover := (.branch part1_100 (.leaf 3))
theorem proved1_101 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0] part1_101 = true := by
  rw [part1_101,check,Bool.and_eq_true]
  constructor
  · exact proved1_100
  · decide +kernel

def part1_102 : Cover := (.branch part1_101 (.leaf 3))
theorem proved1_102 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1] part1_102 = true := by
  rw [part1_102,check,Bool.and_eq_true]
  constructor
  · exact proved1_101
  · decide +kernel

def part1_103 : Cover := (.branch part1_94 part1_102)
theorem proved1_103 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,0] part1_103 = true := by
  rw [part1_103,check,Bool.and_eq_true]
  constructor
  · exact proved1_94
  · exact proved1_102

def part1_104 : Cover := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3))
theorem proved1_104 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0,1] part1_104 = true := by
  decide +kernel

def part1_105 : Cover := (.branch part1_103 part1_104)
theorem proved1_105 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,0] part1_105 = true := by
  rw [part1_105,check,Bool.and_eq_true]
  constructor
  · exact proved1_103
  · exact proved1_104

def part1_106 : Cover := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.leaf 3))
theorem proved1_106 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,1,0,0] part1_106 = true := by
  decide +kernel

def part1_107 : Cover := (.branch part1_106 (.leaf 3))
theorem proved1_107 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,1,0] part1_107 = true := by
  rw [part1_107,check,Bool.and_eq_true]
  constructor
  · exact proved1_106
  · decide +kernel

def part1_108 : Cover := (.branch part1_107 (.leaf 3))
theorem proved1_108 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0,1] part1_108 = true := by
  rw [part1_108,check,Bool.and_eq_true]
  constructor
  · exact proved1_107
  · decide +kernel

def part1_109 : Cover := (.branch part1_105 part1_108)
theorem proved1_109 : check 1 [1,0,0,0,1,0,0,0,0,0,0,0] part1_109 = true := by
  rw [part1_109,check,Bool.and_eq_true]
  constructor
  · exact proved1_105
  · exact proved1_108

def part1_110 : Cover := (.branch part1_109 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_110 : check 1 [1,0,0,0,1,0,0,0,0,0,0] part1_110 = true := by
  rw [part1_110,check,Bool.and_eq_true]
  constructor
  · exact proved1_109
  · decide +kernel

def part1_111 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.leaf 3) (.leaf 3)))
theorem proved1_111 : check 1 [1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0] part1_111 = true := by
  decide +kernel

def part1_112 : Cover := (.branch part1_111 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_112 : check 1 [1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0] part1_112 = true := by
  rw [part1_112,check,Bool.and_eq_true]
  constructor
  · exact proved1_111
  · decide +kernel

def part1_113 : Cover := (.branch part1_112 (.leaf 3))
theorem proved1_113 : check 1 [1,0,0,0,1,0,0,0,0,0,1,0,0,0,0] part1_113 = true := by
  rw [part1_113,check,Bool.and_eq_true]
  constructor
  · exact proved1_112
  · decide +kernel

def part1_114 : Cover := (.branch part1_113 (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_114 : check 1 [1,0,0,0,1,0,0,0,0,0,1,0,0,0] part1_114 = true := by
  rw [part1_114,check,Bool.and_eq_true]
  constructor
  · exact proved1_113
  · decide +kernel

def part1_115 : Cover := (.branch part1_114 (.leaf 3))
theorem proved1_115 : check 1 [1,0,0,0,1,0,0,0,0,0,1,0,0] part1_115 = true := by
  rw [part1_115,check,Bool.and_eq_true]
  constructor
  · exact proved1_114
  · decide +kernel

def part1_116 : Cover := (.branch part1_115 (.leaf 3))
theorem proved1_116 : check 1 [1,0,0,0,1,0,0,0,0,0,1,0] part1_116 = true := by
  rw [part1_116,check,Bool.and_eq_true]
  constructor
  · exact proved1_115
  · decide +kernel

def part1_117 : Cover := (.branch part1_116 (.leaf 3))
theorem proved1_117 : check 1 [1,0,0,0,1,0,0,0,0,0,1] part1_117 = true := by
  rw [part1_117,check,Bool.and_eq_true]
  constructor
  · exact proved1_116
  · decide +kernel

def part1_118 : Cover := (.branch part1_110 part1_117)
theorem proved1_118 : check 1 [1,0,0,0,1,0,0,0,0,0] part1_118 = true := by
  rw [part1_118,check,Bool.and_eq_true]
  constructor
  · exact proved1_110
  · exact proved1_117

def part1_119 : Cover := (.branch part1_118 (.leaf 3))
theorem proved1_119 : check 1 [1,0,0,0,1,0,0,0,0] part1_119 = true := by
  rw [part1_119,check,Bool.and_eq_true]
  constructor
  · exact proved1_118
  · decide +kernel

def part1_120 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_120 : check 1 [1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0] part1_120 = true := by
  decide +kernel

def part1_121 : Cover := (.branch part1_120 (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_121 : check 1 [1,0,0,0,1,0,0,0,1,0,0,0,0,0,0] part1_121 = true := by
  rw [part1_121,check,Bool.and_eq_true]
  constructor
  · exact proved1_120
  · decide +kernel

def part1_122 : Cover := (.branch part1_121 (.branch (.leaf 3) (.leaf 3)))
theorem proved1_122 : check 1 [1,0,0,0,1,0,0,0,1,0,0,0,0,0] part1_122 = true := by
  rw [part1_122,check,Bool.and_eq_true]
  constructor
  · exact proved1_121
  · decide +kernel

def part1_123 : Cover := (.branch part1_122 (.leaf 3))
theorem proved1_123 : check 1 [1,0,0,0,1,0,0,0,1,0,0,0,0] part1_123 = true := by
  rw [part1_123,check,Bool.and_eq_true]
  constructor
  · exact proved1_122
  · decide +kernel

def part1_124 : Cover := (.branch part1_123 (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved1_124 : check 1 [1,0,0,0,1,0,0,0,1,0,0,0] part1_124 = true := by
  rw [part1_124,check,Bool.and_eq_true]
  constructor
  · exact proved1_123
  · decide +kernel

def part1_125 : Cover := (.branch part1_124 (.leaf 3))
theorem proved1_125 : check 1 [1,0,0,0,1,0,0,0,1,0,0] part1_125 = true := by
  rw [part1_125,check,Bool.and_eq_true]
  constructor
  · exact proved1_124
  · decide +kernel

def part1_126 : Cover := (.branch part1_125 (.leaf 3))
theorem proved1_126 : check 1 [1,0,0,0,1,0,0,0,1,0] part1_126 = true := by
  rw [part1_126,check,Bool.and_eq_true]
  constructor
  · exact proved1_125
  · decide +kernel

def part1_127 : Cover := (.branch part1_126 (.leaf 3))
theorem proved1_127 : check 1 [1,0,0,0,1,0,0,0,1] part1_127 = true := by
  rw [part1_127,check,Bool.and_eq_true]
  constructor
  · exact proved1_126
  · decide +kernel

def part1_128 : Cover := (.branch part1_119 part1_127)
theorem proved1_128 : check 1 [1,0,0,0,1,0,0,0] part1_128 = true := by
  rw [part1_128,check,Bool.and_eq_true]
  constructor
  · exact proved1_119
  · exact proved1_127

def part1_129 : Cover := (.branch part1_128 (.leaf 3))
theorem proved1_129 : check 1 [1,0,0,0,1,0,0] part1_129 = true := by
  rw [part1_129,check,Bool.and_eq_true]
  constructor
  · exact proved1_128
  · decide +kernel

def part1_130 : Cover := (.branch part1_129 (.leaf 3))
theorem proved1_130 : check 1 [1,0,0,0,1,0] part1_130 = true := by
  rw [part1_130,check,Bool.and_eq_true]
  constructor
  · exact proved1_129
  · decide +kernel

def part1_131 : Cover := (.branch part1_130 (.leaf 3))
theorem proved1_131 : check 1 [1,0,0,0,1] part1_131 = true := by
  rw [part1_131,check,Bool.and_eq_true]
  constructor
  · exact proved1_130
  · decide +kernel

def part1_132 : Cover := (.branch (.leaf 3) part1_131)
theorem proved1_132 : check 1 [1,0,0,0] part1_132 = true := by
  rw [part1_132,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved1_131

def part1_133 : Cover := (.branch part1_132 (.leaf 3))
theorem proved1_133 : check 1 [1,0,0] part1_133 = true := by
  rw [part1_133,check,Bool.and_eq_true]
  constructor
  · exact proved1_132
  · decide +kernel

def part1_134 : Cover := (.branch part1_133 (.leaf 3))
theorem proved1_134 : check 1 [1,0] part1_134 = true := by
  rw [part1_134,check,Bool.and_eq_true]
  constructor
  · exact proved1_133
  · decide +kernel

def part1_135 : Cover := (.branch part1_134 (.leaf 3))
theorem proved1_135 : check 1 [1] part1_135 = true := by
  rw [part1_135,check,Bool.and_eq_true]
  constructor
  · exact proved1_134
  · decide +kernel

theorem complete1 : ∃ tree, check 1 [letter 1] tree = true :=
  ⟨part1_135,proved1_135⟩

#print axioms FourPhase.Strip.complete1
end FourPhase.Strip
