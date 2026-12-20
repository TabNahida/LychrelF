import StripProgram

/-! Generated exhaustive prefix partition. -/
namespace FourPhase.Strip
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

def part0_0 : Cover := (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 2)) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 2) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_0 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_0 = true := by
  decide +kernel

def part0_1 : Cover := (.branch part0_0 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 2)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_1 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_1 = true := by
  rw [part0_1,check,Bool.and_eq_true]
  constructor
  · exact proved0_0
  · decide +kernel

def part0_2 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_2 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part0_2 = true := by
  decide +kernel

def part0_3 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_3 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0] part0_3 = true := by
  decide +kernel

def part0_4 : Cover := (.branch part0_3 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_4 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0] part0_4 = true := by
  rw [part0_4,check,Bool.and_eq_true]
  constructor
  · exact proved0_3
  · decide +kernel

def part0_5 : Cover := (.branch part0_4 (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_5 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0] part0_5 = true := by
  rw [part0_5,check,Bool.and_eq_true]
  constructor
  · exact proved0_4
  · decide +kernel

def part0_6 : Cover := (.branch part0_5 (.leaf 3))
theorem proved0_6 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0] part0_6 = true := by
  rw [part0_6,check,Bool.and_eq_true]
  constructor
  · exact proved0_5
  · decide +kernel

def part0_7 : Cover := (.branch part0_6 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_7 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0] part0_7 = true := by
  rw [part0_7,check,Bool.and_eq_true]
  constructor
  · exact proved0_6
  · decide +kernel

def part0_8 : Cover := (.branch part0_7 (.leaf 3))
theorem proved0_8 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0] part0_8 = true := by
  rw [part0_8,check,Bool.and_eq_true]
  constructor
  · exact proved0_7
  · decide +kernel

def part0_9 : Cover := (.branch part0_8 (.leaf 3))
theorem proved0_9 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0] part0_9 = true := by
  rw [part0_9,check,Bool.and_eq_true]
  constructor
  · exact proved0_8
  · decide +kernel

def part0_10 : Cover := (.branch part0_9 (.leaf 3))
theorem proved0_10 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1] part0_10 = true := by
  rw [part0_10,check,Bool.and_eq_true]
  constructor
  · exact proved0_9
  · decide +kernel

def part0_11 : Cover := (.branch (.branch (.leaf 3) (.leaf 3)) part0_10)
theorem proved0_11 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0] part0_11 = true := by
  rw [part0_11,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved0_10

def part0_12 : Cover := (.branch part0_11 (.leaf 3))
theorem proved0_12 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0] part0_12 = true := by
  rw [part0_12,check,Bool.and_eq_true]
  constructor
  · exact proved0_11
  · decide +kernel

def part0_13 : Cover := (.branch part0_12 (.leaf 3))
theorem proved0_13 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0] part0_13 = true := by
  rw [part0_13,check,Bool.and_eq_true]
  constructor
  · exact proved0_12
  · decide +kernel

def part0_14 : Cover := (.branch part0_13 (.leaf 3))
theorem proved0_14 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1] part0_14 = true := by
  rw [part0_14,check,Bool.and_eq_true]
  constructor
  · exact proved0_13
  · decide +kernel

def part0_15 : Cover := (.branch part0_2 part0_14)
theorem proved0_15 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part0_15 = true := by
  rw [part0_15,check,Bool.and_eq_true]
  constructor
  · exact proved0_2
  · exact proved0_14

def part0_16 : Cover := (.branch part0_15 (.leaf 3))
theorem proved0_16 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part0_16 = true := by
  rw [part0_16,check,Bool.and_eq_true]
  constructor
  · exact proved0_15
  · decide +kernel

def part0_17 : Cover := (.branch part0_16 (.branch (.branch (.branch (.branch (.leaf 0) (.leaf 0)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_17 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_17 = true := by
  rw [part0_17,check,Bool.and_eq_true]
  constructor
  · exact proved0_16
  · decide +kernel

def part0_18 : Cover := (.branch part0_17 (.leaf 3))
theorem proved0_18 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_18 = true := by
  rw [part0_18,check,Bool.and_eq_true]
  constructor
  · exact proved0_17
  · decide +kernel

def part0_19 : Cover := (.branch part0_18 (.leaf 3))
theorem proved0_19 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_19 = true := by
  rw [part0_19,check,Bool.and_eq_true]
  constructor
  · exact proved0_18
  · decide +kernel

def part0_20 : Cover := (.branch part0_19 (.leaf 3))
theorem proved0_20 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_20 = true := by
  rw [part0_20,check,Bool.and_eq_true]
  constructor
  · exact proved0_19
  · decide +kernel

def part0_21 : Cover := (.branch part0_1 part0_20)
theorem proved0_21 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_21 = true := by
  rw [part0_21,check,Bool.and_eq_true]
  constructor
  · exact proved0_1
  · exact proved0_20

def part0_22 : Cover := (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_22 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0] part0_22 = true := by
  decide +kernel

def part0_23 : Cover := (.branch part0_22 (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_23 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0] part0_23 = true := by
  rw [part0_23,check,Bool.and_eq_true]
  constructor
  · exact proved0_22
  · decide +kernel

def part0_24 : Cover := (.branch part0_23 (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_24 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part0_24 = true := by
  rw [part0_24,check,Bool.and_eq_true]
  constructor
  · exact proved0_23
  · decide +kernel

def part0_25 : Cover := (.branch part0_24 (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_25 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part0_25 = true := by
  rw [part0_25,check,Bool.and_eq_true]
  constructor
  · exact proved0_24
  · decide +kernel

def part0_26 : Cover := (.branch part0_25 (.leaf 3))
theorem proved0_26 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part0_26 = true := by
  rw [part0_26,check,Bool.and_eq_true]
  constructor
  · exact proved0_25
  · decide +kernel

def part0_27 : Cover := (.branch part0_26 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_27 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_27 = true := by
  rw [part0_27,check,Bool.and_eq_true]
  constructor
  · exact proved0_26
  · decide +kernel

def part0_28 : Cover := (.branch part0_27 (.leaf 3))
theorem proved0_28 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_28 = true := by
  rw [part0_28,check,Bool.and_eq_true]
  constructor
  · exact proved0_27
  · decide +kernel

def part0_29 : Cover := (.branch part0_28 (.leaf 3))
theorem proved0_29 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_29 = true := by
  rw [part0_29,check,Bool.and_eq_true]
  constructor
  · exact proved0_28
  · decide +kernel

def part0_30 : Cover := (.branch part0_29 (.leaf 3))
theorem proved0_30 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_30 = true := by
  rw [part0_30,check,Bool.and_eq_true]
  constructor
  · exact proved0_29
  · decide +kernel

def part0_31 : Cover := (.branch part0_21 part0_30)
theorem proved0_31 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_31 = true := by
  rw [part0_31,check,Bool.and_eq_true]
  constructor
  · exact proved0_21
  · exact proved0_30

def part0_32 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 1)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_32 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_32 = true := by
  decide +kernel

def part0_33 : Cover := (.branch part0_32 (.leaf 3))
theorem proved0_33 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_33 = true := by
  rw [part0_33,check,Bool.and_eq_true]
  constructor
  · exact proved0_32
  · decide +kernel

def part0_34 : Cover := (.branch part0_33 (.leaf 3))
theorem proved0_34 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_34 = true := by
  rw [part0_34,check,Bool.and_eq_true]
  constructor
  · exact proved0_33
  · decide +kernel

def part0_35 : Cover := (.branch part0_34 (.leaf 3))
theorem proved0_35 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_35 = true := by
  rw [part0_35,check,Bool.and_eq_true]
  constructor
  · exact proved0_34
  · decide +kernel

def part0_36 : Cover := (.branch part0_31 part0_35)
theorem proved0_36 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_36 = true := by
  rw [part0_36,check,Bool.and_eq_true]
  constructor
  · exact proved0_31
  · exact proved0_35

def part0_37 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_37 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_37 = true := by
  decide +kernel

def part0_38 : Cover := (.branch part0_37 (.leaf 3))
theorem proved0_38 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_38 = true := by
  rw [part0_38,check,Bool.and_eq_true]
  constructor
  · exact proved0_37
  · decide +kernel

def part0_39 : Cover := (.branch part0_38 (.leaf 3))
theorem proved0_39 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_39 = true := by
  rw [part0_39,check,Bool.and_eq_true]
  constructor
  · exact proved0_38
  · decide +kernel

def part0_40 : Cover := (.branch part0_39 (.leaf 3))
theorem proved0_40 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_40 = true := by
  rw [part0_40,check,Bool.and_eq_true]
  constructor
  · exact proved0_39
  · decide +kernel

def part0_41 : Cover := (.branch part0_36 part0_40)
theorem proved0_41 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_41 = true := by
  rw [part0_41,check,Bool.and_eq_true]
  constructor
  · exact proved0_36
  · exact proved0_40

def part0_42 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_42 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_42 = true := by
  decide +kernel

def part0_43 : Cover := (.branch part0_42 (.leaf 3))
theorem proved0_43 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_43 = true := by
  rw [part0_43,check,Bool.and_eq_true]
  constructor
  · exact proved0_42
  · decide +kernel

def part0_44 : Cover := (.branch part0_43 (.leaf 3))
theorem proved0_44 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_44 = true := by
  rw [part0_44,check,Bool.and_eq_true]
  constructor
  · exact proved0_43
  · decide +kernel

def part0_45 : Cover := (.branch part0_44 (.leaf 3))
theorem proved0_45 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_45 = true := by
  rw [part0_45,check,Bool.and_eq_true]
  constructor
  · exact proved0_44
  · decide +kernel

def part0_46 : Cover := (.branch part0_41 part0_45)
theorem proved0_46 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_46 = true := by
  rw [part0_46,check,Bool.and_eq_true]
  constructor
  · exact proved0_41
  · exact proved0_45

def part0_47 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_47 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part0_47 = true := by
  decide +kernel

def part0_48 : Cover := (.branch part0_47 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_48 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part0_48 = true := by
  rw [part0_48,check,Bool.and_eq_true]
  constructor
  · exact proved0_47
  · decide +kernel

def part0_49 : Cover := (.branch part0_48 (.leaf 3))
theorem proved0_49 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part0_49 = true := by
  rw [part0_49,check,Bool.and_eq_true]
  constructor
  · exact proved0_48
  · decide +kernel

def part0_50 : Cover := (.branch part0_49 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_50 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_50 = true := by
  rw [part0_50,check,Bool.and_eq_true]
  constructor
  · exact proved0_49
  · decide +kernel

def part0_51 : Cover := (.branch part0_50 (.leaf 3))
theorem proved0_51 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_51 = true := by
  rw [part0_51,check,Bool.and_eq_true]
  constructor
  · exact proved0_50
  · decide +kernel

def part0_52 : Cover := (.branch part0_51 (.leaf 3))
theorem proved0_52 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_52 = true := by
  rw [part0_52,check,Bool.and_eq_true]
  constructor
  · exact proved0_51
  · decide +kernel

def part0_53 : Cover := (.branch part0_52 (.leaf 3))
theorem proved0_53 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_53 = true := by
  rw [part0_53,check,Bool.and_eq_true]
  constructor
  · exact proved0_52
  · decide +kernel

def part0_54 : Cover := (.branch part0_46 part0_53)
theorem proved0_54 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_54 = true := by
  rw [part0_54,check,Bool.and_eq_true]
  constructor
  · exact proved0_46
  · exact proved0_53

def part0_55 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_55 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_55 = true := by
  decide +kernel

def part0_56 : Cover := (.branch part0_55 (.leaf 3))
theorem proved0_56 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_56 = true := by
  rw [part0_56,check,Bool.and_eq_true]
  constructor
  · exact proved0_55
  · decide +kernel

def part0_57 : Cover := (.branch part0_56 (.leaf 3))
theorem proved0_57 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_57 = true := by
  rw [part0_57,check,Bool.and_eq_true]
  constructor
  · exact proved0_56
  · decide +kernel

def part0_58 : Cover := (.branch part0_57 (.leaf 3))
theorem proved0_58 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_58 = true := by
  rw [part0_58,check,Bool.and_eq_true]
  constructor
  · exact proved0_57
  · decide +kernel

def part0_59 : Cover := (.branch part0_54 part0_58)
theorem proved0_59 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_59 = true := by
  rw [part0_59,check,Bool.and_eq_true]
  constructor
  · exact proved0_54
  · exact proved0_58

def part0_60 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_60 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0] part0_60 = true := by
  decide +kernel

def part0_61 : Cover := (.branch part0_60 (.leaf 3))
theorem proved0_61 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0] part0_61 = true := by
  rw [part0_61,check,Bool.and_eq_true]
  constructor
  · exact proved0_60
  · decide +kernel

def part0_62 : Cover := (.branch part0_61 (.leaf 3))
theorem proved0_62 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0] part0_62 = true := by
  rw [part0_62,check,Bool.and_eq_true]
  constructor
  · exact proved0_61
  · decide +kernel

def part0_63 : Cover := (.branch part0_62 (.leaf 3))
theorem proved0_63 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1] part0_63 = true := by
  rw [part0_63,check,Bool.and_eq_true]
  constructor
  · exact proved0_62
  · decide +kernel

def part0_64 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) part0_63)
theorem proved0_64 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_64 = true := by
  rw [part0_64,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved0_63

def part0_65 : Cover := (.branch part0_64 (.leaf 3))
theorem proved0_65 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_65 = true := by
  rw [part0_65,check,Bool.and_eq_true]
  constructor
  · exact proved0_64
  · decide +kernel

def part0_66 : Cover := (.branch part0_65 (.leaf 3))
theorem proved0_66 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_66 = true := by
  rw [part0_66,check,Bool.and_eq_true]
  constructor
  · exact proved0_65
  · decide +kernel

def part0_67 : Cover := (.branch part0_66 (.leaf 3))
theorem proved0_67 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_67 = true := by
  rw [part0_67,check,Bool.and_eq_true]
  constructor
  · exact proved0_66
  · decide +kernel

def part0_68 : Cover := (.branch part0_59 part0_67)
theorem proved0_68 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_68 = true := by
  rw [part0_68,check,Bool.and_eq_true]
  constructor
  · exact proved0_59
  · exact proved0_67

def part0_69 : Cover := (.branch part0_68 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_69 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0] part0_69 = true := by
  rw [part0_69,check,Bool.and_eq_true]
  constructor
  · exact proved0_68
  · decide +kernel

def part0_70 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_70 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0] part0_70 = true := by
  decide +kernel

def part0_71 : Cover := (.branch part0_70 (.leaf 3))
theorem proved0_71 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0] part0_71 = true := by
  rw [part0_71,check,Bool.and_eq_true]
  constructor
  · exact proved0_70
  · decide +kernel

def part0_72 : Cover := (.branch part0_71 (.leaf 3))
theorem proved0_72 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0] part0_72 = true := by
  rw [part0_72,check,Bool.and_eq_true]
  constructor
  · exact proved0_71
  · decide +kernel

def part0_73 : Cover := (.branch part0_72 (.leaf 3))
theorem proved0_73 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1] part0_73 = true := by
  rw [part0_73,check,Bool.and_eq_true]
  constructor
  · exact proved0_72
  · decide +kernel

def part0_74 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) part0_73)
theorem proved0_74 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_74 = true := by
  rw [part0_74,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved0_73

def part0_75 : Cover := (.branch part0_74 (.leaf 3))
theorem proved0_75 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_75 = true := by
  rw [part0_75,check,Bool.and_eq_true]
  constructor
  · exact proved0_74
  · decide +kernel

def part0_76 : Cover := (.branch part0_75 (.leaf 3))
theorem proved0_76 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_76 = true := by
  rw [part0_76,check,Bool.and_eq_true]
  constructor
  · exact proved0_75
  · decide +kernel

def part0_77 : Cover := (.branch part0_76 (.leaf 3))
theorem proved0_77 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1] part0_77 = true := by
  rw [part0_77,check,Bool.and_eq_true]
  constructor
  · exact proved0_76
  · decide +kernel

def part0_78 : Cover := (.branch part0_69 part0_77)
theorem proved0_78 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0] part0_78 = true := by
  rw [part0_78,check,Bool.and_eq_true]
  constructor
  · exact proved0_69
  · exact proved0_77

def part0_79 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_79 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part0_79 = true := by
  decide +kernel

def part0_80 : Cover := (.branch part0_79 (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_80 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part0_80 = true := by
  rw [part0_80,check,Bool.and_eq_true]
  constructor
  · exact proved0_79
  · decide +kernel

def part0_81 : Cover := (.branch part0_80 (.leaf 3))
theorem proved0_81 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part0_81 = true := by
  rw [part0_81,check,Bool.and_eq_true]
  constructor
  · exact proved0_80
  · decide +kernel

def part0_82 : Cover := (.branch part0_81 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_82 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_82 = true := by
  rw [part0_82,check,Bool.and_eq_true]
  constructor
  · exact proved0_81
  · decide +kernel

def part0_83 : Cover := (.branch part0_82 (.leaf 3))
theorem proved0_83 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_83 = true := by
  rw [part0_83,check,Bool.and_eq_true]
  constructor
  · exact proved0_82
  · decide +kernel

def part0_84 : Cover := (.branch part0_83 (.leaf 3))
theorem proved0_84 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0] part0_84 = true := by
  rw [part0_84,check,Bool.and_eq_true]
  constructor
  · exact proved0_83
  · decide +kernel

def part0_85 : Cover := (.branch part0_84 (.leaf 3))
theorem proved0_85 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1] part0_85 = true := by
  rw [part0_85,check,Bool.and_eq_true]
  constructor
  · exact proved0_84
  · decide +kernel

def part0_86 : Cover := (.branch part0_78 part0_85)
theorem proved0_86 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0] part0_86 = true := by
  rw [part0_86,check,Bool.and_eq_true]
  constructor
  · exact proved0_78
  · exact proved0_85

def part0_87 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_87 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] part0_87 = true := by
  decide +kernel

def part0_88 : Cover := (.branch part0_87 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_88 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] part0_88 = true := by
  rw [part0_88,check,Bool.and_eq_true]
  constructor
  · exact proved0_87
  · decide +kernel

def part0_89 : Cover := (.branch part0_88 (.leaf 3))
theorem proved0_89 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] part0_89 = true := by
  rw [part0_89,check,Bool.and_eq_true]
  constructor
  · exact proved0_88
  · decide +kernel

def part0_90 : Cover := (.branch part0_89 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_90 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_90 = true := by
  rw [part0_90,check,Bool.and_eq_true]
  constructor
  · exact proved0_89
  · decide +kernel

def part0_91 : Cover := (.branch part0_90 (.leaf 3))
theorem proved0_91 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0] part0_91 = true := by
  rw [part0_91,check,Bool.and_eq_true]
  constructor
  · exact proved0_90
  · decide +kernel

def part0_92 : Cover := (.branch part0_91 (.leaf 3))
theorem proved0_92 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0] part0_92 = true := by
  rw [part0_92,check,Bool.and_eq_true]
  constructor
  · exact proved0_91
  · decide +kernel

def part0_93 : Cover := (.branch part0_92 (.leaf 3))
theorem proved0_93 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1] part0_93 = true := by
  rw [part0_93,check,Bool.and_eq_true]
  constructor
  · exact proved0_92
  · decide +kernel

def part0_94 : Cover := (.branch part0_86 part0_93)
theorem proved0_94 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0] part0_94 = true := by
  rw [part0_94,check,Bool.and_eq_true]
  constructor
  · exact proved0_86
  · exact proved0_93

def part0_95 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_95 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0] part0_95 = true := by
  decide +kernel

def part0_96 : Cover := (.branch part0_95 (.leaf 3))
theorem proved0_96 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0] part0_96 = true := by
  rw [part0_96,check,Bool.and_eq_true]
  constructor
  · exact proved0_95
  · decide +kernel

def part0_97 : Cover := (.branch part0_96 (.leaf 3))
theorem proved0_97 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0] part0_97 = true := by
  rw [part0_97,check,Bool.and_eq_true]
  constructor
  · exact proved0_96
  · decide +kernel

def part0_98 : Cover := (.branch part0_97 (.leaf 3))
theorem proved0_98 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1] part0_98 = true := by
  rw [part0_98,check,Bool.and_eq_true]
  constructor
  · exact proved0_97
  · decide +kernel

def part0_99 : Cover := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) part0_98)
theorem proved0_99 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0] part0_99 = true := by
  rw [part0_99,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved0_98

def part0_100 : Cover := (.branch part0_99 (.leaf 3))
theorem proved0_100 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0] part0_100 = true := by
  rw [part0_100,check,Bool.and_eq_true]
  constructor
  · exact proved0_99
  · decide +kernel

def part0_101 : Cover := (.branch part0_100 (.leaf 3))
theorem proved0_101 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0] part0_101 = true := by
  rw [part0_101,check,Bool.and_eq_true]
  constructor
  · exact proved0_100
  · decide +kernel

def part0_102 : Cover := (.branch part0_101 (.leaf 3))
theorem proved0_102 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,1] part0_102 = true := by
  rw [part0_102,check,Bool.and_eq_true]
  constructor
  · exact proved0_101
  · decide +kernel

def part0_103 : Cover := (.branch part0_94 part0_102)
theorem proved0_103 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0] part0_103 = true := by
  rw [part0_103,check,Bool.and_eq_true]
  constructor
  · exact proved0_94
  · exact proved0_102

def part0_104 : Cover := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3))
theorem proved0_104 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,1] part0_104 = true := by
  decide +kernel

def part0_105 : Cover := (.branch part0_103 part0_104)
theorem proved0_105 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,0] part0_105 = true := by
  rw [part0_105,check,Bool.and_eq_true]
  constructor
  · exact proved0_103
  · exact proved0_104

def part0_106 : Cover := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.branch (.leaf 3) (.leaf 3))) (.leaf 3))
theorem proved0_106 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,1,0,0] part0_106 = true := by
  decide +kernel

def part0_107 : Cover := (.branch part0_106 (.leaf 3))
theorem proved0_107 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,1,0] part0_107 = true := by
  rw [part0_107,check,Bool.and_eq_true]
  constructor
  · exact proved0_106
  · decide +kernel

def part0_108 : Cover := (.branch part0_107 (.leaf 3))
theorem proved0_108 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0,1] part0_108 = true := by
  rw [part0_108,check,Bool.and_eq_true]
  constructor
  · exact proved0_107
  · decide +kernel

def part0_109 : Cover := (.branch part0_105 part0_108)
theorem proved0_109 : check 0 [1,0,0,0,1,0,0,0,0,0,0,0] part0_109 = true := by
  rw [part0_109,check,Bool.and_eq_true]
  constructor
  · exact proved0_105
  · exact proved0_108

def part0_110 : Cover := (.branch part0_109 (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_110 : check 0 [1,0,0,0,1,0,0,0,0,0,0] part0_110 = true := by
  rw [part0_110,check,Bool.and_eq_true]
  constructor
  · exact proved0_109
  · decide +kernel

def part0_111 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.leaf 3) (.leaf 3)))
theorem proved0_111 : check 0 [1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0] part0_111 = true := by
  decide +kernel

def part0_112 : Cover := (.branch part0_111 (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_112 : check 0 [1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0] part0_112 = true := by
  rw [part0_112,check,Bool.and_eq_true]
  constructor
  · exact proved0_111
  · decide +kernel

def part0_113 : Cover := (.branch part0_112 (.leaf 3))
theorem proved0_113 : check 0 [1,0,0,0,1,0,0,0,0,0,1,0,0,0,0] part0_113 = true := by
  rw [part0_113,check,Bool.and_eq_true]
  constructor
  · exact proved0_112
  · decide +kernel

def part0_114 : Cover := (.branch part0_113 (.branch (.branch (.branch (.branch (.leaf 3) (.branch (.leaf 3) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_114 : check 0 [1,0,0,0,1,0,0,0,0,0,1,0,0,0] part0_114 = true := by
  rw [part0_114,check,Bool.and_eq_true]
  constructor
  · exact proved0_113
  · decide +kernel

def part0_115 : Cover := (.branch part0_114 (.leaf 3))
theorem proved0_115 : check 0 [1,0,0,0,1,0,0,0,0,0,1,0,0] part0_115 = true := by
  rw [part0_115,check,Bool.and_eq_true]
  constructor
  · exact proved0_114
  · decide +kernel

def part0_116 : Cover := (.branch part0_115 (.leaf 3))
theorem proved0_116 : check 0 [1,0,0,0,1,0,0,0,0,0,1,0] part0_116 = true := by
  rw [part0_116,check,Bool.and_eq_true]
  constructor
  · exact proved0_115
  · decide +kernel

def part0_117 : Cover := (.branch part0_116 (.leaf 3))
theorem proved0_117 : check 0 [1,0,0,0,1,0,0,0,0,0,1] part0_117 = true := by
  rw [part0_117,check,Bool.and_eq_true]
  constructor
  · exact proved0_116
  · decide +kernel

def part0_118 : Cover := (.branch part0_110 part0_117)
theorem proved0_118 : check 0 [1,0,0,0,1,0,0,0,0,0] part0_118 = true := by
  rw [part0_118,check,Bool.and_eq_true]
  constructor
  · exact proved0_110
  · exact proved0_117

def part0_119 : Cover := (.branch part0_118 (.leaf 3))
theorem proved0_119 : check 0 [1,0,0,0,1,0,0,0,0] part0_119 = true := by
  rw [part0_119,check,Bool.and_eq_true]
  constructor
  · exact proved0_118
  · decide +kernel

def part0_120 : Cover := (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_120 : check 0 [1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0] part0_120 = true := by
  decide +kernel

def part0_121 : Cover := (.branch part0_120 (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_121 : check 0 [1,0,0,0,1,0,0,0,1,0,0,0,0,0,0] part0_121 = true := by
  rw [part0_121,check,Bool.and_eq_true]
  constructor
  · exact proved0_120
  · decide +kernel

def part0_122 : Cover := (.branch part0_121 (.branch (.leaf 3) (.leaf 3)))
theorem proved0_122 : check 0 [1,0,0,0,1,0,0,0,1,0,0,0,0,0] part0_122 = true := by
  rw [part0_122,check,Bool.and_eq_true]
  constructor
  · exact proved0_121
  · decide +kernel

def part0_123 : Cover := (.branch part0_122 (.leaf 3))
theorem proved0_123 : check 0 [1,0,0,0,1,0,0,0,1,0,0,0,0] part0_123 = true := by
  rw [part0_123,check,Bool.and_eq_true]
  constructor
  · exact proved0_122
  · decide +kernel

def part0_124 : Cover := (.branch part0_123 (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3)) (.branch (.branch (.leaf 3) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.leaf 3)))
theorem proved0_124 : check 0 [1,0,0,0,1,0,0,0,1,0,0,0] part0_124 = true := by
  rw [part0_124,check,Bool.and_eq_true]
  constructor
  · exact proved0_123
  · decide +kernel

def part0_125 : Cover := (.branch part0_124 (.leaf 3))
theorem proved0_125 : check 0 [1,0,0,0,1,0,0,0,1,0,0] part0_125 = true := by
  rw [part0_125,check,Bool.and_eq_true]
  constructor
  · exact proved0_124
  · decide +kernel

def part0_126 : Cover := (.branch part0_125 (.leaf 3))
theorem proved0_126 : check 0 [1,0,0,0,1,0,0,0,1,0] part0_126 = true := by
  rw [part0_126,check,Bool.and_eq_true]
  constructor
  · exact proved0_125
  · decide +kernel

def part0_127 : Cover := (.branch part0_126 (.leaf 3))
theorem proved0_127 : check 0 [1,0,0,0,1,0,0,0,1] part0_127 = true := by
  rw [part0_127,check,Bool.and_eq_true]
  constructor
  · exact proved0_126
  · decide +kernel

def part0_128 : Cover := (.branch part0_119 part0_127)
theorem proved0_128 : check 0 [1,0,0,0,1,0,0,0] part0_128 = true := by
  rw [part0_128,check,Bool.and_eq_true]
  constructor
  · exact proved0_119
  · exact proved0_127

def part0_129 : Cover := (.branch part0_128 (.leaf 3))
theorem proved0_129 : check 0 [1,0,0,0,1,0,0] part0_129 = true := by
  rw [part0_129,check,Bool.and_eq_true]
  constructor
  · exact proved0_128
  · decide +kernel

def part0_130 : Cover := (.branch part0_129 (.leaf 3))
theorem proved0_130 : check 0 [1,0,0,0,1,0] part0_130 = true := by
  rw [part0_130,check,Bool.and_eq_true]
  constructor
  · exact proved0_129
  · decide +kernel

def part0_131 : Cover := (.branch part0_130 (.leaf 3))
theorem proved0_131 : check 0 [1,0,0,0,1] part0_131 = true := by
  rw [part0_131,check,Bool.and_eq_true]
  constructor
  · exact proved0_130
  · decide +kernel

def part0_132 : Cover := (.branch (.leaf 3) part0_131)
theorem proved0_132 : check 0 [1,0,0,0] part0_132 = true := by
  rw [part0_132,check,Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact proved0_131

def part0_133 : Cover := (.branch part0_132 (.leaf 3))
theorem proved0_133 : check 0 [1,0,0] part0_133 = true := by
  rw [part0_133,check,Bool.and_eq_true]
  constructor
  · exact proved0_132
  · decide +kernel

def part0_134 : Cover := (.branch part0_133 (.leaf 3))
theorem proved0_134 : check 0 [1,0] part0_134 = true := by
  rw [part0_134,check,Bool.and_eq_true]
  constructor
  · exact proved0_133
  · decide +kernel

def part0_135 : Cover := (.branch part0_134 (.leaf 3))
theorem proved0_135 : check 0 [1] part0_135 = true := by
  rw [part0_135,check,Bool.and_eq_true]
  constructor
  · exact proved0_134
  · decide +kernel

theorem complete0 : ∃ tree, check 0 [letter 0] tree = true :=
  ⟨part0_135,proved0_135⟩

#print axioms FourPhase.Strip.complete0
end FourPhase.Strip
