import DecimalChart

/-! Split the finite computation into small lemmas to bound peak memory.
    Each leaf is evaluated by the kernel, with no external decision oracle. -/
namespace FourPhase.Graph.Chart
set_option maxRecDepth 48000
set_option maxHeartbeats 64000000

theorem merge {g a b : Book} (x : allOK g a = true) (y : allOK g b = true) :
    allOK g (.fork a b) = true := Bool.and_eq_true_iff.mpr ⟨x,y⟩
theorem block0 : allOK book part64_0 = true := by decide +kernel
theorem block1 : allOK book part64_1 = true := by decide +kernel
theorem block2 : allOK book part64_2 = true := by decide +kernel
theorem block3 : allOK book part64_3 = true := by decide +kernel
theorem block4 : allOK book part64_4 = true := by decide +kernel
theorem block5 : allOK book part64_5 = true := by decide +kernel
theorem block6 : allOK book part64_6 = true := by decide +kernel
theorem block7 : allOK book part64_7 = true := by decide +kernel
theorem block8 : allOK book part64_8 = true := by decide +kernel
theorem block9 : allOK book part64_9 = true := by decide +kernel
theorem block10 : allOK book part64_10 = true := by decide +kernel
theorem block11 : allOK book part64_11 = true := by decide +kernel
theorem block12 : allOK book part64_12 = true := by decide +kernel
theorem block13 : allOK book part64_13 = true := by decide +kernel
theorem block14 : allOK book part64_14 = true := by decide +kernel
theorem block15 : allOK book part64_15 = true := by decide +kernel
theorem block16 : allOK book part64_16 = true := by decide +kernel
theorem block17 : allOK book part64_17 = true := by decide +kernel
theorem block18 : allOK book part64_18 = true := by decide +kernel
theorem block19 : allOK book part64_19 = true := by decide +kernel
theorem block20 : allOK book part64_20 = true := by decide +kernel
theorem block21 : allOK book part64_21 = true := by decide +kernel
theorem block22 : allOK book part64_22 = true := by decide +kernel
theorem block23 : allOK book part64_23 = true := by decide +kernel
theorem block24 : allOK book part64_24 = true := by decide +kernel
theorem block25 : allOK book part64_25 = true := by decide +kernel
theorem block26 : allOK book part64_26 = true := by decide +kernel
theorem block27 : allOK book part64_27 = true := by decide +kernel
theorem block28 : allOK book part64_28 = true := by decide +kernel
theorem block29 : allOK book part64_29 = true := by decide +kernel
theorem block30 : allOK book part64_30 = true := by decide +kernel
theorem block31 : allOK book part64_31 = true := by decide +kernel
theorem block32 : allOK book part64_32 = true := by decide +kernel
theorem block33 : allOK book part64_33 = true := by decide +kernel
theorem block34 : allOK book part64_34 = true := by decide +kernel
theorem block35 : allOK book part64_35 = true := by decide +kernel
theorem block36 : allOK book part64_36 = true := by decide +kernel
theorem block37 : allOK book part64_37 = true := by decide +kernel
theorem block38 : allOK book part64_38 = true := by decide +kernel
theorem block39 : allOK book part64_39 = true := by decide +kernel
theorem block40 : allOK book part64_40 = true := by decide +kernel
theorem block41 : allOK book part64_41 = true := by decide +kernel
theorem block42 : allOK book part64_42 = true := by decide +kernel
theorem block43 : allOK book part64_43 = true := by decide +kernel
theorem block44 : allOK book part64_44 = true := by decide +kernel
theorem block45 : allOK book part64_45 = true := by decide +kernel
theorem block46 : allOK book part64_46 = true := by decide +kernel
theorem block47 : allOK book part64_47 = true := by decide +kernel
theorem block48 : allOK book part64_48 = true := by decide +kernel
theorem block49 : allOK book part64_49 = true := by decide +kernel
theorem block50 : allOK book part64_50 = true := by decide +kernel
theorem block51 : allOK book part64_51 = true := by decide +kernel
theorem block52 : allOK book part64_52 = true := by decide +kernel
theorem block53 : allOK book part64_53 = true := by decide +kernel
theorem block54 : allOK book part64_54 = true := by decide +kernel
theorem block55 : allOK book part64_55 = true := by decide +kernel
theorem block56 : allOK book part64_56 = true := by decide +kernel
theorem block57 : allOK book part64_57 = true := by decide +kernel
theorem block58 : allOK book part64_58 = true := by decide +kernel
theorem block59 : allOK book part64_59 = true := by decide +kernel
theorem block60 : allOK book part64_60 = true := by decide +kernel
theorem block61 : allOK book part64_61 = true := by decide +kernel
theorem block62 : allOK book part64_62 = true := by decide +kernel
theorem block63 : allOK book part64_63 = true := by decide +kernel

theorem certified : Valid book :=
  (merge (merge (merge (merge (merge (merge block0 block32) (merge block16 block48)) (merge (merge block8 block40) (merge block24 block56))) (merge (merge (merge block4 block36) (merge block20 block52)) (merge (merge block12 block44) (merge block28 block60)))) (merge (merge (merge (merge block2 block34) (merge block18 block50)) (merge (merge block10 block42) (merge block26 block58))) (merge (merge (merge block6 block38) (merge block22 block54)) (merge (merge block14 block46) (merge block30 block62))))) (merge (merge (merge (merge (merge block1 block33) (merge block17 block49)) (merge (merge block9 block41) (merge block25 block57))) (merge (merge (merge block5 block37) (merge block21 block53)) (merge (merge block13 block45) (merge block29 block61)))) (merge (merge (merge (merge block3 block35) (merge block19 block51)) (merge (merge block11 block43) (merge block27 block59))) (merge (merge (merge block7 block39) (merge block23 block55)) (merge (merge block15 block47) (merge block31 block63))))))

#print axioms FourPhase.Graph.Chart.certified
end FourPhase.Graph.Chart
