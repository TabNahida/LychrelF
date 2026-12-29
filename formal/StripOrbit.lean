import StripRead
import OrbitLiteral

/-! Check the actual 196 orbit in two segments and exhibit a different
input at each sharp threshold. The width lists are checked by
EndAgreement.sound and independently by scripts/decimal_strip.py. -/
namespace DecimalStrip
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def x260 : Nat := 1012162441407446053213140909072930257677066285672601360834538053216166592570676862028280909141302351644694244161219
private def widths260 : List Nat := [
    3,3,4,4,5,5,5,6,7,8,8,8,8,9,9,9,9,10,10,11,
    11,12,12,12,13,13,14,14,15,15,16,16,16,17,17,18,18,19,19,19,
    20,20,20,21,21,22,22,23,23,24,24,25,25,26,26,27,27,28,28,29,
    29,30,30,31,31,32,32,33,33,34,34,34,35,35,35,36,36,37,37,38,
    38,39,39,39,40,40,41,41,42,42,43,43,43,44,44,45,45,46,46,47,
    47,47,48,48,49,49,50,50,50,51,51,52,52,52,52,53,53,53,53,54,
    54,55,55,56,56,57,57,58,58,58,59,59,60,60,61,61,61,62,62,63,
    63,64,64,64,65,65,66,66,66,66,67,67,67,67,68,68,69,69,70,70,
    70,71,71,72,72,73,73,73,74,74,75,75,76,76,77,77,78,78,79,79,
    80,80,81,81,82,82,82,83,83,83,84,84,85,85,86,86,86,87,87,88,
    88,89,89,90,90,91,91,92,92,92,93,93,94,94,95,95,95,96,96,97,
    97,97,97,98,98,99,99,100,100,100,101,101,102,102,103,103,104,104,105,105,
    106,106,107,107,108,108,108,109,109,109,110,111,112,112,112,112,113,113,113,114]

theorem at260 : O 196 260=x260 := by
  have e : EndAgreement.march 10 7 196 widths260=some x260 := by decide +kernel
  exact EndAgreement.sound ten e

private def x406 : Nat := 1051714681232980323029272484106129326230141792461951615122199152266445270505731548935412238942214528955038495171444662261902221505259264188241031524031590495173821322980332077408150
private def widths406 : List Nat := [
    115,116,116,116,116,116,117,117,118,118,119,119,120,120,121,121,122,122,123,123,
    124,124,125,125,126,126,127,127,128,128,129,129,129,130,130,130,131,131,132,132,
    133,133,134,134,135,135,136,136,137,137,138,138,139,139,139,140,140,141,141,142,
    142,142,143,143,143,144,145,146,146,146,146,146,147,147,148,148,149,149,150,150,
    151,151,152,152,153,153,153,154,154,155,155,156,156,157,157,158,158,159,159,160,
    160,161,161,162,162,162,163,163,163,164,164,165,165,166,166,167,167,168,168,169,
    169,169,170,170,170,171,171,172,172,173,173,174,174,174,175,175,176,176,177,177,
    177,178,178,178,179,180]

theorem at406 : O 196 406=x406 := by
  have e : EndAgreement.march 10 8 x260 widths406=some x406 := by decide +kernel
  exact OrbitLiteral.follow at260 (EndAgreement.sound ten e)

theorem orbit_six :
    let x := O 196 260
    let y := x + 10^92
    W x=115 ∧ W y=115 ∧ W (Middle.next 10 x)=116 ∧
    readings x 22 5=readings y 22 5 ∧
    X x 22 1=⟨9,10⟩ ∧ X y 22 1=⟨10,11⟩ ∧
    readings x 22 6≠readings y 22 6 := by
  rw [at260]
  dsimp only
  simp only [Fast.size_eq,Fast.first_eq,Fast.log_eq,Fast.advance_eq]
  decide +kernel

theorem orbit_nine :
    let x := O 196 406
    let y := x - 10^97
    W x=181 ∧ W y=181 ∧
    readings x 83 8=readings y 83 8 ∧
    X x 83 1=⟨17,18⟩ ∧ X y 83 1=⟨15,18⟩ ∧
    readings x 83 9≠readings y 83 9 := by
  rw [at406]
  dsimp only
  simp only [Fast.size_eq,Fast.first_eq,Fast.log_eq]
  decide +kernel

#print axioms DecimalStrip.orbit_six
#print axioms DecimalStrip.orbit_nine
end DecimalStrip
