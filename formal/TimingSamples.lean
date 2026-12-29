import CodeTour

namespace DecimalTiming
open DecimalCoding (cycle Span inspect_ok)
set_option maxHeartbeats 175000000
set_option maxRecDepth 131072

/-- The portion of the 53-step word starting at phase i. We use
    only i < 53 and n ≤ 106. -/
def modes (i n : Nat) := ((cycle++cycle++cycle).drop i).take n

theorem pair3 :
    Span (modes 0 106) [0,9,5]
      [0,9,5] 54139631242596018040554294256978 10568200984253052210 ∧
    Span (modes 25 106) [7,17,15]
      [7,17,15] 54139631242596018040554294256978 16600924871582395080 := by
  exact ⟨inspect_ok (m:=15901578237318013957310546710656) (by decide +kernel),
         inspect_ok (m:=167203440103704913522580261442) (by decide +kernel)⟩

theorem pair4 :
    Span (modes 15 79) [6,14,0,0]
      [4,4,12,11] 409262532565691264215638 475922268465874 ∧
    Span (modes 35 79) [5,4,6,0]
      [3,6,5,4] 409262532565691264215638 50163802252982 := by
  exact ⟨inspect_ok (m:=113494773641744312434688) (by decide +kernel),
         inspect_ok (m:=56848709695037390192640) (by decide +kernel)⟩

theorem pair5 :
    Span (modes 20 72) [5,0,8,4,3]
      [0,7,8,8,6] 2846947503508534186666 3140265971926 ∧
    Span (modes 37 72) [7,5,16,1,9]
      [6,10,6,9,15] 2846947503508534186666 6089198836617 := by
  exact ⟨inspect_ok (m:=2071241919662988984320) (by decide +kernel),
         inspect_ok (m:=3247371178421920989184) (by decide +kernel)⟩

theorem pair7 :
    Span (modes 21 71) [7,8,6,17,1,17,11]
      [0,7,3,12,3,12,6] 1371207977611770057386 4239777599702 ∧
    Span (modes 38 71) [7,9,9,17,1,12,9]
      [6,12,7,6,9,13,8] 1371207977611770057386 7188710464393 := by
  exact ⟨inspect_ok (m:=1863698070194362515456) (by decide +kernel),
         inspect_ok (m:=1778472099956194803712) (by decide +kernel)⟩

theorem pair16 :
    Span (modes 21 67) [7,8,6,17,1,17,12,10,10,12,7,11,0,0,9,15]
      [17,12,6,7,14,13,7,6,9,9,11,10,10,10,2,11] 85700498600735628597 1059944399893 ∧
    Span (modes 38 67) [7,17,0,15,13,10,3,9,0,0,0,0,0,0,0,0]
      [17,15,9,9,9,18,8,9,13,14,5,9,11,7,9,10] 85700498600735628597 1797177616044 := by
  exact ⟨inspect_ok (m:=3458931639587962880) (by decide +kernel),
         inspect_ok (m:=86270267279463) (by decide +kernel)⟩

end DecimalTiming
