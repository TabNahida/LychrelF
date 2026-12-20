import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part266 : scan (.fork 59 deck) 1 7 7 f266 2 14 140 = true := by decide +kernel
theorem part5082 : scan (.fork 59 deck) 1 7 6 f5082 3 924 1419 = true := by decide +kernel
theorem part96662 : scan (.fork 59 deck) 1 7 5 f96662 4 10424 14249 = true := by decide +kernel
theorem part96663 : scan (.fork 59 deck) 1 7 5 f96663 4 11424 14250 = true := by decide +kernel
theorem part96671 : scan (.fork 59 deck) 1 7 5 f96671 4 19424 14258 = true := by decide +kernel
theorem part5087 : scan (.fork 59 deck) 1 7 6 f5087 3 1424 1424 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96662
  · apply takeCell
    · decide +kernel
    · exact part96663
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96671

theorem part96674 : scan (.fork 59 deck) 1 7 5 f96674 4 3524 14252 = true := by decide +kernel
theorem part96675 : scan (.fork 59 deck) 1 7 5 f96675 4 4524 14253 = true := by decide +kernel
theorem part96682 : scan (.fork 59 deck) 1 7 5 f96682 4 11524 14260 = true := by decide +kernel
theorem part96683 : scan (.fork 59 deck) 1 7 5 f96683 4 12524 14261 = true := by decide +kernel
theorem part96686 : scan (.fork 59 deck) 1 7 5 f96686 4 15524 14264 = true := by decide +kernel
theorem part96687 : scan (.fork 59 deck) 1 7 5 f96687 4 16524 14265 = true := by decide +kernel
theorem part96690 : scan (.fork 59 deck) 1 7 5 f96690 4 19524 14268 = true := by decide +kernel
theorem part5088 : scan (.fork 59 deck) 1 7 6 f5088 3 1524 1425 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96674
  · apply takeCell
    · decide +kernel
    · exact part96675
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96682
  · apply takeCell
    · decide +kernel
    · exact part96683
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96686
  · apply takeCell
    · decide +kernel
    · exact part96687
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96690

theorem part5089 : scan (.fork 59 deck) 1 7 6 f5089 3 1624 1426 = true := by decide +kernel
theorem part5090 : scan (.fork 59 deck) 1 7 6 f5090 3 1724 1427 = true := by decide +kernel
theorem part267 : scan (.fork 59 deck) 1 7 7 f267 2 24 141 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5082
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5087
  · apply takeCell
    · decide +kernel
    · exact part5088
  · apply takeCell
    · decide +kernel
    · exact part5089
  · apply takeCell
    · decide +kernel
    · exact part5090
  · decide +kernel

theorem part5092 : scan (.fork 59 deck) 1 7 6 f5092 3 34 1420 = true := by decide +kernel
theorem part5094 : scan (.fork 59 deck) 1 7 6 f5094 3 234 1422 = true := by decide +kernel
theorem part96807 : scan (.fork 59 deck) 1 7 5 f96807 4 2334 14232 = true := by decide +kernel
theorem part96808 : scan (.fork 59 deck) 1 7 5 f96808 4 3334 14233 = true := by decide +kernel
theorem part96809 : scan (.fork 59 deck) 1 7 5 f96809 4 4334 14234 = true := by decide +kernel
theorem part96810 : scan (.fork 59 deck) 1 7 5 f96810 4 5334 14235 = true := by decide +kernel
theorem part96811 : scan (.fork 59 deck) 1 7 5 f96811 4 6334 14236 = true := by decide +kernel
theorem part96812 : scan (.fork 59 deck) 1 7 5 f96812 4 7334 14237 = true := by decide +kernel
theorem part96814 : scan (.fork 59 deck) 1 7 5 f96814 4 9334 14239 = true := by decide +kernel
theorem part96820 : scan (.fork 59 deck) 1 7 5 f96820 4 15334 14245 = true := by decide +kernel
theorem part5095 : scan (.fork 59 deck) 1 7 6 f5095 3 334 1423 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96807
  · apply takeCell
    · decide +kernel
    · exact part96808
  · apply takeCell
    · decide +kernel
    · exact part96809
  · apply takeCell
    · decide +kernel
    · exact part96810
  · apply takeCell
    · decide +kernel
    · exact part96811
  · apply takeCell
    · decide +kernel
    · exact part96812
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96814
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96820
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part96824 : scan (.fork 59 deck) 1 7 5 f96824 4 434 14240 = true := by decide +kernel
theorem part96825 : scan (.fork 59 deck) 1 7 5 f96825 4 1434 14241 = true := by decide +kernel
theorem part96827 : scan (.fork 59 deck) 1 7 5 f96827 4 3434 14243 = true := by decide +kernel
theorem part96828 : scan (.fork 59 deck) 1 7 5 f96828 4 4434 14244 = true := by decide +kernel
theorem part96829 : scan (.fork 59 deck) 1 7 5 f96829 4 5434 14245 = true := by decide +kernel
theorem part96830 : scan (.fork 59 deck) 1 7 5 f96830 4 6434 14246 = true := by decide +kernel
theorem part96832 : scan (.fork 59 deck) 1 7 5 f96832 4 8434 14248 = true := by decide +kernel
theorem part96836 : scan (.fork 59 deck) 1 7 5 f96836 4 12434 14252 = true := by decide +kernel
theorem part96837 : scan (.fork 59 deck) 1 7 5 f96837 4 13434 14253 = true := by decide +kernel
theorem part96838 : scan (.fork 59 deck) 1 7 5 f96838 4 14434 14254 = true := by decide +kernel
theorem part5096 : scan (.fork 59 deck) 1 7 6 f5096 3 434 1424 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part96824
  · apply takeCell
    · decide +kernel
    · exact part96825
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96827
  · apply takeCell
    · decide +kernel
    · exact part96828
  · apply takeCell
    · decide +kernel
    · exact part96829
  · apply takeCell
    · decide +kernel
    · exact part96830
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96832
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96836
  · apply takeCell
    · decide +kernel
    · exact part96837
  · apply takeCell
    · decide +kernel
    · exact part96838
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1840720 : scan (.fork 59 deck) 1 7 4 f1840720 5 18634 142780 = true := by decide +kernel
theorem part1840724 : scan (.fork 59 deck) 1 7 4 f1840724 5 58634 142784 = true := by decide +kernel
theorem part1840726 : scan (.fork 59 deck) 1 7 4 f1840726 5 78634 142786 = true := by decide +kernel
theorem part1840728 : scan (.fork 59 deck) 1 7 4 f1840728 5 98634 142788 = true := by decide +kernel
theorem part1840730 : scan (.fork 59 deck) 1 7 4 f1840730 5 118634 142790 = true := by decide +kernel
theorem part1840734 : scan (.fork 59 deck) 1 7 4 f1840734 5 158634 142794 = true := by decide +kernel
theorem part96880 : scan (.fork 59 deck) 1 7 5 f96880 4 18634 14278 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1840720
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1840724
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1840726
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1840728
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1840730
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1840734
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5098 : scan (.fork 59 deck) 1 7 6 f5098 3 634 1426 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96880

theorem part96881 : scan (.fork 59 deck) 1 7 5 f96881 4 734 14270 = true := by decide +kernel
theorem part96882 : scan (.fork 59 deck) 1 7 5 f96882 4 1734 14271 = true := by decide +kernel
theorem part96883 : scan (.fork 59 deck) 1 7 5 f96883 4 2734 14272 = true := by decide +kernel
theorem part96890 : scan (.fork 59 deck) 1 7 5 f96890 4 9734 14279 = true := by decide +kernel
theorem part96891 : scan (.fork 59 deck) 1 7 5 f96891 4 10734 14280 = true := by decide +kernel
theorem part96892 : scan (.fork 59 deck) 1 7 5 f96892 4 11734 14281 = true := by decide +kernel
theorem part96893 : scan (.fork 59 deck) 1 7 5 f96893 4 12734 14282 = true := by decide +kernel
theorem part96895 : scan (.fork 59 deck) 1 7 5 f96895 4 14734 14284 = true := by decide +kernel
theorem part96896 : scan (.fork 59 deck) 1 7 5 f96896 4 15734 14285 = true := by decide +kernel
theorem part96897 : scan (.fork 59 deck) 1 7 5 f96897 4 16734 14286 = true := by decide +kernel
theorem part5099 : scan (.fork 59 deck) 1 7 6 f5099 3 734 1427 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part96881
  · apply takeCell
    · decide +kernel
    · exact part96882
  · apply takeCell
    · decide +kernel
    · exact part96883
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96890
  · apply takeCell
    · decide +kernel
    · exact part96891
  · apply takeCell
    · decide +kernel
    · exact part96892
  · apply takeCell
    · decide +kernel
    · exact part96893
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96895
  · apply takeCell
    · decide +kernel
    · exact part96896
  · apply takeCell
    · decide +kernel
    · exact part96897
  · decide +kernel
  · decide +kernel

theorem part96900 : scan (.fork 59 deck) 1 7 5 f96900 4 834 14280 = true := by decide +kernel
theorem part96901 : scan (.fork 59 deck) 1 7 5 f96901 4 1834 14281 = true := by decide +kernel
theorem part96903 : scan (.fork 59 deck) 1 7 5 f96903 4 3834 14283 = true := by decide +kernel
theorem part96904 : scan (.fork 59 deck) 1 7 5 f96904 4 4834 14284 = true := by decide +kernel
theorem part96905 : scan (.fork 59 deck) 1 7 5 f96905 4 5834 14285 = true := by decide +kernel
theorem part96907 : scan (.fork 59 deck) 1 7 5 f96907 4 7834 14287 = true := by decide +kernel
theorem part1841255 : scan (.fork 59 deck) 1 7 4 f1841255 5 38834 142883 = true := by decide +kernel
theorem part1841256 : scan (.fork 59 deck) 1 7 4 f1841256 5 48834 142884 = true := by decide +kernel
theorem part1841264 : scan (.fork 59 deck) 1 7 4 f1841264 5 128834 142892 = true := by decide +kernel
theorem part1841267 : scan (.fork 59 deck) 1 7 4 f1841267 5 158834 142895 = true := by decide +kernel
theorem part1841268 : scan (.fork 59 deck) 1 7 4 f1841268 5 168834 142896 = true := by decide +kernel
theorem part96908 : scan (.fork 59 deck) 1 7 5 f96908 4 8834 14288 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1841255
  · apply takeCell
    · decide +kernel
    · exact part1841256
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1841264
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1841267
  · apply takeCell
    · decide +kernel
    · exact part1841268
  · decide +kernel
  · decide +kernel

theorem part96909 : scan (.fork 59 deck) 1 7 5 f96909 4 9834 14289 = true := by decide +kernel
theorem part96910 : scan (.fork 59 deck) 1 7 5 f96910 4 10834 14290 = true := by decide +kernel
theorem part96911 : scan (.fork 59 deck) 1 7 5 f96911 4 11834 14291 = true := by decide +kernel
theorem part96912 : scan (.fork 59 deck) 1 7 5 f96912 4 12834 14292 = true := by decide +kernel
theorem part96913 : scan (.fork 59 deck) 1 7 5 f96913 4 13834 14293 = true := by decide +kernel
theorem part96916 : scan (.fork 59 deck) 1 7 5 f96916 4 16834 14296 = true := by decide +kernel
theorem part96917 : scan (.fork 59 deck) 1 7 5 f96917 4 17834 14297 = true := by decide +kernel
theorem part5100 : scan (.fork 59 deck) 1 7 6 f5100 3 834 1428 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part96900
  · apply takeCell
    · decide +kernel
    · exact part96901
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96903
  · apply takeCell
    · decide +kernel
    · exact part96904
  · apply takeCell
    · decide +kernel
    · exact part96905
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96907
  · apply takeCell
    · decide +kernel
    · exact part96908
  · apply takeCell
    · decide +kernel
    · exact part96909
  · apply takeCell
    · decide +kernel
    · exact part96910
  · apply takeCell
    · decide +kernel
    · exact part96911
  · apply takeCell
    · decide +kernel
    · exact part96912
  · apply takeCell
    · decide +kernel
    · exact part96913
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96916
  · apply takeCell
    · decide +kernel
    · exact part96917
  · decide +kernel

theorem part96963 : scan (.fork 59 deck) 1 7 5 f96963 4 7134 14316 = true := by decide +kernel
theorem part96964 : scan (.fork 59 deck) 1 7 5 f96964 4 8134 14317 = true := by decide +kernel
theorem part96966 : scan (.fork 59 deck) 1 7 5 f96966 4 10134 14319 = true := by decide +kernel
theorem part96967 : scan (.fork 59 deck) 1 7 5 f96967 4 11134 14320 = true := by decide +kernel
theorem part96971 : scan (.fork 59 deck) 1 7 5 f96971 4 15134 14324 = true := by decide +kernel
theorem part96972 : scan (.fork 59 deck) 1 7 5 f96972 4 16134 14325 = true := by decide +kernel
theorem part96973 : scan (.fork 59 deck) 1 7 5 f96973 4 17134 14326 = true := by decide +kernel
theorem part5103 : scan (.fork 59 deck) 1 7 6 f5103 3 1134 1431 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96963
  · apply takeCell
    · decide +kernel
    · exact part96964
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96966
  · apply takeCell
    · decide +kernel
    · exact part96967
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96971
  · apply takeCell
    · decide +kernel
    · exact part96972
  · apply takeCell
    · decide +kernel
    · exact part96973
  · decide +kernel
  · decide +kernel

theorem part96976 : scan (.fork 59 deck) 1 7 5 f96976 4 1234 14320 = true := by decide +kernel
theorem part96979 : scan (.fork 59 deck) 1 7 5 f96979 4 4234 14323 = true := by decide +kernel
theorem part96980 : scan (.fork 59 deck) 1 7 5 f96980 4 5234 14324 = true := by decide +kernel
theorem part96987 : scan (.fork 59 deck) 1 7 5 f96987 4 12234 14331 = true := by decide +kernel
theorem part96988 : scan (.fork 59 deck) 1 7 5 f96988 4 13234 14332 = true := by decide +kernel
theorem part96989 : scan (.fork 59 deck) 1 7 5 f96989 4 14234 14333 = true := by decide +kernel
theorem part96992 : scan (.fork 59 deck) 1 7 5 f96992 4 17234 14336 = true := by decide +kernel
theorem part5104 : scan (.fork 59 deck) 1 7 6 f5104 3 1234 1432 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part96976
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96979
  · apply takeCell
    · decide +kernel
    · exact part96980
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96987
  · apply takeCell
    · decide +kernel
    · exact part96988
  · apply takeCell
    · decide +kernel
    · exact part96989
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part96992
  · decide +kernel
  · decide +kernel

theorem part96995 : scan (.fork 59 deck) 1 7 5 f96995 4 1334 14330 = true := by decide +kernel
theorem part1842924 : scan (.fork 59 deck) 1 7 4 f1842924 5 2334 143310 = true := by decide +kernel
theorem part1842934 : scan (.fork 59 deck) 1 7 4 f1842934 5 102334 143320 = true := by decide +kernel
theorem part1842935 : scan (.fork 59 deck) 1 7 4 f1842935 5 112334 143321 = true := by decide +kernel
theorem part1842936 : scan (.fork 59 deck) 1 7 4 f1842936 5 122334 143322 = true := by decide +kernel
theorem part1842937 : scan (.fork 59 deck) 1 7 4 f1842937 5 132334 143323 = true := by decide +kernel
theorem part1842938 : scan (.fork 59 deck) 1 7 4 f1842938 5 142334 143324 = true := by decide +kernel
theorem part96996 : scan (.fork 59 deck) 1 7 5 f96996 4 2334 14331 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1842924
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1842934
  · apply takeCell
    · decide +kernel
    · exact part1842935
  · apply takeCell
    · decide +kernel
    · exact part1842936
  · apply takeCell
    · decide +kernel
    · exact part1842937
  · apply takeCell
    · decide +kernel
    · exact part1842938
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5105 : scan (.fork 59 deck) 1 7 6 f5105 3 1334 1433 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part96995
  · apply takeCell
    · decide +kernel
    · exact part96996
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5106 : scan (.fork 59 deck) 1 7 6 f5106 3 1434 1434 = true := by decide +kernel
theorem part97039 : scan (.fork 59 deck) 1 7 5 f97039 4 7534 14356 = true := by decide +kernel
theorem part97040 : scan (.fork 59 deck) 1 7 5 f97040 4 8534 14357 = true := by decide +kernel
theorem part97042 : scan (.fork 59 deck) 1 7 5 f97042 4 10534 14359 = true := by decide +kernel
theorem part1843826 : scan (.fork 59 deck) 1 7 4 f1843826 5 101534 143609 = true := by decide +kernel
theorem part1843827 : scan (.fork 59 deck) 1 7 4 f1843827 5 111534 143610 = true := by decide +kernel
theorem part1843828 : scan (.fork 59 deck) 1 7 4 f1843828 5 121534 143611 = true := by decide +kernel
theorem part1843830 : scan (.fork 59 deck) 1 7 4 f1843830 5 141534 143613 = true := by decide +kernel
theorem part1843834 : scan (.fork 59 deck) 1 7 4 f1843834 5 181534 143617 = true := by decide +kernel
theorem part1843835 : scan (.fork 59 deck) 1 7 4 f1843835 5 191534 143618 = true := by decide +kernel
theorem part97043 : scan (.fork 59 deck) 1 7 5 f97043 4 11534 14360 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1843826
  · apply takeCell
    · decide +kernel
    · exact part1843827
  · apply takeCell
    · decide +kernel
    · exact part1843828
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1843830
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1843834
  · apply takeCell
    · decide +kernel
    · exact part1843835

theorem part97044 : scan (.fork 59 deck) 1 7 5 f97044 4 12534 14361 = true := by decide +kernel
theorem part97045 : scan (.fork 59 deck) 1 7 5 f97045 4 13534 14362 = true := by decide +kernel
theorem part97047 : scan (.fork 59 deck) 1 7 5 f97047 4 15534 14364 = true := by decide +kernel
theorem part97048 : scan (.fork 59 deck) 1 7 5 f97048 4 16534 14365 = true := by decide +kernel
theorem part97049 : scan (.fork 59 deck) 1 7 5 f97049 4 17534 14366 = true := by decide +kernel
theorem part5107 : scan (.fork 59 deck) 1 7 6 f5107 3 1534 1435 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97039
  · apply takeCell
    · decide +kernel
    · exact part97040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97042
  · apply takeCell
    · decide +kernel
    · exact part97043
  · apply takeCell
    · decide +kernel
    · exact part97044
  · apply takeCell
    · decide +kernel
    · exact part97045
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97047
  · apply takeCell
    · decide +kernel
    · exact part97048
  · apply takeCell
    · decide +kernel
    · exact part97049
  · decide +kernel
  · decide +kernel

theorem part1843988 : scan (.fork 59 deck) 1 7 4 f1843988 5 1634 143600 = true := by decide +kernel
theorem part1843992 : scan (.fork 59 deck) 1 7 4 f1843992 5 41634 143604 = true := by decide +kernel
theorem part1843993 : scan (.fork 59 deck) 1 7 4 f1843993 5 51634 143605 = true := by decide +kernel
theorem part1844000 : scan (.fork 59 deck) 1 7 4 f1844000 5 121634 143612 = true := by decide +kernel
theorem part1844001 : scan (.fork 59 deck) 1 7 4 f1844001 5 131634 143613 = true := by decide +kernel
theorem part97052 : scan (.fork 59 deck) 1 7 5 f97052 4 1634 14360 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1843988
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1843992
  · apply takeCell
    · decide +kernel
    · exact part1843993
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1844000
  · apply takeCell
    · decide +kernel
    · exact part1844001
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part97054 : scan (.fork 59 deck) 1 7 5 f97054 4 3634 14362 = true := by decide +kernel
theorem part97055 : scan (.fork 59 deck) 1 7 5 f97055 4 4634 14363 = true := by decide +kernel
theorem part97056 : scan (.fork 59 deck) 1 7 5 f97056 4 5634 14364 = true := by decide +kernel
theorem part97059 : scan (.fork 59 deck) 1 7 5 f97059 4 8634 14367 = true := by decide +kernel
theorem part1844143 : scan (.fork 59 deck) 1 7 4 f1844143 5 39634 143683 = true := by decide +kernel
theorem part1844144 : scan (.fork 59 deck) 1 7 4 f1844144 5 49634 143684 = true := by decide +kernel
theorem part1844148 : scan (.fork 59 deck) 1 7 4 f1844148 5 89634 143688 = true := by decide +kernel
theorem part1844152 : scan (.fork 59 deck) 1 7 4 f1844152 5 129634 143692 = true := by decide +kernel
theorem part1844156 : scan (.fork 59 deck) 1 7 4 f1844156 5 169634 143696 = true := by decide +kernel
theorem part97060 : scan (.fork 59 deck) 1 7 5 f97060 4 9634 14368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1844143
  · apply takeCell
    · decide +kernel
    · exact part1844144
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1844148
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1844152
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1844156
  · decide +kernel
  · decide +kernel

theorem part97061 : scan (.fork 59 deck) 1 7 5 f97061 4 10634 14369 = true := by decide +kernel
theorem part97062 : scan (.fork 59 deck) 1 7 5 f97062 4 11634 14370 = true := by decide +kernel
theorem part97063 : scan (.fork 59 deck) 1 7 5 f97063 4 12634 14371 = true := by decide +kernel
theorem part97064 : scan (.fork 59 deck) 1 7 5 f97064 4 13634 14372 = true := by decide +kernel
theorem part97068 : scan (.fork 59 deck) 1 7 5 f97068 4 17634 14376 = true := by decide +kernel
theorem part97069 : scan (.fork 59 deck) 1 7 5 f97069 4 18634 14377 = true := by decide +kernel
theorem part97070 : scan (.fork 59 deck) 1 7 5 f97070 4 19634 14378 = true := by decide +kernel
theorem part5108 : scan (.fork 59 deck) 1 7 6 f5108 3 1634 1436 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part97052
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97054
  · apply takeCell
    · decide +kernel
    · exact part97055
  · apply takeCell
    · decide +kernel
    · exact part97056
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97059
  · apply takeCell
    · decide +kernel
    · exact part97060
  · apply takeCell
    · decide +kernel
    · exact part97061
  · apply takeCell
    · decide +kernel
    · exact part97062
  · apply takeCell
    · decide +kernel
    · exact part97063
  · apply takeCell
    · decide +kernel
    · exact part97064
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97068
  · apply takeCell
    · decide +kernel
    · exact part97069
  · apply takeCell
    · decide +kernel
    · exact part97070

theorem part97071 : scan (.fork 59 deck) 1 7 5 f97071 4 1734 14370 = true := by decide +kernel
theorem part97072 : scan (.fork 59 deck) 1 7 5 f97072 4 2734 14371 = true := by decide +kernel
theorem part97074 : scan (.fork 59 deck) 1 7 5 f97074 4 4734 14373 = true := by decide +kernel
theorem part97075 : scan (.fork 59 deck) 1 7 5 f97075 4 5734 14374 = true := by decide +kernel
theorem part97076 : scan (.fork 59 deck) 1 7 5 f97076 4 6734 14375 = true := by decide +kernel
theorem part5109 : scan (.fork 59 deck) 1 7 6 f5109 3 1734 1437 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part97071
  · apply takeCell
    · decide +kernel
    · exact part97072
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97074
  · apply takeCell
    · decide +kernel
    · exact part97075
  · apply takeCell
    · decide +kernel
    · exact part97076
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part268 : scan (.fork 59 deck) 1 7 7 f268 2 34 142 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5092
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5094
  · apply takeCell
    · decide +kernel
    · exact part5095
  · apply takeCell
    · decide +kernel
    · exact part5096
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5098
  · apply takeCell
    · decide +kernel
    · exact part5099
  · apply takeCell
    · decide +kernel
    · exact part5100
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5103
  · apply takeCell
    · decide +kernel
    · exact part5104
  · apply takeCell
    · decide +kernel
    · exact part5105
  · apply takeCell
    · decide +kernel
    · exact part5106
  · apply takeCell
    · decide +kernel
    · exact part5107
  · apply takeCell
    · decide +kernel
    · exact part5108
  · apply takeCell
    · decide +kernel
    · exact part5109
  · decide +kernel

theorem part97110 : scan (.fork 59 deck) 1 7 5 f97110 4 1044 14301 = true := by decide +kernel
theorem part97112 : scan (.fork 59 deck) 1 7 5 f97112 4 3044 14303 = true := by decide +kernel
theorem part97113 : scan (.fork 59 deck) 1 7 5 f97113 4 4044 14304 = true := by decide +kernel
theorem part97114 : scan (.fork 59 deck) 1 7 5 f97114 4 5044 14305 = true := by decide +kernel
theorem part97121 : scan (.fork 59 deck) 1 7 5 f97121 4 12044 14312 = true := by decide +kernel
theorem part97122 : scan (.fork 59 deck) 1 7 5 f97122 4 13044 14313 = true := by decide +kernel
theorem part97123 : scan (.fork 59 deck) 1 7 5 f97123 4 14044 14314 = true := by decide +kernel
theorem part97125 : scan (.fork 59 deck) 1 7 5 f97125 4 16044 14316 = true := by decide +kernel
theorem part5111 : scan (.fork 59 deck) 1 7 6 f5111 3 44 1430 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97110
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97112
  · apply takeCell
    · decide +kernel
    · exact part97113
  · apply takeCell
    · decide +kernel
    · exact part97114
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97121
  · apply takeCell
    · decide +kernel
    · exact part97122
  · apply takeCell
    · decide +kernel
    · exact part97123
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97125
  · decide +kernel
  · decide +kernel

theorem part5112 : scan (.fork 59 deck) 1 7 6 f5112 3 144 1431 = true := by decide +kernel
theorem part5113 : scan (.fork 59 deck) 1 7 6 f5113 3 244 1432 = true := by decide +kernel
theorem part97166 : scan (.fork 59 deck) 1 7 5 f97166 4 344 14330 = true := by decide +kernel
theorem part97179 : scan (.fork 59 deck) 1 7 5 f97179 4 13344 14343 = true := by decide +kernel
theorem part97180 : scan (.fork 59 deck) 1 7 5 f97180 4 14344 14344 = true := by decide +kernel
theorem part97182 : scan (.fork 59 deck) 1 7 5 f97182 4 16344 14346 = true := by decide +kernel
theorem part5114 : scan (.fork 59 deck) 1 7 6 f5114 3 344 1433 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part97166
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97179
  · apply takeCell
    · decide +kernel
    · exact part97180
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97182
  · decide +kernel
  · decide +kernel

theorem part97189 : scan (.fork 59 deck) 1 7 5 f97189 4 4444 14344 = true := by decide +kernel
theorem part97192 : scan (.fork 59 deck) 1 7 5 f97192 4 7444 14347 = true := by decide +kernel
theorem part97193 : scan (.fork 59 deck) 1 7 5 f97193 4 8444 14348 = true := by decide +kernel
theorem part97194 : scan (.fork 59 deck) 1 7 5 f97194 4 9444 14349 = true := by decide +kernel
theorem part1846744 : scan (.fork 59 deck) 1 7 4 f1846744 5 22444 143521 = true := by decide +kernel
theorem part1846749 : scan (.fork 59 deck) 1 7 4 f1846749 5 72444 143526 = true := by decide +kernel
theorem part1846750 : scan (.fork 59 deck) 1 7 4 f1846750 5 82444 143527 = true := by decide +kernel
theorem part1846754 : scan (.fork 59 deck) 1 7 4 f1846754 5 122444 143531 = true := by decide +kernel
theorem part1846758 : scan (.fork 59 deck) 1 7 4 f1846758 5 162444 143535 = true := by decide +kernel
theorem part1846759 : scan (.fork 59 deck) 1 7 4 f1846759 5 172444 143536 = true := by decide +kernel
theorem part97197 : scan (.fork 59 deck) 1 7 5 f97197 4 12444 14352 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1846744
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1846749
  · apply takeCell
    · decide +kernel
    · exact part1846750
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1846754
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1846758
  · apply takeCell
    · decide +kernel
    · exact part1846759
  · decide +kernel
  · decide +kernel

theorem part97198 : scan (.fork 59 deck) 1 7 5 f97198 4 13444 14353 = true := by decide +kernel
theorem part97201 : scan (.fork 59 deck) 1 7 5 f97201 4 16444 14356 = true := by decide +kernel
theorem part97202 : scan (.fork 59 deck) 1 7 5 f97202 4 17444 14357 = true := by decide +kernel
theorem part97203 : scan (.fork 59 deck) 1 7 5 f97203 4 18444 14358 = true := by decide +kernel
theorem part5115 : scan (.fork 59 deck) 1 7 6 f5115 3 444 1434 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97189
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97192
  · apply takeCell
    · decide +kernel
    · exact part97193
  · apply takeCell
    · decide +kernel
    · exact part97194
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97197
  · apply takeCell
    · decide +kernel
    · exact part97198
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97201
  · apply takeCell
    · decide +kernel
    · exact part97202
  · apply takeCell
    · decide +kernel
    · exact part97203

theorem part97208 : scan (.fork 59 deck) 1 7 5 f97208 4 4544 14354 = true := by decide +kernel
theorem part97214 : scan (.fork 59 deck) 1 7 5 f97214 4 10544 14360 = true := by decide +kernel
theorem part97217 : scan (.fork 59 deck) 1 7 5 f97217 4 13544 14363 = true := by decide +kernel
theorem part97218 : scan (.fork 59 deck) 1 7 5 f97218 4 14544 14364 = true := by decide +kernel
theorem part5116 : scan (.fork 59 deck) 1 7 6 f5116 3 544 1435 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97208
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97214
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97217
  · apply takeCell
    · decide +kernel
    · exact part97218
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5119 : scan (.fork 59 deck) 1 7 6 f5119 3 844 1438 = true := by decide +kernel
theorem part5120 : scan (.fork 59 deck) 1 7 6 f5120 3 944 1439 = true := by decide +kernel
theorem part5121 : scan (.fork 59 deck) 1 7 6 f5121 3 1044 1440 = true := by decide +kernel
theorem part269 : scan (.fork 59 deck) 1 7 7 f269 2 44 143 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5111
  · apply takeCell
    · decide +kernel
    · exact part5112
  · apply takeCell
    · decide +kernel
    · exact part5113
  · apply takeCell
    · decide +kernel
    · exact part5114
  · apply takeCell
    · decide +kernel
    · exact part5115
  · apply takeCell
    · decide +kernel
    · exact part5116
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5119
  · apply takeCell
    · decide +kernel
    · exact part5120
  · apply takeCell
    · decide +kernel
    · exact part5121
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part270 : scan (.fork 59 deck) 1 7 7 f270 2 54 144 = true := by decide +kernel
theorem part5158 : scan (.fork 59 deck) 1 7 6 f5158 3 964 1459 = true := by decide +kernel
theorem part5161 : scan (.fork 59 deck) 1 7 6 f5161 3 1264 1462 = true := by decide +kernel
theorem part5162 : scan (.fork 59 deck) 1 7 6 f5162 3 1364 1463 = true := by decide +kernel
theorem part5163 : scan (.fork 59 deck) 1 7 6 f5163 3 1464 1464 = true := by decide +kernel
theorem part5164 : scan (.fork 59 deck) 1 7 6 f5164 3 1564 1465 = true := by decide +kernel
theorem part5165 : scan (.fork 59 deck) 1 7 6 f5165 3 1664 1466 = true := by decide +kernel
theorem part271 : scan (.fork 59 deck) 1 7 7 f271 2 64 145 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5158
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5161
  · apply takeCell
    · decide +kernel
    · exact part5162
  · apply takeCell
    · decide +kernel
    · exact part5163
  · apply takeCell
    · decide +kernel
    · exact part5164
  · apply takeCell
    · decide +kernel
    · exact part5165
  · decide +kernel
  · decide +kernel

theorem part5168 : scan (.fork 59 deck) 1 7 6 f5168 3 74 1460 = true := by decide +kernel
theorem part5172 : scan (.fork 59 deck) 1 7 6 f5172 3 474 1464 = true := by decide +kernel
theorem part5174 : scan (.fork 59 deck) 1 7 6 f5174 3 674 1466 = true := by decide +kernel
theorem part5175 : scan (.fork 59 deck) 1 7 6 f5175 3 774 1467 = true := by decide +kernel
theorem part5176 : scan (.fork 59 deck) 1 7 6 f5176 3 874 1468 = true := by decide +kernel
theorem part5180 : scan (.fork 59 deck) 1 7 6 f5180 3 1274 1472 = true := by decide +kernel
theorem part5184 : scan (.fork 59 deck) 1 7 6 f5184 3 1674 1476 = true := by decide +kernel
theorem part272 : scan (.fork 59 deck) 1 7 7 f272 2 74 146 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5168
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5172
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5174
  · apply takeCell
    · decide +kernel
    · exact part5175
  · apply takeCell
    · decide +kernel
    · exact part5176
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5180
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5184
  · decide +kernel
  · decide +kernel

theorem part273 : scan (.fork 59 deck) 1 7 7 f273 2 84 147 = true := by decide +kernel
theorem part5246 : scan (.fork 59 deck) 1 7 6 f5246 3 314 1502 = true := by decide +kernel
theorem part5247 : scan (.fork 59 deck) 1 7 6 f5247 3 414 1503 = true := by decide +kernel
theorem part5248 : scan (.fork 59 deck) 1 7 6 f5248 3 514 1504 = true := by decide +kernel
theorem part5250 : scan (.fork 59 deck) 1 7 6 f5250 3 714 1506 = true := by decide +kernel
theorem part99867 : scan (.fork 59 deck) 1 7 5 f99867 4 4314 15123 = true := by decide +kernel
theorem part99868 : scan (.fork 59 deck) 1 7 5 f99868 4 5314 15124 = true := by decide +kernel
theorem part99872 : scan (.fork 59 deck) 1 7 5 f99872 4 9314 15128 = true := by decide +kernel
theorem part99876 : scan (.fork 59 deck) 1 7 5 f99876 4 13314 15132 = true := by decide +kernel
theorem part5256 : scan (.fork 59 deck) 1 7 6 f5256 3 1314 1512 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part99867
  · apply takeCell
    · decide +kernel
    · exact part99868
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part99872
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part99876
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5258 : scan (.fork 59 deck) 1 7 6 f5258 3 1514 1514 = true := by decide +kernel
theorem part5259 : scan (.fork 59 deck) 1 7 6 f5259 3 1614 1515 = true := by decide +kernel
theorem part5260 : scan (.fork 59 deck) 1 7 6 f5260 3 1714 1516 = true := by decide +kernel
theorem part5262 : scan (.fork 59 deck) 1 7 6 f5262 3 1914 1518 = true := by decide +kernel
theorem part276 : scan (.fork 59 deck) 1 7 7 f276 2 114 150 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5246
  · apply takeCell
    · decide +kernel
    · exact part5247
  · apply takeCell
    · decide +kernel
    · exact part5248
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5250
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5256
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5258
  · apply takeCell
    · decide +kernel
    · exact part5259
  · apply takeCell
    · decide +kernel
    · exact part5260
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5262

theorem part100002 : scan (.fork 59 deck) 1 7 5 f100002 4 5124 15105 = true := by decide +kernel
theorem part100003 : scan (.fork 59 deck) 1 7 5 f100003 4 6124 15106 = true := by decide +kernel
theorem part100005 : scan (.fork 59 deck) 1 7 5 f100005 4 8124 15108 = true := by decide +kernel
theorem part100006 : scan (.fork 59 deck) 1 7 5 f100006 4 9124 15109 = true := by decide +kernel
theorem part100007 : scan (.fork 59 deck) 1 7 5 f100007 4 10124 15110 = true := by decide +kernel
theorem part100009 : scan (.fork 59 deck) 1 7 5 f100009 4 12124 15112 = true := by decide +kernel
theorem part100010 : scan (.fork 59 deck) 1 7 5 f100010 4 13124 15113 = true := by decide +kernel
theorem part100011 : scan (.fork 59 deck) 1 7 5 f100011 4 14124 15114 = true := by decide +kernel
theorem part100013 : scan (.fork 59 deck) 1 7 5 f100013 4 16124 15116 = true := by decide +kernel
theorem part100014 : scan (.fork 59 deck) 1 7 5 f100014 4 17124 15117 = true := by decide +kernel
theorem part100015 : scan (.fork 59 deck) 1 7 5 f100015 4 18124 15118 = true := by decide +kernel
theorem part5263 : scan (.fork 59 deck) 1 7 6 f5263 3 124 1510 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100002
  · apply takeCell
    · decide +kernel
    · exact part100003
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100005
  · apply takeCell
    · decide +kernel
    · exact part100006
  · apply takeCell
    · decide +kernel
    · exact part100007
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100009
  · apply takeCell
    · decide +kernel
    · exact part100010
  · apply takeCell
    · decide +kernel
    · exact part100011
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100013
  · apply takeCell
    · decide +kernel
    · exact part100014
  · apply takeCell
    · decide +kernel
    · exact part100015

theorem part5264 : scan (.fork 59 deck) 1 7 6 f5264 3 224 1511 = true := by decide +kernel
theorem part100054 : scan (.fork 59 deck) 1 7 5 f100054 4 424 15130 = true := by decide +kernel
theorem part100060 : scan (.fork 59 deck) 1 7 5 f100060 4 6424 15136 = true := by decide +kernel
theorem part100062 : scan (.fork 59 deck) 1 7 5 f100062 4 8424 15138 = true := by decide +kernel
theorem part100065 : scan (.fork 59 deck) 1 7 5 f100065 4 11424 15141 = true := by decide +kernel
theorem part100066 : scan (.fork 59 deck) 1 7 5 f100066 4 12424 15142 = true := by decide +kernel
theorem part100068 : scan (.fork 59 deck) 1 7 5 f100068 4 14424 15144 = true := by decide +kernel
theorem part100069 : scan (.fork 59 deck) 1 7 5 f100069 4 15424 15145 = true := by decide +kernel
theorem part100070 : scan (.fork 59 deck) 1 7 5 f100070 4 16424 15146 = true := by decide +kernel
theorem part100071 : scan (.fork 59 deck) 1 7 5 f100071 4 17424 15147 = true := by decide +kernel
theorem part5266 : scan (.fork 59 deck) 1 7 6 f5266 3 424 1513 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part100054
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100060
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100062
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100065
  · apply takeCell
    · decide +kernel
    · exact part100066
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100068
  · apply takeCell
    · decide +kernel
    · exact part100069
  · apply takeCell
    · decide +kernel
    · exact part100070
  · apply takeCell
    · decide +kernel
    · exact part100071
  · decide +kernel

theorem part100074 : scan (.fork 59 deck) 1 7 5 f100074 4 1524 15141 = true := by decide +kernel
theorem part100077 : scan (.fork 59 deck) 1 7 5 f100077 4 4524 15144 = true := by decide +kernel
theorem part100078 : scan (.fork 59 deck) 1 7 5 f100078 4 5524 15145 = true := by decide +kernel
theorem part100081 : scan (.fork 59 deck) 1 7 5 f100081 4 8524 15148 = true := by decide +kernel
theorem part100082 : scan (.fork 59 deck) 1 7 5 f100082 4 9524 15149 = true := by decide +kernel
theorem part100083 : scan (.fork 59 deck) 1 7 5 f100083 4 10524 15150 = true := by decide +kernel
theorem part1901622 : scan (.fork 59 deck) 1 7 4 f1901622 5 82524 151527 = true := by decide +kernel
theorem part1901624 : scan (.fork 59 deck) 1 7 4 f1901624 5 102524 151529 = true := by decide +kernel
theorem part1901626 : scan (.fork 59 deck) 1 7 4 f1901626 5 122524 151531 = true := by decide +kernel
theorem part1901627 : scan (.fork 59 deck) 1 7 4 f1901627 5 132524 151532 = true := by decide +kernel
theorem part1901630 : scan (.fork 59 deck) 1 7 4 f1901630 5 162524 151535 = true := by decide +kernel
theorem part1901631 : scan (.fork 59 deck) 1 7 4 f1901631 5 172524 151536 = true := by decide +kernel
theorem part100085 : scan (.fork 59 deck) 1 7 5 f100085 4 12524 15152 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1901622
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1901624
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1901626
  · apply takeCell
    · decide +kernel
    · exact part1901627
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1901630
  · apply takeCell
    · decide +kernel
    · exact part1901631
  · decide +kernel
  · decide +kernel

theorem part100086 : scan (.fork 59 deck) 1 7 5 f100086 4 13524 15153 = true := by decide +kernel
theorem part100087 : scan (.fork 59 deck) 1 7 5 f100087 4 14524 15154 = true := by decide +kernel
theorem part100090 : scan (.fork 59 deck) 1 7 5 f100090 4 17524 15157 = true := by decide +kernel
theorem part5267 : scan (.fork 59 deck) 1 7 6 f5267 3 524 1514 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100074
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100077
  · apply takeCell
    · decide +kernel
    · exact part100078
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100081
  · apply takeCell
    · decide +kernel
    · exact part100082
  · apply takeCell
    · decide +kernel
    · exact part100083
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100085
  · apply takeCell
    · decide +kernel
    · exact part100086
  · apply takeCell
    · decide +kernel
    · exact part100087
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100090
  · decide +kernel

theorem part100092 : scan (.fork 59 deck) 1 7 5 f100092 4 624 15150 = true := by decide +kernel
theorem part100093 : scan (.fork 59 deck) 1 7 5 f100093 4 1624 15151 = true := by decide +kernel
theorem part100094 : scan (.fork 59 deck) 1 7 5 f100094 4 2624 15152 = true := by decide +kernel
theorem part100098 : scan (.fork 59 deck) 1 7 5 f100098 4 6624 15156 = true := by decide +kernel
theorem part5268 : scan (.fork 59 deck) 1 7 6 f5268 3 624 1515 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part100092
  · apply takeCell
    · decide +kernel
    · exact part100093
  · apply takeCell
    · decide +kernel
    · exact part100094
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100098
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part100174 : scan (.fork 59 deck) 1 7 5 f100174 4 7024 15196 = true := by decide +kernel
theorem part100175 : scan (.fork 59 deck) 1 7 5 f100175 4 8024 15197 = true := by decide +kernel
theorem part100177 : scan (.fork 59 deck) 1 7 5 f100177 4 10024 15199 = true := by decide +kernel
theorem part100178 : scan (.fork 59 deck) 1 7 5 f100178 4 11024 15200 = true := by decide +kernel
theorem part100179 : scan (.fork 59 deck) 1 7 5 f100179 4 12024 15201 = true := by decide +kernel
theorem part100182 : scan (.fork 59 deck) 1 7 5 f100182 4 15024 15204 = true := by decide +kernel
theorem part100183 : scan (.fork 59 deck) 1 7 5 f100183 4 16024 15205 = true := by decide +kernel
theorem part100184 : scan (.fork 59 deck) 1 7 5 f100184 4 17024 15206 = true := by decide +kernel
theorem part5272 : scan (.fork 59 deck) 1 7 6 f5272 3 1024 1519 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100174
  · apply takeCell
    · decide +kernel
    · exact part100175
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100177
  · apply takeCell
    · decide +kernel
    · exact part100178
  · apply takeCell
    · decide +kernel
    · exact part100179
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100182
  · apply takeCell
    · decide +kernel
    · exact part100183
  · apply takeCell
    · decide +kernel
    · exact part100184
  · decide +kernel
  · decide +kernel

theorem part5273 : scan (.fork 59 deck) 1 7 6 f5273 3 1124 1520 = true := by decide +kernel
theorem part100206 : scan (.fork 59 deck) 1 7 5 f100206 4 1224 15210 = true := by decide +kernel
theorem part100220 : scan (.fork 59 deck) 1 7 5 f100220 4 15224 15224 = true := by decide +kernel
theorem part100221 : scan (.fork 59 deck) 1 7 5 f100221 4 16224 15225 = true := by decide +kernel
theorem part100222 : scan (.fork 59 deck) 1 7 5 f100222 4 17224 15226 = true := by decide +kernel
theorem part5274 : scan (.fork 59 deck) 1 7 6 f5274 3 1224 1521 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part100206
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100220
  · apply takeCell
    · decide +kernel
    · exact part100221
  · apply takeCell
    · decide +kernel
    · exact part100222
  · decide +kernel
  · decide +kernel

theorem part5275 : scan (.fork 59 deck) 1 7 6 f5275 3 1324 1522 = true := by decide +kernel
theorem part5276 : scan (.fork 59 deck) 1 7 6 f5276 3 1424 1523 = true := by decide +kernel
theorem part5279 : scan (.fork 59 deck) 1 7 6 f5279 3 1724 1526 = true := by decide +kernel
theorem part100320 : scan (.fork 59 deck) 1 7 5 f100320 4 1824 15270 = true := by decide +kernel
theorem part100321 : scan (.fork 59 deck) 1 7 5 f100321 4 2824 15271 = true := by decide +kernel
theorem part100330 : scan (.fork 59 deck) 1 7 5 f100330 4 11824 15280 = true := by decide +kernel
theorem part100338 : scan (.fork 59 deck) 1 7 5 f100338 4 19824 15288 = true := by decide +kernel
theorem part5280 : scan (.fork 59 deck) 1 7 6 f5280 3 1824 1527 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part100320
  · apply takeCell
    · decide +kernel
    · exact part100321
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100330
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part100338

theorem part277 : scan (.fork 59 deck) 1 7 7 f277 2 124 151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5263
  · apply takeCell
    · decide +kernel
    · exact part5264
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5266
  · apply takeCell
    · decide +kernel
    · exact part5267
  · apply takeCell
    · decide +kernel
    · exact part5268
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5272
  · apply takeCell
    · decide +kernel
    · exact part5273
  · apply takeCell
    · decide +kernel
    · exact part5274
  · apply takeCell
    · decide +kernel
    · exact part5275
  · apply takeCell
    · decide +kernel
    · exact part5276
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5279
  · apply takeCell
    · decide +kernel
    · exact part5280
  · decide +kernel

theorem part279 : scan (.fork 59 deck) 1 7 7 f279 2 144 153 = true := by decide +kernel
theorem part280 : scan (.fork 59 deck) 1 7 7 f280 2 154 154 = true := by decide +kernel
theorem part282 : scan (.fork 59 deck) 1 7 7 f282 2 174 156 = true := by decide +kernel
theorem part5396 : scan (.fork 59 deck) 1 7 6 f5396 3 194 1580 = true := by decide +kernel
theorem part5398 : scan (.fork 59 deck) 1 7 6 f5398 3 394 1582 = true := by decide +kernel
theorem part5399 : scan (.fork 59 deck) 1 7 6 f5399 3 494 1583 = true := by decide +kernel
theorem part5400 : scan (.fork 59 deck) 1 7 6 f5400 3 594 1584 = true := by decide +kernel
theorem part5401 : scan (.fork 59 deck) 1 7 6 f5401 3 694 1585 = true := by decide +kernel
theorem part5402 : scan (.fork 59 deck) 1 7 6 f5402 3 794 1586 = true := by decide +kernel
theorem part5403 : scan (.fork 59 deck) 1 7 6 f5403 3 894 1587 = true := by decide +kernel
theorem part5405 : scan (.fork 59 deck) 1 7 6 f5405 3 1094 1589 = true := by decide +kernel
theorem part102714 : scan (.fork 59 deck) 1 7 5 f102714 4 1194 15900 = true := by decide +kernel
theorem part102718 : scan (.fork 59 deck) 1 7 5 f102718 4 5194 15904 = true := by decide +kernel
theorem part102722 : scan (.fork 59 deck) 1 7 5 f102722 4 9194 15908 = true := by decide +kernel
theorem part102724 : scan (.fork 59 deck) 1 7 5 f102724 4 11194 15910 = true := by decide +kernel
theorem part102726 : scan (.fork 59 deck) 1 7 5 f102726 4 13194 15912 = true := by decide +kernel
theorem part102728 : scan (.fork 59 deck) 1 7 5 f102728 4 15194 15914 = true := by decide +kernel
theorem part102730 : scan (.fork 59 deck) 1 7 5 f102730 4 17194 15916 = true := by decide +kernel
theorem part5406 : scan (.fork 59 deck) 1 7 6 f5406 3 1194 1590 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part102714
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102718
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102722
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102724
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102726
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102728
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102730
  · decide +kernel
  · decide +kernel

theorem part5407 : scan (.fork 59 deck) 1 7 6 f5407 3 1294 1591 = true := by decide +kernel
theorem part5408 : scan (.fork 59 deck) 1 7 6 f5408 3 1394 1592 = true := by decide +kernel
theorem part102790 : scan (.fork 59 deck) 1 7 5 f102790 4 1594 15940 = true := by decide +kernel
theorem part102792 : scan (.fork 59 deck) 1 7 5 f102792 4 3594 15942 = true := by decide +kernel
theorem part102794 : scan (.fork 59 deck) 1 7 5 f102794 4 5594 15944 = true := by decide +kernel
theorem part102798 : scan (.fork 59 deck) 1 7 5 f102798 4 9594 15948 = true := by decide +kernel
theorem part102799 : scan (.fork 59 deck) 1 7 5 f102799 4 10594 15949 = true := by decide +kernel
theorem part102800 : scan (.fork 59 deck) 1 7 5 f102800 4 11594 15950 = true := by decide +kernel
theorem part102802 : scan (.fork 59 deck) 1 7 5 f102802 4 13594 15952 = true := by decide +kernel
theorem part102806 : scan (.fork 59 deck) 1 7 5 f102806 4 17594 15956 = true := by decide +kernel
theorem part102808 : scan (.fork 59 deck) 1 7 5 f102808 4 19594 15958 = true := by decide +kernel
theorem part5410 : scan (.fork 59 deck) 1 7 6 f5410 3 1594 1594 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part102790
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102792
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102794
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102798
  · apply takeCell
    · decide +kernel
    · exact part102799
  · apply takeCell
    · decide +kernel
    · exact part102800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102802
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102806
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102808

theorem part5411 : scan (.fork 59 deck) 1 7 6 f5411 3 1694 1595 = true := by decide +kernel
theorem part5412 : scan (.fork 59 deck) 1 7 6 f5412 3 1794 1596 = true := by decide +kernel
theorem part5413 : scan (.fork 59 deck) 1 7 6 f5413 3 1894 1597 = true := by decide +kernel
theorem part102866 : scan (.fork 59 deck) 1 7 5 f102866 4 1994 15980 = true := by decide +kernel
theorem part102868 : scan (.fork 59 deck) 1 7 5 f102868 4 3994 15982 = true := by decide +kernel
theorem part102870 : scan (.fork 59 deck) 1 7 5 f102870 4 5994 15984 = true := by decide +kernel
theorem part102874 : scan (.fork 59 deck) 1 7 5 f102874 4 9994 15988 = true := by decide +kernel
theorem part5414 : scan (.fork 59 deck) 1 7 6 f5414 3 1994 1598 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part102866
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102868
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102870
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part102874
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part284 : scan (.fork 59 deck) 1 7 7 f284 2 194 158 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5396
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5398
  · apply takeCell
    · decide +kernel
    · exact part5399
  · apply takeCell
    · decide +kernel
    · exact part5400
  · apply takeCell
    · decide +kernel
    · exact part5401
  · apply takeCell
    · decide +kernel
    · exact part5402
  · apply takeCell
    · decide +kernel
    · exact part5403
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5405
  · apply takeCell
    · decide +kernel
    · exact part5406
  · apply takeCell
    · decide +kernel
    · exact part5407
  · apply takeCell
    · decide +kernel
    · exact part5408
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5410
  · apply takeCell
    · decide +kernel
    · exact part5411
  · apply takeCell
    · decide +kernel
    · exact part5412
  · apply takeCell
    · decide +kernel
    · exact part5413
  · apply takeCell
    · decide +kernel
    · exact part5414

theorem part14 : scan (.fork 59 deck) 1 7 8 f14 1 14 14 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part266
  · apply takeCell
    · decide +kernel
    · exact part267
  · apply takeCell
    · decide +kernel
    · exact part268
  · apply takeCell
    · decide +kernel
    · exact part269
  · apply takeCell
    · decide +kernel
    · exact part270
  · apply takeCell
    · decide +kernel
    · exact part271
  · apply takeCell
    · decide +kernel
    · exact part272
  · apply takeCell
    · decide +kernel
    · exact part273
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part276
  · apply takeCell
    · decide +kernel
    · exact part277
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part279
  · apply takeCell
    · decide +kernel
    · exact part280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part284

end FourPhase.Prefix.Numeric.CardsSeven
