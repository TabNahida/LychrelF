import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part304 : scan (.fork 59 deck) 1 7 7 f304 2 16 160 = true := by decide +kernel
theorem part5928 : scan (.fork 59 deck) 1 7 6 f5928 3 96 1680 = true := by decide +kernel
theorem part5929 : scan (.fork 59 deck) 1 7 6 f5929 3 196 1681 = true := by decide +kernel
theorem part5930 : scan (.fork 59 deck) 1 7 6 f5930 3 296 1682 = true := by decide +kernel
theorem part5931 : scan (.fork 59 deck) 1 7 6 f5931 3 396 1683 = true := by decide +kernel
theorem part5932 : scan (.fork 59 deck) 1 7 6 f5932 3 496 1684 = true := by decide +kernel
theorem part5934 : scan (.fork 59 deck) 1 7 6 f5934 3 696 1686 = true := by decide +kernel
theorem part5935 : scan (.fork 59 deck) 1 7 6 f5935 3 796 1687 = true := by decide +kernel
theorem part112790 : scan (.fork 59 deck) 1 7 5 f112790 4 6896 16886 = true := by decide +kernel
theorem part112792 : scan (.fork 59 deck) 1 7 5 f112792 4 8896 16888 = true := by decide +kernel
theorem part112794 : scan (.fork 59 deck) 1 7 5 f112794 4 10896 16890 = true := by decide +kernel
theorem part112795 : scan (.fork 59 deck) 1 7 5 f112795 4 11896 16891 = true := by decide +kernel
theorem part112796 : scan (.fork 59 deck) 1 7 5 f112796 4 12896 16892 = true := by decide +kernel
theorem part112797 : scan (.fork 59 deck) 1 7 5 f112797 4 13896 16893 = true := by decide +kernel
theorem part112798 : scan (.fork 59 deck) 1 7 5 f112798 4 14896 16894 = true := by decide +kernel
theorem part112800 : scan (.fork 59 deck) 1 7 5 f112800 4 16896 16896 = true := by decide +kernel
theorem part5936 : scan (.fork 59 deck) 1 7 6 f5936 3 896 1688 = true := by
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
    · exact part112790
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part112792
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part112794
  · apply takeCell
    · decide +kernel
    · exact part112795
  · apply takeCell
    · decide +kernel
    · exact part112796
  · apply takeCell
    · decide +kernel
    · exact part112797
  · apply takeCell
    · decide +kernel
    · exact part112798
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part112800
  · decide +kernel
  · decide +kernel

theorem part312 : scan (.fork 59 deck) 1 7 7 f312 2 96 168 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5928
  · apply takeCell
    · decide +kernel
    · exact part5929
  · apply takeCell
    · decide +kernel
    · exact part5930
  · apply takeCell
    · decide +kernel
    · exact part5931
  · apply takeCell
    · decide +kernel
    · exact part5932
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5934
  · apply takeCell
    · decide +kernel
    · exact part5935
  · apply takeCell
    · decide +kernel
    · exact part5936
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

theorem part313 : scan (.fork 59 deck) 1 7 7 f313 2 106 169 = true := by decide +kernel
theorem part314 : scan (.fork 59 deck) 1 7 7 f314 2 116 170 = true := by decide +kernel
theorem part5997 : scan (.fork 59 deck) 1 7 6 f5997 3 1326 1722 = true := by decide +kernel
theorem part5998 : scan (.fork 59 deck) 1 7 6 f5998 3 1426 1723 = true := by decide +kernel
theorem part5999 : scan (.fork 59 deck) 1 7 6 f5999 3 1526 1724 = true := by decide +kernel
theorem part6000 : scan (.fork 59 deck) 1 7 6 f6000 3 1626 1725 = true := by decide +kernel
theorem part315 : scan (.fork 59 deck) 1 7 7 f315 2 126 171 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part5997
  · apply takeCell
    · decide +kernel
    · exact part5998
  · apply takeCell
    · decide +kernel
    · exact part5999
  · apply takeCell
    · decide +kernel
    · exact part6000
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part114080 : scan (.fork 59 deck) 1 7 5 f114080 4 4136 17204 = true := by decide +kernel
theorem part114082 : scan (.fork 59 deck) 1 7 5 f114082 4 6136 17206 = true := by decide +kernel
theorem part114085 : scan (.fork 59 deck) 1 7 5 f114085 4 9136 17209 = true := by decide +kernel
theorem part6004 : scan (.fork 59 deck) 1 7 6 f6004 3 136 1720 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114082
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114085
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6005 : scan (.fork 59 deck) 1 7 6 f6005 3 236 1721 = true := by decide +kernel
theorem part114114 : scan (.fork 59 deck) 1 7 5 f114114 4 336 17220 = true := by decide +kernel
theorem part114120 : scan (.fork 59 deck) 1 7 5 f114120 4 6336 17226 = true := by decide +kernel
theorem part114121 : scan (.fork 59 deck) 1 7 5 f114121 4 7336 17227 = true := by decide +kernel
theorem part114122 : scan (.fork 59 deck) 1 7 5 f114122 4 8336 17228 = true := by decide +kernel
theorem part114123 : scan (.fork 59 deck) 1 7 5 f114123 4 9336 17229 = true := by decide +kernel
theorem part114128 : scan (.fork 59 deck) 1 7 5 f114128 4 14336 17234 = true := by decide +kernel
theorem part114129 : scan (.fork 59 deck) 1 7 5 f114129 4 15336 17235 = true := by decide +kernel
theorem part114130 : scan (.fork 59 deck) 1 7 5 f114130 4 16336 17236 = true := by decide +kernel
theorem part114131 : scan (.fork 59 deck) 1 7 5 f114131 4 17336 17237 = true := by decide +kernel
theorem part114132 : scan (.fork 59 deck) 1 7 5 f114132 4 18336 17238 = true := by decide +kernel
theorem part6006 : scan (.fork 59 deck) 1 7 6 f6006 3 336 1722 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part114114
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114120
  · apply takeCell
    · decide +kernel
    · exact part114121
  · apply takeCell
    · decide +kernel
    · exact part114122
  · apply takeCell
    · decide +kernel
    · exact part114123
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114128
  · apply takeCell
    · decide +kernel
    · exact part114129
  · apply takeCell
    · decide +kernel
    · exact part114130
  · apply takeCell
    · decide +kernel
    · exact part114131
  · apply takeCell
    · decide +kernel
    · exact part114132

theorem part6007 : scan (.fork 59 deck) 1 7 6 f6007 3 436 1723 = true := by decide +kernel
theorem part6008 : scan (.fork 59 deck) 1 7 6 f6008 3 536 1724 = true := by decide +kernel
theorem part6011 : scan (.fork 59 deck) 1 7 6 f6011 3 836 1727 = true := by decide +kernel
theorem part6012 : scan (.fork 59 deck) 1 7 6 f6012 3 936 1728 = true := by decide +kernel
theorem part114247 : scan (.fork 59 deck) 1 7 5 f114247 4 1036 17290 = true := by decide +kernel
theorem part114248 : scan (.fork 59 deck) 1 7 5 f114248 4 2036 17291 = true := by decide +kernel
theorem part114251 : scan (.fork 59 deck) 1 7 5 f114251 4 5036 17294 = true := by decide +kernel
theorem part114252 : scan (.fork 59 deck) 1 7 5 f114252 4 6036 17295 = true := by decide +kernel
theorem part114256 : scan (.fork 59 deck) 1 7 5 f114256 4 10036 17299 = true := by decide +kernel
theorem part114259 : scan (.fork 59 deck) 1 7 5 f114259 4 13036 17302 = true := by decide +kernel
theorem part114260 : scan (.fork 59 deck) 1 7 5 f114260 4 14036 17303 = true := by decide +kernel
theorem part114264 : scan (.fork 59 deck) 1 7 5 f114264 4 18036 17307 = true := by decide +kernel
theorem part6013 : scan (.fork 59 deck) 1 7 6 f6013 3 1036 1729 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part114247
  · apply takeCell
    · decide +kernel
    · exact part114248
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114251
  · apply takeCell
    · decide +kernel
    · exact part114252
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114256
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114259
  · apply takeCell
    · decide +kernel
    · exact part114260
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114264
  · decide +kernel

theorem part6014 : scan (.fork 59 deck) 1 7 6 f6014 3 1136 1730 = true := by decide +kernel
theorem part6015 : scan (.fork 59 deck) 1 7 6 f6015 3 1236 1731 = true := by decide +kernel
theorem part6016 : scan (.fork 59 deck) 1 7 6 f6016 3 1336 1732 = true := by decide +kernel
theorem part6021 : scan (.fork 59 deck) 1 7 6 f6021 3 1836 1737 = true := by decide +kernel
theorem part6022 : scan (.fork 59 deck) 1 7 6 f6022 3 1936 1738 = true := by decide +kernel
theorem part316 : scan (.fork 59 deck) 1 7 7 f316 2 136 172 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6004
  · apply takeCell
    · decide +kernel
    · exact part6005
  · apply takeCell
    · decide +kernel
    · exact part6006
  · apply takeCell
    · decide +kernel
    · exact part6007
  · apply takeCell
    · decide +kernel
    · exact part6008
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6011
  · apply takeCell
    · decide +kernel
    · exact part6012
  · apply takeCell
    · decide +kernel
    · exact part6013
  · apply takeCell
    · decide +kernel
    · exact part6014
  · apply takeCell
    · decide +kernel
    · exact part6015
  · apply takeCell
    · decide +kernel
    · exact part6016
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6021
  · apply takeCell
    · decide +kernel
    · exact part6022

theorem part6023 : scan (.fork 59 deck) 1 7 6 f6023 3 146 1730 = true := by decide +kernel
theorem part6024 : scan (.fork 59 deck) 1 7 6 f6024 3 246 1731 = true := by decide +kernel
theorem part114541 : scan (.fork 59 deck) 1 7 5 f114541 4 9646 17359 = true := by decide +kernel
theorem part114542 : scan (.fork 59 deck) 1 7 5 f114542 4 10646 17360 = true := by decide +kernel
theorem part114546 : scan (.fork 59 deck) 1 7 5 f114546 4 14646 17364 = true := by decide +kernel
theorem part114550 : scan (.fork 59 deck) 1 7 5 f114550 4 18646 17368 = true := by decide +kernel
theorem part6028 : scan (.fork 59 deck) 1 7 6 f6028 3 646 1735 = true := by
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
    · exact part114541
  · apply takeCell
    · decide +kernel
    · exact part114542
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114546
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114550

theorem part114552 : scan (.fork 59 deck) 1 7 5 f114552 4 1746 17361 = true := by decide +kernel
theorem part114557 : scan (.fork 59 deck) 1 7 5 f114557 4 6746 17366 = true := by decide +kernel
theorem part114558 : scan (.fork 59 deck) 1 7 5 f114558 4 7746 17367 = true := by decide +kernel
theorem part114560 : scan (.fork 59 deck) 1 7 5 f114560 4 9746 17369 = true := by decide +kernel
theorem part114565 : scan (.fork 59 deck) 1 7 5 f114565 4 14746 17374 = true := by decide +kernel
theorem part114569 : scan (.fork 59 deck) 1 7 5 f114569 4 18746 17378 = true := by decide +kernel
theorem part6029 : scan (.fork 59 deck) 1 7 6 f6029 3 746 1736 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114552
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114557
  · apply takeCell
    · decide +kernel
    · exact part114558
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114560
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114565
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114569

theorem part6030 : scan (.fork 59 deck) 1 7 6 f6030 3 846 1737 = true := by decide +kernel
theorem part6031 : scan (.fork 59 deck) 1 7 6 f6031 3 946 1738 = true := by decide +kernel
theorem part6032 : scan (.fork 59 deck) 1 7 6 f6032 3 1046 1739 = true := by decide +kernel
theorem part6037 : scan (.fork 59 deck) 1 7 6 f6037 3 1546 1744 = true := by decide +kernel
theorem part6038 : scan (.fork 59 deck) 1 7 6 f6038 3 1646 1745 = true := by decide +kernel
theorem part114742 : scan (.fork 59 deck) 1 7 5 f114742 4 2746 17461 = true := by decide +kernel
theorem part114743 : scan (.fork 59 deck) 1 7 5 f114743 4 3746 17462 = true := by decide +kernel
theorem part114744 : scan (.fork 59 deck) 1 7 5 f114744 4 4746 17463 = true := by decide +kernel
theorem part114746 : scan (.fork 59 deck) 1 7 5 f114746 4 6746 17465 = true := by decide +kernel
theorem part114749 : scan (.fork 59 deck) 1 7 5 f114749 4 9746 17468 = true := by decide +kernel
theorem part114750 : scan (.fork 59 deck) 1 7 5 f114750 4 10746 17469 = true := by decide +kernel
theorem part114751 : scan (.fork 59 deck) 1 7 5 f114751 4 11746 17470 = true := by decide +kernel
theorem part114752 : scan (.fork 59 deck) 1 7 5 f114752 4 12746 17471 = true := by decide +kernel
theorem part114753 : scan (.fork 59 deck) 1 7 5 f114753 4 13746 17472 = true := by decide +kernel
theorem part114754 : scan (.fork 59 deck) 1 7 5 f114754 4 14746 17473 = true := by decide +kernel
theorem part114757 : scan (.fork 59 deck) 1 7 5 f114757 4 17746 17476 = true := by decide +kernel
theorem part114758 : scan (.fork 59 deck) 1 7 5 f114758 4 18746 17477 = true := by decide +kernel
theorem part114759 : scan (.fork 59 deck) 1 7 5 f114759 4 19746 17478 = true := by decide +kernel
theorem part6039 : scan (.fork 59 deck) 1 7 6 f6039 3 1746 1746 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114742
  · apply takeCell
    · decide +kernel
    · exact part114743
  · apply takeCell
    · decide +kernel
    · exact part114744
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114746
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114749
  · apply takeCell
    · decide +kernel
    · exact part114750
  · apply takeCell
    · decide +kernel
    · exact part114751
  · apply takeCell
    · decide +kernel
    · exact part114752
  · apply takeCell
    · decide +kernel
    · exact part114753
  · apply takeCell
    · decide +kernel
    · exact part114754
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114757
  · apply takeCell
    · decide +kernel
    · exact part114758
  · apply takeCell
    · decide +kernel
    · exact part114759

theorem part114761 : scan (.fork 59 deck) 1 7 5 f114761 4 2846 17471 = true := by decide +kernel
theorem part114762 : scan (.fork 59 deck) 1 7 5 f114762 4 3846 17472 = true := by decide +kernel
theorem part114763 : scan (.fork 59 deck) 1 7 5 f114763 4 4846 17473 = true := by decide +kernel
theorem part114765 : scan (.fork 59 deck) 1 7 5 f114765 4 6846 17475 = true := by decide +kernel
theorem part114766 : scan (.fork 59 deck) 1 7 5 f114766 4 7846 17476 = true := by decide +kernel
theorem part114767 : scan (.fork 59 deck) 1 7 5 f114767 4 8846 17477 = true := by decide +kernel
theorem part114769 : scan (.fork 59 deck) 1 7 5 f114769 4 10846 17479 = true := by decide +kernel
theorem part6040 : scan (.fork 59 deck) 1 7 6 f6040 3 1846 1747 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114761
  · apply takeCell
    · decide +kernel
    · exact part114762
  · apply takeCell
    · decide +kernel
    · exact part114763
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114765
  · apply takeCell
    · decide +kernel
    · exact part114766
  · apply takeCell
    · decide +kernel
    · exact part114767
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part114769
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part317 : scan (.fork 59 deck) 1 7 7 f317 2 146 173 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6023
  · apply takeCell
    · decide +kernel
    · exact part6024
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6028
  · apply takeCell
    · decide +kernel
    · exact part6029
  · apply takeCell
    · decide +kernel
    · exact part6030
  · apply takeCell
    · decide +kernel
    · exact part6031
  · apply takeCell
    · decide +kernel
    · exact part6032
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6037
  · apply takeCell
    · decide +kernel
    · exact part6038
  · apply takeCell
    · decide +kernel
    · exact part6039
  · apply takeCell
    · decide +kernel
    · exact part6040
  · decide +kernel

theorem part6042 : scan (.fork 59 deck) 1 7 6 f6042 3 156 1740 = true := by decide +kernel
theorem part6043 : scan (.fork 59 deck) 1 7 6 f6043 3 256 1741 = true := by decide +kernel
theorem part6044 : scan (.fork 59 deck) 1 7 6 f6044 3 356 1742 = true := by decide +kernel
theorem part6045 : scan (.fork 59 deck) 1 7 6 f6045 3 456 1743 = true := by decide +kernel
theorem part6046 : scan (.fork 59 deck) 1 7 6 f6046 3 556 1744 = true := by decide +kernel
theorem part6047 : scan (.fork 59 deck) 1 7 6 f6047 3 656 1745 = true := by decide +kernel
theorem part6048 : scan (.fork 59 deck) 1 7 6 f6048 3 756 1746 = true := by decide +kernel
theorem part6052 : scan (.fork 59 deck) 1 7 6 f6052 3 1156 1750 = true := by decide +kernel
theorem part6053 : scan (.fork 59 deck) 1 7 6 f6053 3 1256 1751 = true := by decide +kernel
theorem part6054 : scan (.fork 59 deck) 1 7 6 f6054 3 1356 1752 = true := by decide +kernel
theorem part6055 : scan (.fork 59 deck) 1 7 6 f6055 3 1456 1753 = true := by decide +kernel
theorem part6056 : scan (.fork 59 deck) 1 7 6 f6056 3 1556 1754 = true := by decide +kernel
theorem part6058 : scan (.fork 59 deck) 1 7 6 f6058 3 1756 1756 = true := by decide +kernel
theorem part6059 : scan (.fork 59 deck) 1 7 6 f6059 3 1856 1757 = true := by decide +kernel
theorem part6060 : scan (.fork 59 deck) 1 7 6 f6060 3 1956 1758 = true := by decide +kernel
theorem part318 : scan (.fork 59 deck) 1 7 7 f318 2 156 174 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6042
  · apply takeCell
    · decide +kernel
    · exact part6043
  · apply takeCell
    · decide +kernel
    · exact part6044
  · apply takeCell
    · decide +kernel
    · exact part6045
  · apply takeCell
    · decide +kernel
    · exact part6046
  · apply takeCell
    · decide +kernel
    · exact part6047
  · apply takeCell
    · decide +kernel
    · exact part6048
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6052
  · apply takeCell
    · decide +kernel
    · exact part6053
  · apply takeCell
    · decide +kernel
    · exact part6054
  · apply takeCell
    · decide +kernel
    · exact part6055
  · apply takeCell
    · decide +kernel
    · exact part6056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6058
  · apply takeCell
    · decide +kernel
    · exact part6059
  · apply takeCell
    · decide +kernel
    · exact part6060

theorem part6061 : scan (.fork 59 deck) 1 7 6 f6061 3 166 1750 = true := by decide +kernel
theorem part6062 : scan (.fork 59 deck) 1 7 6 f6062 3 266 1751 = true := by decide +kernel
theorem part6063 : scan (.fork 59 deck) 1 7 6 f6063 3 366 1752 = true := by decide +kernel
theorem part6064 : scan (.fork 59 deck) 1 7 6 f6064 3 466 1753 = true := by decide +kernel
theorem part115240 : scan (.fork 59 deck) 1 7 5 f115240 4 5566 17545 = true := by decide +kernel
theorem part115242 : scan (.fork 59 deck) 1 7 5 f115242 4 7566 17547 = true := by decide +kernel
theorem part115244 : scan (.fork 59 deck) 1 7 5 f115244 4 9566 17549 = true := by decide +kernel
theorem part115248 : scan (.fork 59 deck) 1 7 5 f115248 4 13566 17553 = true := by decide +kernel
theorem part115249 : scan (.fork 59 deck) 1 7 5 f115249 4 14566 17554 = true := by decide +kernel
theorem part115251 : scan (.fork 59 deck) 1 7 5 f115251 4 16566 17556 = true := by decide +kernel
theorem part115253 : scan (.fork 59 deck) 1 7 5 f115253 4 18566 17558 = true := by decide +kernel
theorem part6065 : scan (.fork 59 deck) 1 7 6 f6065 3 566 1754 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115244
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115248
  · apply takeCell
    · decide +kernel
    · exact part115249
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115251
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115253

theorem part6066 : scan (.fork 59 deck) 1 7 6 f6066 3 666 1755 = true := by decide +kernel
theorem part6067 : scan (.fork 59 deck) 1 7 6 f6067 3 766 1756 = true := by decide +kernel
theorem part6068 : scan (.fork 59 deck) 1 7 6 f6068 3 866 1757 = true := by decide +kernel
theorem part6069 : scan (.fork 59 deck) 1 7 6 f6069 3 966 1758 = true := by decide +kernel
theorem part6070 : scan (.fork 59 deck) 1 7 6 f6070 3 1066 1759 = true := by decide +kernel
theorem part115350 : scan (.fork 59 deck) 1 7 5 f115350 4 2166 17601 = true := by decide +kernel
theorem part115353 : scan (.fork 59 deck) 1 7 5 f115353 4 5166 17604 = true := by decide +kernel
theorem part115354 : scan (.fork 59 deck) 1 7 5 f115354 4 6166 17605 = true := by decide +kernel
theorem part115357 : scan (.fork 59 deck) 1 7 5 f115357 4 9166 17608 = true := by decide +kernel
theorem part115362 : scan (.fork 59 deck) 1 7 5 f115362 4 14166 17613 = true := by decide +kernel
theorem part115366 : scan (.fork 59 deck) 1 7 5 f115366 4 18166 17617 = true := by decide +kernel
theorem part6071 : scan (.fork 59 deck) 1 7 6 f6071 3 1166 1760 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115350
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115353
  · apply takeCell
    · decide +kernel
    · exact part115354
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115357
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115362
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115366
  · decide +kernel

theorem part6072 : scan (.fork 59 deck) 1 7 6 f6072 3 1266 1761 = true := by decide +kernel
theorem part6073 : scan (.fork 59 deck) 1 7 6 f6073 3 1366 1762 = true := by decide +kernel
theorem part6074 : scan (.fork 59 deck) 1 7 6 f6074 3 1466 1763 = true := by decide +kernel
theorem part6075 : scan (.fork 59 deck) 1 7 6 f6075 3 1566 1764 = true := by decide +kernel
theorem part115445 : scan (.fork 59 deck) 1 7 5 f115445 4 2666 17651 = true := by decide +kernel
theorem part115451 : scan (.fork 59 deck) 1 7 5 f115451 4 8666 17657 = true := by decide +kernel
theorem part115453 : scan (.fork 59 deck) 1 7 5 f115453 4 10666 17659 = true := by decide +kernel
theorem part115454 : scan (.fork 59 deck) 1 7 5 f115454 4 11666 17660 = true := by decide +kernel
theorem part115455 : scan (.fork 59 deck) 1 7 5 f115455 4 12666 17661 = true := by decide +kernel
theorem part115456 : scan (.fork 59 deck) 1 7 5 f115456 4 13666 17662 = true := by decide +kernel
theorem part115459 : scan (.fork 59 deck) 1 7 5 f115459 4 16666 17665 = true := by decide +kernel
theorem part6076 : scan (.fork 59 deck) 1 7 6 f6076 3 1666 1765 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115445
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115451
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115453
  · apply takeCell
    · decide +kernel
    · exact part115454
  · apply takeCell
    · decide +kernel
    · exact part115455
  · apply takeCell
    · decide +kernel
    · exact part115456
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115459
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part115483 : scan (.fork 59 deck) 1 7 5 f115483 4 2866 17671 = true := by decide +kernel
theorem part115487 : scan (.fork 59 deck) 1 7 5 f115487 4 6866 17675 = true := by decide +kernel
theorem part115488 : scan (.fork 59 deck) 1 7 5 f115488 4 7866 17676 = true := by decide +kernel
theorem part115490 : scan (.fork 59 deck) 1 7 5 f115490 4 9866 17678 = true := by decide +kernel
theorem part115491 : scan (.fork 59 deck) 1 7 5 f115491 4 10866 17679 = true := by decide +kernel
theorem part115492 : scan (.fork 59 deck) 1 7 5 f115492 4 11866 17680 = true := by decide +kernel
theorem part6078 : scan (.fork 59 deck) 1 7 6 f6078 3 1866 1767 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115483
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115487
  · apply takeCell
    · decide +kernel
    · exact part115488
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115490
  · apply takeCell
    · decide +kernel
    · exact part115491
  · apply takeCell
    · decide +kernel
    · exact part115492
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part319 : scan (.fork 59 deck) 1 7 7 f319 2 166 175 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6061
  · apply takeCell
    · decide +kernel
    · exact part6062
  · apply takeCell
    · decide +kernel
    · exact part6063
  · apply takeCell
    · decide +kernel
    · exact part6064
  · apply takeCell
    · decide +kernel
    · exact part6065
  · apply takeCell
    · decide +kernel
    · exact part6066
  · apply takeCell
    · decide +kernel
    · exact part6067
  · apply takeCell
    · decide +kernel
    · exact part6068
  · apply takeCell
    · decide +kernel
    · exact part6069
  · apply takeCell
    · decide +kernel
    · exact part6070
  · apply takeCell
    · decide +kernel
    · exact part6071
  · apply takeCell
    · decide +kernel
    · exact part6072
  · apply takeCell
    · decide +kernel
    · exact part6073
  · apply takeCell
    · decide +kernel
    · exact part6074
  · apply takeCell
    · decide +kernel
    · exact part6075
  · apply takeCell
    · decide +kernel
    · exact part6076
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6078
  · decide +kernel

theorem part2194880 : scan (.fork 59 deck) 1 7 4 f2194880 5 176 176000 = true := by decide +kernel
theorem part2194882 : scan (.fork 59 deck) 1 7 4 f2194882 5 20176 176002 = true := by decide +kernel
theorem part2194888 : scan (.fork 59 deck) 1 7 4 f2194888 5 80176 176008 = true := by decide +kernel
theorem part2194890 : scan (.fork 59 deck) 1 7 4 f2194890 5 100176 176010 = true := by decide +kernel
theorem part2194896 : scan (.fork 59 deck) 1 7 4 f2194896 5 160176 176016 = true := by decide +kernel
theorem part115520 : scan (.fork 59 deck) 1 7 5 f115520 4 176 17600 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2194880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2194882
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2194888
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2194890
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2194896
  · decide +kernel
  · decide +kernel

theorem part115521 : scan (.fork 59 deck) 1 7 5 f115521 4 1176 17601 = true := by decide +kernel
theorem part115522 : scan (.fork 59 deck) 1 7 5 f115522 4 2176 17602 = true := by decide +kernel
theorem part115523 : scan (.fork 59 deck) 1 7 5 f115523 4 3176 17603 = true := by decide +kernel
theorem part115524 : scan (.fork 59 deck) 1 7 5 f115524 4 4176 17604 = true := by decide +kernel
theorem part115526 : scan (.fork 59 deck) 1 7 5 f115526 4 6176 17606 = true := by decide +kernel
theorem part115528 : scan (.fork 59 deck) 1 7 5 f115528 4 8176 17608 = true := by decide +kernel
theorem part115530 : scan (.fork 59 deck) 1 7 5 f115530 4 10176 17610 = true := by decide +kernel
theorem part115531 : scan (.fork 59 deck) 1 7 5 f115531 4 11176 17611 = true := by decide +kernel
theorem part115532 : scan (.fork 59 deck) 1 7 5 f115532 4 12176 17612 = true := by decide +kernel
theorem part115533 : scan (.fork 59 deck) 1 7 5 f115533 4 13176 17613 = true := by decide +kernel
theorem part115534 : scan (.fork 59 deck) 1 7 5 f115534 4 14176 17614 = true := by decide +kernel
theorem part115535 : scan (.fork 59 deck) 1 7 5 f115535 4 15176 17615 = true := by decide +kernel
theorem part115536 : scan (.fork 59 deck) 1 7 5 f115536 4 16176 17616 = true := by decide +kernel
theorem part115537 : scan (.fork 59 deck) 1 7 5 f115537 4 17176 17617 = true := by decide +kernel
theorem part115538 : scan (.fork 59 deck) 1 7 5 f115538 4 18176 17618 = true := by decide +kernel
theorem part6080 : scan (.fork 59 deck) 1 7 6 f6080 3 176 1760 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part115520
  · apply takeCell
    · decide +kernel
    · exact part115521
  · apply takeCell
    · decide +kernel
    · exact part115522
  · apply takeCell
    · decide +kernel
    · exact part115523
  · apply takeCell
    · decide +kernel
    · exact part115524
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115528
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115530
  · apply takeCell
    · decide +kernel
    · exact part115531
  · apply takeCell
    · decide +kernel
    · exact part115532
  · apply takeCell
    · decide +kernel
    · exact part115533
  · apply takeCell
    · decide +kernel
    · exact part115534
  · apply takeCell
    · decide +kernel
    · exact part115535
  · apply takeCell
    · decide +kernel
    · exact part115536
  · apply takeCell
    · decide +kernel
    · exact part115537
  · apply takeCell
    · decide +kernel
    · exact part115538

theorem part115539 : scan (.fork 59 deck) 1 7 5 f115539 4 276 17610 = true := by decide +kernel
theorem part115540 : scan (.fork 59 deck) 1 7 5 f115540 4 1276 17611 = true := by decide +kernel
theorem part115544 : scan (.fork 59 deck) 1 7 5 f115544 4 5276 17615 = true := by decide +kernel
theorem part115548 : scan (.fork 59 deck) 1 7 5 f115548 4 9276 17619 = true := by decide +kernel
theorem part115552 : scan (.fork 59 deck) 1 7 5 f115552 4 13276 17623 = true := by decide +kernel
theorem part115553 : scan (.fork 59 deck) 1 7 5 f115553 4 14276 17624 = true := by decide +kernel
theorem part115555 : scan (.fork 59 deck) 1 7 5 f115555 4 16276 17626 = true := by decide +kernel
theorem part115556 : scan (.fork 59 deck) 1 7 5 f115556 4 17276 17627 = true := by decide +kernel
theorem part6081 : scan (.fork 59 deck) 1 7 6 f6081 3 276 1761 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part115539
  · apply takeCell
    · decide +kernel
    · exact part115540
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115544
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115548
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115552
  · apply takeCell
    · decide +kernel
    · exact part115553
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115555
  · apply takeCell
    · decide +kernel
    · exact part115556
  · decide +kernel

theorem part115560 : scan (.fork 59 deck) 1 7 5 f115560 4 2376 17622 = true := by decide +kernel
theorem part2195680 : scan (.fork 59 deck) 1 7 4 f2195680 5 24376 176242 = true := by decide +kernel
theorem part2195684 : scan (.fork 59 deck) 1 7 4 f2195684 5 64376 176246 = true := by decide +kernel
theorem part2195686 : scan (.fork 59 deck) 1 7 4 f2195686 5 84376 176248 = true := by decide +kernel
theorem part2195688 : scan (.fork 59 deck) 1 7 4 f2195688 5 104376 176250 = true := by decide +kernel
theorem part2195689 : scan (.fork 59 deck) 1 7 4 f2195689 5 114376 176251 = true := by decide +kernel
theorem part2195690 : scan (.fork 59 deck) 1 7 4 f2195690 5 124376 176252 = true := by decide +kernel
theorem part2195692 : scan (.fork 59 deck) 1 7 4 f2195692 5 144376 176254 = true := by decide +kernel
theorem part115562 : scan (.fork 59 deck) 1 7 5 f115562 4 4376 17624 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2195680
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2195684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2195686
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2195688
  · apply takeCell
    · decide +kernel
    · exact part2195689
  · apply takeCell
    · decide +kernel
    · exact part2195690
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2195692
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part115564 : scan (.fork 59 deck) 1 7 5 f115564 4 6376 17626 = true := by decide +kernel
theorem part115565 : scan (.fork 59 deck) 1 7 5 f115565 4 7376 17627 = true := by decide +kernel
theorem part115566 : scan (.fork 59 deck) 1 7 5 f115566 4 8376 17628 = true := by decide +kernel
theorem part115567 : scan (.fork 59 deck) 1 7 5 f115567 4 9376 17629 = true := by decide +kernel
theorem part115568 : scan (.fork 59 deck) 1 7 5 f115568 4 10376 17630 = true := by decide +kernel
theorem part115569 : scan (.fork 59 deck) 1 7 5 f115569 4 11376 17631 = true := by decide +kernel
theorem part115570 : scan (.fork 59 deck) 1 7 5 f115570 4 12376 17632 = true := by decide +kernel
theorem part115571 : scan (.fork 59 deck) 1 7 5 f115571 4 13376 17633 = true := by decide +kernel
theorem part115574 : scan (.fork 59 deck) 1 7 5 f115574 4 16376 17636 = true := by decide +kernel
theorem part115575 : scan (.fork 59 deck) 1 7 5 f115575 4 17376 17637 = true := by decide +kernel
theorem part115576 : scan (.fork 59 deck) 1 7 5 f115576 4 18376 17638 = true := by decide +kernel
theorem part6082 : scan (.fork 59 deck) 1 7 6 f6082 3 376 1762 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115564
  · apply takeCell
    · decide +kernel
    · exact part115565
  · apply takeCell
    · decide +kernel
    · exact part115566
  · apply takeCell
    · decide +kernel
    · exact part115567
  · apply takeCell
    · decide +kernel
    · exact part115568
  · apply takeCell
    · decide +kernel
    · exact part115569
  · apply takeCell
    · decide +kernel
    · exact part115570
  · apply takeCell
    · decide +kernel
    · exact part115571
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115574
  · apply takeCell
    · decide +kernel
    · exact part115575
  · apply takeCell
    · decide +kernel
    · exact part115576

theorem part115578 : scan (.fork 59 deck) 1 7 5 f115578 4 1476 17631 = true := by decide +kernel
theorem part115584 : scan (.fork 59 deck) 1 7 5 f115584 4 7476 17637 = true := by decide +kernel
theorem part115586 : scan (.fork 59 deck) 1 7 5 f115586 4 9476 17639 = true := by decide +kernel
theorem part115587 : scan (.fork 59 deck) 1 7 5 f115587 4 10476 17640 = true := by decide +kernel
theorem part115592 : scan (.fork 59 deck) 1 7 5 f115592 4 15476 17645 = true := by decide +kernel
theorem part6083 : scan (.fork 59 deck) 1 7 6 f6083 3 476 1763 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115578
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115584
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115586
  · apply takeCell
    · decide +kernel
    · exact part115587
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115592
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part115598 : scan (.fork 59 deck) 1 7 5 f115598 4 2576 17642 = true := by decide +kernel
theorem part115599 : scan (.fork 59 deck) 1 7 5 f115599 4 3576 17643 = true := by decide +kernel
theorem part115600 : scan (.fork 59 deck) 1 7 5 f115600 4 4576 17644 = true := by decide +kernel
theorem part115602 : scan (.fork 59 deck) 1 7 5 f115602 4 6576 17646 = true := by decide +kernel
theorem part2196480 : scan (.fork 59 deck) 1 7 4 f2196480 5 48576 176484 = true := by decide +kernel
theorem part2196484 : scan (.fork 59 deck) 1 7 4 f2196484 5 88576 176488 = true := by decide +kernel
theorem part2196485 : scan (.fork 59 deck) 1 7 4 f2196485 5 98576 176489 = true := by decide +kernel
theorem part2196486 : scan (.fork 59 deck) 1 7 4 f2196486 5 108576 176490 = true := by decide +kernel
theorem part2196488 : scan (.fork 59 deck) 1 7 4 f2196488 5 128576 176492 = true := by decide +kernel
theorem part2196493 : scan (.fork 59 deck) 1 7 4 f2196493 5 178576 176497 = true := by decide +kernel
theorem part115604 : scan (.fork 59 deck) 1 7 5 f115604 4 8576 17648 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2196480
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2196484
  · apply takeCell
    · decide +kernel
    · exact part2196485
  · apply takeCell
    · decide +kernel
    · exact part2196486
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2196488
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2196493
  · decide +kernel

theorem part115605 : scan (.fork 59 deck) 1 7 5 f115605 4 9576 17649 = true := by decide +kernel
theorem part115606 : scan (.fork 59 deck) 1 7 5 f115606 4 10576 17650 = true := by decide +kernel
theorem part115608 : scan (.fork 59 deck) 1 7 5 f115608 4 12576 17652 = true := by decide +kernel
theorem part115609 : scan (.fork 59 deck) 1 7 5 f115609 4 13576 17653 = true := by decide +kernel
theorem part115610 : scan (.fork 59 deck) 1 7 5 f115610 4 14576 17654 = true := by decide +kernel
theorem part115612 : scan (.fork 59 deck) 1 7 5 f115612 4 16576 17656 = true := by decide +kernel
theorem part115613 : scan (.fork 59 deck) 1 7 5 f115613 4 17576 17657 = true := by decide +kernel
theorem part115614 : scan (.fork 59 deck) 1 7 5 f115614 4 18576 17658 = true := by decide +kernel
theorem part6084 : scan (.fork 59 deck) 1 7 6 f6084 3 576 1764 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115598
  · apply takeCell
    · decide +kernel
    · exact part115599
  · apply takeCell
    · decide +kernel
    · exact part115600
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115602
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115604
  · apply takeCell
    · decide +kernel
    · exact part115605
  · apply takeCell
    · decide +kernel
    · exact part115606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115608
  · apply takeCell
    · decide +kernel
    · exact part115609
  · apply takeCell
    · decide +kernel
    · exact part115610
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115612
  · apply takeCell
    · decide +kernel
    · exact part115613
  · apply takeCell
    · decide +kernel
    · exact part115614

theorem part115615 : scan (.fork 59 deck) 1 7 5 f115615 4 676 17650 = true := by decide +kernel
theorem part115616 : scan (.fork 59 deck) 1 7 5 f115616 4 1676 17651 = true := by decide +kernel
theorem part115618 : scan (.fork 59 deck) 1 7 5 f115618 4 3676 17653 = true := by decide +kernel
theorem part115619 : scan (.fork 59 deck) 1 7 5 f115619 4 4676 17654 = true := by decide +kernel
theorem part115620 : scan (.fork 59 deck) 1 7 5 f115620 4 5676 17655 = true := by decide +kernel
theorem part115621 : scan (.fork 59 deck) 1 7 5 f115621 4 6676 17656 = true := by decide +kernel
theorem part115622 : scan (.fork 59 deck) 1 7 5 f115622 4 7676 17657 = true := by decide +kernel
theorem part115624 : scan (.fork 59 deck) 1 7 5 f115624 4 9676 17659 = true := by decide +kernel
theorem part115625 : scan (.fork 59 deck) 1 7 5 f115625 4 10676 17660 = true := by decide +kernel
theorem part115628 : scan (.fork 59 deck) 1 7 5 f115628 4 13676 17663 = true := by decide +kernel
theorem part115630 : scan (.fork 59 deck) 1 7 5 f115630 4 15676 17665 = true := by decide +kernel
theorem part115632 : scan (.fork 59 deck) 1 7 5 f115632 4 17676 17667 = true := by decide +kernel
theorem part6085 : scan (.fork 59 deck) 1 7 6 f6085 3 676 1765 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part115615
  · apply takeCell
    · decide +kernel
    · exact part115616
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115618
  · apply takeCell
    · decide +kernel
    · exact part115619
  · apply takeCell
    · decide +kernel
    · exact part115620
  · apply takeCell
    · decide +kernel
    · exact part115621
  · apply takeCell
    · decide +kernel
    · exact part115622
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115624
  · apply takeCell
    · decide +kernel
    · exact part115625
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115628
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115630
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115632
  · decide +kernel

theorem part115634 : scan (.fork 59 deck) 1 7 5 f115634 4 776 17660 = true := by decide +kernel
theorem part115636 : scan (.fork 59 deck) 1 7 5 f115636 4 2776 17662 = true := by decide +kernel
theorem part115640 : scan (.fork 59 deck) 1 7 5 f115640 4 6776 17666 = true := by decide +kernel
theorem part115642 : scan (.fork 59 deck) 1 7 5 f115642 4 8776 17668 = true := by decide +kernel
theorem part115644 : scan (.fork 59 deck) 1 7 5 f115644 4 10776 17670 = true := by decide +kernel
theorem part115645 : scan (.fork 59 deck) 1 7 5 f115645 4 11776 17671 = true := by decide +kernel
theorem part115646 : scan (.fork 59 deck) 1 7 5 f115646 4 12776 17672 = true := by decide +kernel
theorem part115650 : scan (.fork 59 deck) 1 7 5 f115650 4 16776 17676 = true := by decide +kernel
theorem part115651 : scan (.fork 59 deck) 1 7 5 f115651 4 17776 17677 = true := by decide +kernel
theorem part115652 : scan (.fork 59 deck) 1 7 5 f115652 4 18776 17678 = true := by decide +kernel
theorem part6086 : scan (.fork 59 deck) 1 7 6 f6086 3 776 1766 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part115634
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115636
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115640
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115642
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115644
  · apply takeCell
    · decide +kernel
    · exact part115645
  · apply takeCell
    · decide +kernel
    · exact part115646
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115650
  · apply takeCell
    · decide +kernel
    · exact part115651
  · apply takeCell
    · decide +kernel
    · exact part115652

theorem part6087 : scan (.fork 59 deck) 1 7 6 f6087 3 876 1767 = true := by decide +kernel
theorem part115673 : scan (.fork 59 deck) 1 7 5 f115673 4 1976 17681 = true := by decide +kernel
theorem part115674 : scan (.fork 59 deck) 1 7 5 f115674 4 2976 17682 = true := by decide +kernel
theorem part115675 : scan (.fork 59 deck) 1 7 5 f115675 4 3976 17683 = true := by decide +kernel
theorem part115676 : scan (.fork 59 deck) 1 7 5 f115676 4 4976 17684 = true := by decide +kernel
theorem part115678 : scan (.fork 59 deck) 1 7 5 f115678 4 6976 17686 = true := by decide +kernel
theorem part115679 : scan (.fork 59 deck) 1 7 5 f115679 4 7976 17687 = true := by decide +kernel
theorem part115680 : scan (.fork 59 deck) 1 7 5 f115680 4 8976 17688 = true := by decide +kernel
theorem part115681 : scan (.fork 59 deck) 1 7 5 f115681 4 9976 17689 = true := by decide +kernel
theorem part115682 : scan (.fork 59 deck) 1 7 5 f115682 4 10976 17690 = true := by decide +kernel
theorem part115683 : scan (.fork 59 deck) 1 7 5 f115683 4 11976 17691 = true := by decide +kernel
theorem part115684 : scan (.fork 59 deck) 1 7 5 f115684 4 12976 17692 = true := by decide +kernel
theorem part115685 : scan (.fork 59 deck) 1 7 5 f115685 4 13976 17693 = true := by decide +kernel
theorem part115686 : scan (.fork 59 deck) 1 7 5 f115686 4 14976 17694 = true := by decide +kernel
theorem part115687 : scan (.fork 59 deck) 1 7 5 f115687 4 15976 17695 = true := by decide +kernel
theorem part2198080 : scan (.fork 59 deck) 1 7 4 f2198080 5 96976 176968 = true := by decide +kernel
theorem part2198081 : scan (.fork 59 deck) 1 7 4 f2198081 5 106976 176969 = true := by decide +kernel
theorem part2198084 : scan (.fork 59 deck) 1 7 4 f2198084 5 136976 176972 = true := by decide +kernel
theorem part2198088 : scan (.fork 59 deck) 1 7 4 f2198088 5 176976 176976 = true := by decide +kernel
theorem part2198089 : scan (.fork 59 deck) 1 7 4 f2198089 5 186976 176977 = true := by decide +kernel
theorem part115688 : scan (.fork 59 deck) 1 7 5 f115688 4 16976 17696 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part2198080
  · apply takeCell
    · decide +kernel
    · exact part2198081
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2198084
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2198088
  · apply takeCell
    · decide +kernel
    · exact part2198089
  · decide +kernel

theorem part115689 : scan (.fork 59 deck) 1 7 5 f115689 4 17976 17697 = true := by decide +kernel
theorem part115690 : scan (.fork 59 deck) 1 7 5 f115690 4 18976 17698 = true := by decide +kernel
theorem part6088 : scan (.fork 59 deck) 1 7 6 f6088 3 976 1768 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115673
  · apply takeCell
    · decide +kernel
    · exact part115674
  · apply takeCell
    · decide +kernel
    · exact part115675
  · apply takeCell
    · decide +kernel
    · exact part115676
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115678
  · apply takeCell
    · decide +kernel
    · exact part115679
  · apply takeCell
    · decide +kernel
    · exact part115680
  · apply takeCell
    · decide +kernel
    · exact part115681
  · apply takeCell
    · decide +kernel
    · exact part115682
  · apply takeCell
    · decide +kernel
    · exact part115683
  · apply takeCell
    · decide +kernel
    · exact part115684
  · apply takeCell
    · decide +kernel
    · exact part115685
  · apply takeCell
    · decide +kernel
    · exact part115686
  · apply takeCell
    · decide +kernel
    · exact part115687
  · apply takeCell
    · decide +kernel
    · exact part115688
  · apply takeCell
    · decide +kernel
    · exact part115689
  · apply takeCell
    · decide +kernel
    · exact part115690

theorem part115694 : scan (.fork 59 deck) 1 7 5 f115694 4 4076 17693 = true := by decide +kernel
theorem part115695 : scan (.fork 59 deck) 1 7 5 f115695 4 5076 17694 = true := by decide +kernel
theorem part115696 : scan (.fork 59 deck) 1 7 5 f115696 4 6076 17695 = true := by decide +kernel
theorem part115699 : scan (.fork 59 deck) 1 7 5 f115699 4 9076 17698 = true := by decide +kernel
theorem part115700 : scan (.fork 59 deck) 1 7 5 f115700 4 10076 17699 = true := by decide +kernel
theorem part115701 : scan (.fork 59 deck) 1 7 5 f115701 4 11076 17700 = true := by decide +kernel
theorem part115704 : scan (.fork 59 deck) 1 7 5 f115704 4 14076 17703 = true := by decide +kernel
theorem part115705 : scan (.fork 59 deck) 1 7 5 f115705 4 15076 17704 = true := by decide +kernel
theorem part115706 : scan (.fork 59 deck) 1 7 5 f115706 4 16076 17705 = true := by decide +kernel
theorem part115708 : scan (.fork 59 deck) 1 7 5 f115708 4 18076 17707 = true := by decide +kernel
theorem part6089 : scan (.fork 59 deck) 1 7 6 f6089 3 1076 1769 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115694
  · apply takeCell
    · decide +kernel
    · exact part115695
  · apply takeCell
    · decide +kernel
    · exact part115696
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115699
  · apply takeCell
    · decide +kernel
    · exact part115700
  · apply takeCell
    · decide +kernel
    · exact part115701
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115704
  · apply takeCell
    · decide +kernel
    · exact part115705
  · apply takeCell
    · decide +kernel
    · exact part115706
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115708
  · decide +kernel

theorem part115712 : scan (.fork 59 deck) 1 7 5 f115712 4 3176 17702 = true := by decide +kernel
theorem part115719 : scan (.fork 59 deck) 1 7 5 f115719 4 10176 17709 = true := by decide +kernel
theorem part115720 : scan (.fork 59 deck) 1 7 5 f115720 4 11176 17710 = true := by decide +kernel
theorem part115722 : scan (.fork 59 deck) 1 7 5 f115722 4 13176 17712 = true := by decide +kernel
theorem part115723 : scan (.fork 59 deck) 1 7 5 f115723 4 14176 17713 = true := by decide +kernel
theorem part115724 : scan (.fork 59 deck) 1 7 5 f115724 4 15176 17714 = true := by decide +kernel
theorem part115726 : scan (.fork 59 deck) 1 7 5 f115726 4 17176 17716 = true := by decide +kernel
theorem part115728 : scan (.fork 59 deck) 1 7 5 f115728 4 19176 17718 = true := by decide +kernel
theorem part6090 : scan (.fork 59 deck) 1 7 6 f6090 3 1176 1770 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115712
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115719
  · apply takeCell
    · decide +kernel
    · exact part115720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115722
  · apply takeCell
    · decide +kernel
    · exact part115723
  · apply takeCell
    · decide +kernel
    · exact part115724
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115726
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115728

theorem part115729 : scan (.fork 59 deck) 1 7 5 f115729 4 1276 17710 = true := by decide +kernel
theorem part115730 : scan (.fork 59 deck) 1 7 5 f115730 4 2276 17711 = true := by decide +kernel
theorem part115736 : scan (.fork 59 deck) 1 7 5 f115736 4 8276 17717 = true := by decide +kernel
theorem part115738 : scan (.fork 59 deck) 1 7 5 f115738 4 10276 17719 = true := by decide +kernel
theorem part115739 : scan (.fork 59 deck) 1 7 5 f115739 4 11276 17720 = true := by decide +kernel
theorem part115742 : scan (.fork 59 deck) 1 7 5 f115742 4 14276 17723 = true := by decide +kernel
theorem part115744 : scan (.fork 59 deck) 1 7 5 f115744 4 16276 17725 = true := by decide +kernel
theorem part6091 : scan (.fork 59 deck) 1 7 6 f6091 3 1276 1771 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part115729
  · apply takeCell
    · decide +kernel
    · exact part115730
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115736
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115738
  · apply takeCell
    · decide +kernel
    · exact part115739
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115742
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115744
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part115758 : scan (.fork 59 deck) 1 7 5 f115758 4 11376 17730 = true := by decide +kernel
theorem part115760 : scan (.fork 59 deck) 1 7 5 f115760 4 13376 17732 = true := by decide +kernel
theorem part115761 : scan (.fork 59 deck) 1 7 5 f115761 4 14376 17733 = true := by decide +kernel
theorem part115762 : scan (.fork 59 deck) 1 7 5 f115762 4 15376 17734 = true := by decide +kernel
theorem part115763 : scan (.fork 59 deck) 1 7 5 f115763 4 16376 17735 = true := by decide +kernel
theorem part115764 : scan (.fork 59 deck) 1 7 5 f115764 4 17376 17736 = true := by decide +kernel
theorem part115765 : scan (.fork 59 deck) 1 7 5 f115765 4 18376 17737 = true := by decide +kernel
theorem part115766 : scan (.fork 59 deck) 1 7 5 f115766 4 19376 17738 = true := by decide +kernel
theorem part6092 : scan (.fork 59 deck) 1 7 6 f6092 3 1376 1772 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part115758
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115760
  · apply takeCell
    · decide +kernel
    · exact part115761
  · apply takeCell
    · decide +kernel
    · exact part115762
  · apply takeCell
    · decide +kernel
    · exact part115763
  · apply takeCell
    · decide +kernel
    · exact part115764
  · apply takeCell
    · decide +kernel
    · exact part115765
  · apply takeCell
    · decide +kernel
    · exact part115766

theorem part115768 : scan (.fork 59 deck) 1 7 5 f115768 4 2476 17731 = true := by decide +kernel
theorem part115769 : scan (.fork 59 deck) 1 7 5 f115769 4 3476 17732 = true := by decide +kernel
theorem part115770 : scan (.fork 59 deck) 1 7 5 f115770 4 4476 17733 = true := by decide +kernel
theorem part115774 : scan (.fork 59 deck) 1 7 5 f115774 4 8476 17737 = true := by decide +kernel
theorem part115778 : scan (.fork 59 deck) 1 7 5 f115778 4 12476 17741 = true := by decide +kernel
theorem part115779 : scan (.fork 59 deck) 1 7 5 f115779 4 13476 17742 = true := by decide +kernel
theorem part115784 : scan (.fork 59 deck) 1 7 5 f115784 4 18476 17747 = true := by decide +kernel
theorem part6093 : scan (.fork 59 deck) 1 7 6 f6093 3 1476 1773 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115768
  · apply takeCell
    · decide +kernel
    · exact part115769
  · apply takeCell
    · decide +kernel
    · exact part115770
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115774
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115778
  · apply takeCell
    · decide +kernel
    · exact part115779
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115784
  · decide +kernel

theorem part115799 : scan (.fork 59 deck) 1 7 5 f115799 4 14576 17753 = true := by decide +kernel
theorem part115800 : scan (.fork 59 deck) 1 7 5 f115800 4 15576 17754 = true := by decide +kernel
theorem part115801 : scan (.fork 59 deck) 1 7 5 f115801 4 16576 17755 = true := by decide +kernel
theorem part115802 : scan (.fork 59 deck) 1 7 5 f115802 4 17576 17756 = true := by decide +kernel
theorem part115804 : scan (.fork 59 deck) 1 7 5 f115804 4 19576 17758 = true := by decide +kernel
theorem part6094 : scan (.fork 59 deck) 1 7 6 f6094 3 1576 1774 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part115799
  · apply takeCell
    · decide +kernel
    · exact part115800
  · apply takeCell
    · decide +kernel
    · exact part115801
  · apply takeCell
    · decide +kernel
    · exact part115802
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115804

theorem part115805 : scan (.fork 59 deck) 1 7 5 f115805 4 1676 17750 = true := by decide +kernel
theorem part115806 : scan (.fork 59 deck) 1 7 5 f115806 4 2676 17751 = true := by decide +kernel
theorem part115814 : scan (.fork 59 deck) 1 7 5 f115814 4 10676 17759 = true := by decide +kernel
theorem part115815 : scan (.fork 59 deck) 1 7 5 f115815 4 11676 17760 = true := by decide +kernel
theorem part115816 : scan (.fork 59 deck) 1 7 5 f115816 4 12676 17761 = true := by decide +kernel
theorem part115818 : scan (.fork 59 deck) 1 7 5 f115818 4 14676 17763 = true := by decide +kernel
theorem part6095 : scan (.fork 59 deck) 1 7 6 f6095 3 1676 1775 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part115805
  · apply takeCell
    · decide +kernel
    · exact part115806
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115814
  · apply takeCell
    · decide +kernel
    · exact part115815
  · apply takeCell
    · decide +kernel
    · exact part115816
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115818
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part115836 : scan (.fork 59 deck) 1 7 5 f115836 4 13776 17772 = true := by decide +kernel
theorem part115838 : scan (.fork 59 deck) 1 7 5 f115838 4 15776 17774 = true := by decide +kernel
theorem part2200960 : scan (.fork 59 deck) 1 7 4 f2200960 5 17776 177760 = true := by decide +kernel
theorem part2200964 : scan (.fork 59 deck) 1 7 4 f2200964 5 57776 177764 = true := by decide +kernel
theorem part2200976 : scan (.fork 59 deck) 1 7 4 f2200976 5 177776 177776 = true := by decide +kernel
theorem part2200978 : scan (.fork 59 deck) 1 7 4 f2200978 5 197776 177778 = true := by decide +kernel
theorem part115840 : scan (.fork 59 deck) 1 7 5 f115840 4 17776 17776 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2200960
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2200964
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
    · exact part2200976
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2200978

theorem part115841 : scan (.fork 59 deck) 1 7 5 f115841 4 18776 17777 = true := by decide +kernel
theorem part115842 : scan (.fork 59 deck) 1 7 5 f115842 4 19776 17778 = true := by decide +kernel
theorem part6096 : scan (.fork 59 deck) 1 7 6 f6096 3 1776 1776 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part115836
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115838
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115840
  · apply takeCell
    · decide +kernel
    · exact part115841
  · apply takeCell
    · decide +kernel
    · exact part115842

theorem part115843 : scan (.fork 59 deck) 1 7 5 f115843 4 1876 17770 = true := by decide +kernel
theorem part115844 : scan (.fork 59 deck) 1 7 5 f115844 4 2876 17771 = true := by decide +kernel
theorem part115845 : scan (.fork 59 deck) 1 7 5 f115845 4 3876 17772 = true := by decide +kernel
theorem part115847 : scan (.fork 59 deck) 1 7 5 f115847 4 5876 17774 = true := by decide +kernel
theorem part115848 : scan (.fork 59 deck) 1 7 5 f115848 4 6876 17775 = true := by decide +kernel
theorem part115849 : scan (.fork 59 deck) 1 7 5 f115849 4 7876 17776 = true := by decide +kernel
theorem part115850 : scan (.fork 59 deck) 1 7 5 f115850 4 8876 17777 = true := by decide +kernel
theorem part115851 : scan (.fork 59 deck) 1 7 5 f115851 4 9876 17778 = true := by decide +kernel
theorem part115852 : scan (.fork 59 deck) 1 7 5 f115852 4 10876 17779 = true := by decide +kernel
theorem part115854 : scan (.fork 59 deck) 1 7 5 f115854 4 12876 17781 = true := by decide +kernel
theorem part115855 : scan (.fork 59 deck) 1 7 5 f115855 4 13876 17782 = true := by decide +kernel
theorem part2201265 : scan (.fork 59 deck) 1 7 4 f2201265 5 24876 177831 = true := by decide +kernel
theorem part2201269 : scan (.fork 59 deck) 1 7 4 f2201269 5 64876 177835 = true := by decide +kernel
theorem part2201277 : scan (.fork 59 deck) 1 7 4 f2201277 5 144876 177843 = true := by decide +kernel
theorem part2201278 : scan (.fork 59 deck) 1 7 4 f2201278 5 154876 177844 = true := by decide +kernel
theorem part115856 : scan (.fork 59 deck) 1 7 5 f115856 4 14876 17783 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2201265
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2201269
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2201277
  · apply takeCell
    · decide +kernel
    · exact part2201278
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part115858 : scan (.fork 59 deck) 1 7 5 f115858 4 16876 17785 = true := by decide +kernel
theorem part115859 : scan (.fork 59 deck) 1 7 5 f115859 4 17876 17786 = true := by decide +kernel
theorem part115860 : scan (.fork 59 deck) 1 7 5 f115860 4 18876 17787 = true := by decide +kernel
theorem part6097 : scan (.fork 59 deck) 1 7 6 f6097 3 1876 1777 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part115843
  · apply takeCell
    · decide +kernel
    · exact part115844
  · apply takeCell
    · decide +kernel
    · exact part115845
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115847
  · apply takeCell
    · decide +kernel
    · exact part115848
  · apply takeCell
    · decide +kernel
    · exact part115849
  · apply takeCell
    · decide +kernel
    · exact part115850
  · apply takeCell
    · decide +kernel
    · exact part115851
  · apply takeCell
    · decide +kernel
    · exact part115852
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115854
  · apply takeCell
    · decide +kernel
    · exact part115855
  · apply takeCell
    · decide +kernel
    · exact part115856
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115858
  · apply takeCell
    · decide +kernel
    · exact part115859
  · apply takeCell
    · decide +kernel
    · exact part115860
  · decide +kernel

theorem part115864 : scan (.fork 59 deck) 1 7 5 f115864 4 3976 17782 = true := by decide +kernel
theorem part115867 : scan (.fork 59 deck) 1 7 5 f115867 4 6976 17785 = true := by decide +kernel
theorem part115868 : scan (.fork 59 deck) 1 7 5 f115868 4 7976 17786 = true := by decide +kernel
theorem part115871 : scan (.fork 59 deck) 1 7 5 f115871 4 10976 17789 = true := by decide +kernel
theorem part115872 : scan (.fork 59 deck) 1 7 5 f115872 4 11976 17790 = true := by decide +kernel
theorem part115873 : scan (.fork 59 deck) 1 7 5 f115873 4 12976 17791 = true := by decide +kernel
theorem part115874 : scan (.fork 59 deck) 1 7 5 f115874 4 13976 17792 = true := by decide +kernel
theorem part115875 : scan (.fork 59 deck) 1 7 5 f115875 4 14976 17793 = true := by decide +kernel
theorem part115876 : scan (.fork 59 deck) 1 7 5 f115876 4 15976 17794 = true := by decide +kernel
theorem part115877 : scan (.fork 59 deck) 1 7 5 f115877 4 16976 17795 = true := by decide +kernel
theorem part115878 : scan (.fork 59 deck) 1 7 5 f115878 4 17976 17796 = true := by decide +kernel
theorem part115879 : scan (.fork 59 deck) 1 7 5 f115879 4 18976 17797 = true := by decide +kernel
theorem part115880 : scan (.fork 59 deck) 1 7 5 f115880 4 19976 17798 = true := by decide +kernel
theorem part6098 : scan (.fork 59 deck) 1 7 6 f6098 3 1976 1778 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115864
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115867
  · apply takeCell
    · decide +kernel
    · exact part115868
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115871
  · apply takeCell
    · decide +kernel
    · exact part115872
  · apply takeCell
    · decide +kernel
    · exact part115873
  · apply takeCell
    · decide +kernel
    · exact part115874
  · apply takeCell
    · decide +kernel
    · exact part115875
  · apply takeCell
    · decide +kernel
    · exact part115876
  · apply takeCell
    · decide +kernel
    · exact part115877
  · apply takeCell
    · decide +kernel
    · exact part115878
  · apply takeCell
    · decide +kernel
    · exact part115879
  · apply takeCell
    · decide +kernel
    · exact part115880

theorem part320 : scan (.fork 59 deck) 1 7 7 f320 2 176 176 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6080
  · apply takeCell
    · decide +kernel
    · exact part6081
  · apply takeCell
    · decide +kernel
    · exact part6082
  · apply takeCell
    · decide +kernel
    · exact part6083
  · apply takeCell
    · decide +kernel
    · exact part6084
  · apply takeCell
    · decide +kernel
    · exact part6085
  · apply takeCell
    · decide +kernel
    · exact part6086
  · apply takeCell
    · decide +kernel
    · exact part6087
  · apply takeCell
    · decide +kernel
    · exact part6088
  · apply takeCell
    · decide +kernel
    · exact part6089
  · apply takeCell
    · decide +kernel
    · exact part6090
  · apply takeCell
    · decide +kernel
    · exact part6091
  · apply takeCell
    · decide +kernel
    · exact part6092
  · apply takeCell
    · decide +kernel
    · exact part6093
  · apply takeCell
    · decide +kernel
    · exact part6094
  · apply takeCell
    · decide +kernel
    · exact part6095
  · apply takeCell
    · decide +kernel
    · exact part6096
  · apply takeCell
    · decide +kernel
    · exact part6097
  · apply takeCell
    · decide +kernel
    · exact part6098

theorem part115884 : scan (.fork 59 deck) 1 7 5 f115884 4 3186 17703 = true := by decide +kernel
theorem part115886 : scan (.fork 59 deck) 1 7 5 f115886 4 5186 17705 = true := by decide +kernel
theorem part115887 : scan (.fork 59 deck) 1 7 5 f115887 4 6186 17706 = true := by decide +kernel
theorem part115888 : scan (.fork 59 deck) 1 7 5 f115888 4 7186 17707 = true := by decide +kernel
theorem part115889 : scan (.fork 59 deck) 1 7 5 f115889 4 8186 17708 = true := by decide +kernel
theorem part115890 : scan (.fork 59 deck) 1 7 5 f115890 4 9186 17709 = true := by decide +kernel
theorem part115892 : scan (.fork 59 deck) 1 7 5 f115892 4 11186 17711 = true := by decide +kernel
theorem part115893 : scan (.fork 59 deck) 1 7 5 f115893 4 12186 17712 = true := by decide +kernel
theorem part115894 : scan (.fork 59 deck) 1 7 5 f115894 4 13186 17713 = true := by decide +kernel
theorem part115895 : scan (.fork 59 deck) 1 7 5 f115895 4 14186 17714 = true := by decide +kernel
theorem part115896 : scan (.fork 59 deck) 1 7 5 f115896 4 15186 17715 = true := by decide +kernel
theorem part115897 : scan (.fork 59 deck) 1 7 5 f115897 4 16186 17716 = true := by decide +kernel
theorem part6099 : scan (.fork 59 deck) 1 7 6 f6099 3 186 1770 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115884
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115886
  · apply takeCell
    · decide +kernel
    · exact part115887
  · apply takeCell
    · decide +kernel
    · exact part115888
  · apply takeCell
    · decide +kernel
    · exact part115889
  · apply takeCell
    · decide +kernel
    · exact part115890
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115892
  · apply takeCell
    · decide +kernel
    · exact part115893
  · apply takeCell
    · decide +kernel
    · exact part115894
  · apply takeCell
    · decide +kernel
    · exact part115895
  · apply takeCell
    · decide +kernel
    · exact part115896
  · apply takeCell
    · decide +kernel
    · exact part115897
  · decide +kernel
  · decide +kernel

theorem part115902 : scan (.fork 59 deck) 1 7 5 f115902 4 2286 17712 = true := by decide +kernel
theorem part115903 : scan (.fork 59 deck) 1 7 5 f115903 4 3286 17713 = true := by decide +kernel
theorem part115905 : scan (.fork 59 deck) 1 7 5 f115905 4 5286 17715 = true := by decide +kernel
theorem part115906 : scan (.fork 59 deck) 1 7 5 f115906 4 6286 17716 = true := by decide +kernel
theorem part115908 : scan (.fork 59 deck) 1 7 5 f115908 4 8286 17718 = true := by decide +kernel
theorem part2202276 : scan (.fork 59 deck) 1 7 4 f2202276 5 59286 177195 = true := by decide +kernel
theorem part2202277 : scan (.fork 59 deck) 1 7 4 f2202277 5 69286 177196 = true := by decide +kernel
theorem part2202284 : scan (.fork 59 deck) 1 7 4 f2202284 5 139286 177203 = true := by decide +kernel
theorem part2202285 : scan (.fork 59 deck) 1 7 4 f2202285 5 149286 177204 = true := by decide +kernel
theorem part2202288 : scan (.fork 59 deck) 1 7 4 f2202288 5 179286 177207 = true := by decide +kernel
theorem part2202289 : scan (.fork 59 deck) 1 7 4 f2202289 5 189286 177208 = true := by decide +kernel
theorem part115909 : scan (.fork 59 deck) 1 7 5 f115909 4 9286 17719 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2202276
  · apply takeCell
    · decide +kernel
    · exact part2202277
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2202284
  · apply takeCell
    · decide +kernel
    · exact part2202285
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2202288
  · apply takeCell
    · decide +kernel
    · exact part2202289

theorem part115910 : scan (.fork 59 deck) 1 7 5 f115910 4 10286 17720 = true := by decide +kernel
theorem part115914 : scan (.fork 59 deck) 1 7 5 f115914 4 14286 17724 = true := by decide +kernel
theorem part115917 : scan (.fork 59 deck) 1 7 5 f115917 4 17286 17727 = true := by decide +kernel
theorem part115918 : scan (.fork 59 deck) 1 7 5 f115918 4 18286 17728 = true := by decide +kernel
theorem part6100 : scan (.fork 59 deck) 1 7 6 f6100 3 286 1771 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115902
  · apply takeCell
    · decide +kernel
    · exact part115903
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115905
  · apply takeCell
    · decide +kernel
    · exact part115906
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115908
  · apply takeCell
    · decide +kernel
    · exact part115909
  · apply takeCell
    · decide +kernel
    · exact part115910
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115914
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115917
  · apply takeCell
    · decide +kernel
    · exact part115918

theorem part115921 : scan (.fork 59 deck) 1 7 5 f115921 4 2386 17722 = true := by decide +kernel
theorem part115922 : scan (.fork 59 deck) 1 7 5 f115922 4 3386 17723 = true := by decide +kernel
theorem part115923 : scan (.fork 59 deck) 1 7 5 f115923 4 4386 17724 = true := by decide +kernel
theorem part115925 : scan (.fork 59 deck) 1 7 5 f115925 4 6386 17726 = true := by decide +kernel
theorem part115926 : scan (.fork 59 deck) 1 7 5 f115926 4 7386 17727 = true := by decide +kernel
theorem part115927 : scan (.fork 59 deck) 1 7 5 f115927 4 8386 17728 = true := by decide +kernel
theorem part115928 : scan (.fork 59 deck) 1 7 5 f115928 4 9386 17729 = true := by decide +kernel
theorem part115931 : scan (.fork 59 deck) 1 7 5 f115931 4 12386 17732 = true := by decide +kernel
theorem part115933 : scan (.fork 59 deck) 1 7 5 f115933 4 14386 17734 = true := by decide +kernel
theorem part115935 : scan (.fork 59 deck) 1 7 5 f115935 4 16386 17736 = true := by decide +kernel
theorem part6101 : scan (.fork 59 deck) 1 7 6 f6101 3 386 1772 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115921
  · apply takeCell
    · decide +kernel
    · exact part115922
  · apply takeCell
    · decide +kernel
    · exact part115923
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115925
  · apply takeCell
    · decide +kernel
    · exact part115926
  · apply takeCell
    · decide +kernel
    · exact part115927
  · apply takeCell
    · decide +kernel
    · exact part115928
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115931
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115933
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115935
  · decide +kernel
  · decide +kernel

theorem part6102 : scan (.fork 59 deck) 1 7 6 f6102 3 486 1773 = true := by decide +kernel
theorem part6103 : scan (.fork 59 deck) 1 7 6 f6103 3 586 1774 = true := by decide +kernel
theorem part6104 : scan (.fork 59 deck) 1 7 6 f6104 3 686 1775 = true := by decide +kernel
theorem part115997 : scan (.fork 59 deck) 1 7 5 f115997 4 2786 17762 = true := by decide +kernel
theorem part115998 : scan (.fork 59 deck) 1 7 5 f115998 4 3786 17763 = true := by decide +kernel
theorem part116000 : scan (.fork 59 deck) 1 7 5 f116000 4 5786 17765 = true := by decide +kernel
theorem part116001 : scan (.fork 59 deck) 1 7 5 f116001 4 6786 17766 = true := by decide +kernel
theorem part116003 : scan (.fork 59 deck) 1 7 5 f116003 4 8786 17768 = true := by decide +kernel
theorem part116004 : scan (.fork 59 deck) 1 7 5 f116004 4 9786 17769 = true := by decide +kernel
theorem part116005 : scan (.fork 59 deck) 1 7 5 f116005 4 10786 17770 = true := by decide +kernel
theorem part116006 : scan (.fork 59 deck) 1 7 5 f116006 4 11786 17771 = true := by decide +kernel
theorem part116007 : scan (.fork 59 deck) 1 7 5 f116007 4 12786 17772 = true := by decide +kernel
theorem part116009 : scan (.fork 59 deck) 1 7 5 f116009 4 14786 17774 = true := by decide +kernel
theorem part116010 : scan (.fork 59 deck) 1 7 5 f116010 4 15786 17775 = true := by decide +kernel
theorem part116013 : scan (.fork 59 deck) 1 7 5 f116013 4 18786 17778 = true := by decide +kernel
theorem part6105 : scan (.fork 59 deck) 1 7 6 f6105 3 786 1776 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115997
  · apply takeCell
    · decide +kernel
    · exact part115998
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116000
  · apply takeCell
    · decide +kernel
    · exact part116001
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116003
  · apply takeCell
    · decide +kernel
    · exact part116004
  · apply takeCell
    · decide +kernel
    · exact part116005
  · apply takeCell
    · decide +kernel
    · exact part116006
  · apply takeCell
    · decide +kernel
    · exact part116007
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116009
  · apply takeCell
    · decide +kernel
    · exact part116010
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116013

theorem part116014 : scan (.fork 59 deck) 1 7 5 f116014 4 886 17770 = true := by decide +kernel
theorem part116017 : scan (.fork 59 deck) 1 7 5 f116017 4 3886 17773 = true := by decide +kernel
theorem part116018 : scan (.fork 59 deck) 1 7 5 f116018 4 4886 17774 = true := by decide +kernel
theorem part116021 : scan (.fork 59 deck) 1 7 5 f116021 4 7886 17777 = true := by decide +kernel
theorem part116022 : scan (.fork 59 deck) 1 7 5 f116022 4 8886 17778 = true := by decide +kernel
theorem part116027 : scan (.fork 59 deck) 1 7 5 f116027 4 13886 17783 = true := by decide +kernel
theorem part116029 : scan (.fork 59 deck) 1 7 5 f116029 4 15886 17785 = true := by decide +kernel
theorem part116030 : scan (.fork 59 deck) 1 7 5 f116030 4 16886 17786 = true := by decide +kernel
theorem part6106 : scan (.fork 59 deck) 1 7 6 f6106 3 886 1777 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116014
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116017
  · apply takeCell
    · decide +kernel
    · exact part116018
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116021
  · apply takeCell
    · decide +kernel
    · exact part116022
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116027
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116029
  · apply takeCell
    · decide +kernel
    · exact part116030
  · decide +kernel
  · decide +kernel

theorem part6107 : scan (.fork 59 deck) 1 7 6 f6107 3 986 1778 = true := by decide +kernel
theorem part116052 : scan (.fork 59 deck) 1 7 5 f116052 4 1086 17790 = true := by decide +kernel
theorem part116054 : scan (.fork 59 deck) 1 7 5 f116054 4 3086 17792 = true := by decide +kernel
theorem part116055 : scan (.fork 59 deck) 1 7 5 f116055 4 4086 17793 = true := by decide +kernel
theorem part116056 : scan (.fork 59 deck) 1 7 5 f116056 4 5086 17794 = true := by decide +kernel
theorem part116058 : scan (.fork 59 deck) 1 7 5 f116058 4 7086 17796 = true := by decide +kernel
theorem part116059 : scan (.fork 59 deck) 1 7 5 f116059 4 8086 17797 = true := by decide +kernel
theorem part116060 : scan (.fork 59 deck) 1 7 5 f116060 4 9086 17798 = true := by decide +kernel
theorem part116061 : scan (.fork 59 deck) 1 7 5 f116061 4 10086 17799 = true := by decide +kernel
theorem part116063 : scan (.fork 59 deck) 1 7 5 f116063 4 12086 17801 = true := by decide +kernel
theorem part116064 : scan (.fork 59 deck) 1 7 5 f116064 4 13086 17802 = true := by decide +kernel
theorem part116065 : scan (.fork 59 deck) 1 7 5 f116065 4 14086 17803 = true := by decide +kernel
theorem part116066 : scan (.fork 59 deck) 1 7 5 f116066 4 15086 17804 = true := by decide +kernel
theorem part116067 : scan (.fork 59 deck) 1 7 5 f116067 4 16086 17805 = true := by decide +kernel
theorem part116069 : scan (.fork 59 deck) 1 7 5 f116069 4 18086 17807 = true := by decide +kernel
theorem part116070 : scan (.fork 59 deck) 1 7 5 f116070 4 19086 17808 = true := by decide +kernel
theorem part6108 : scan (.fork 59 deck) 1 7 6 f6108 3 1086 1779 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116052
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116054
  · apply takeCell
    · decide +kernel
    · exact part116055
  · apply takeCell
    · decide +kernel
    · exact part116056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116058
  · apply takeCell
    · decide +kernel
    · exact part116059
  · apply takeCell
    · decide +kernel
    · exact part116060
  · apply takeCell
    · decide +kernel
    · exact part116061
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116063
  · apply takeCell
    · decide +kernel
    · exact part116064
  · apply takeCell
    · decide +kernel
    · exact part116065
  · apply takeCell
    · decide +kernel
    · exact part116066
  · apply takeCell
    · decide +kernel
    · exact part116067
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116069
  · apply takeCell
    · decide +kernel
    · exact part116070

theorem part116074 : scan (.fork 59 deck) 1 7 5 f116074 4 4186 17803 = true := by decide +kernel
theorem part116083 : scan (.fork 59 deck) 1 7 5 f116083 4 13186 17812 = true := by decide +kernel
theorem part116089 : scan (.fork 59 deck) 1 7 5 f116089 4 19186 17818 = true := by decide +kernel
theorem part6109 : scan (.fork 59 deck) 1 7 6 f6109 3 1186 1780 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116074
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
    · exact part116083
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116089

theorem part116090 : scan (.fork 59 deck) 1 7 5 f116090 4 1286 17810 = true := by decide +kernel
theorem part116093 : scan (.fork 59 deck) 1 7 5 f116093 4 4286 17813 = true := by decide +kernel
theorem part116094 : scan (.fork 59 deck) 1 7 5 f116094 4 5286 17814 = true := by decide +kernel
theorem part116097 : scan (.fork 59 deck) 1 7 5 f116097 4 8286 17817 = true := by decide +kernel
theorem part116098 : scan (.fork 59 deck) 1 7 5 f116098 4 9286 17818 = true := by decide +kernel
theorem part116099 : scan (.fork 59 deck) 1 7 5 f116099 4 10286 17819 = true := by decide +kernel
theorem part6110 : scan (.fork 59 deck) 1 7 6 f6110 3 1286 1781 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116090
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116093
  · apply takeCell
    · decide +kernel
    · exact part116094
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116097
  · apply takeCell
    · decide +kernel
    · exact part116098
  · apply takeCell
    · decide +kernel
    · exact part116099
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116139 : scan (.fork 59 deck) 1 7 5 f116139 4 12486 17841 = true := by decide +kernel
theorem part116140 : scan (.fork 59 deck) 1 7 5 f116140 4 13486 17842 = true := by decide +kernel
theorem part2206681 : scan (.fork 59 deck) 1 7 4 f2206681 5 34486 178432 = true := by decide +kernel
theorem part2206688 : scan (.fork 59 deck) 1 7 4 f2206688 5 104486 178439 = true := by decide +kernel
theorem part2206692 : scan (.fork 59 deck) 1 7 4 f2206692 5 144486 178443 = true := by decide +kernel
theorem part2206693 : scan (.fork 59 deck) 1 7 4 f2206693 5 154486 178444 = true := by decide +kernel
theorem part2206696 : scan (.fork 59 deck) 1 7 4 f2206696 5 184486 178447 = true := by decide +kernel
theorem part2206697 : scan (.fork 59 deck) 1 7 4 f2206697 5 194486 178448 = true := by decide +kernel
theorem part116141 : scan (.fork 59 deck) 1 7 5 f116141 4 14486 17843 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2206681
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2206688
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2206692
  · apply takeCell
    · decide +kernel
    · exact part2206693
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2206696
  · apply takeCell
    · decide +kernel
    · exact part2206697

theorem part116142 : scan (.fork 59 deck) 1 7 5 f116142 4 15486 17844 = true := by decide +kernel
theorem part116143 : scan (.fork 59 deck) 1 7 5 f116143 4 16486 17845 = true := by decide +kernel
theorem part116144 : scan (.fork 59 deck) 1 7 5 f116144 4 17486 17846 = true := by decide +kernel
theorem part116145 : scan (.fork 59 deck) 1 7 5 f116145 4 18486 17847 = true := by decide +kernel
theorem part116146 : scan (.fork 59 deck) 1 7 5 f116146 4 19486 17848 = true := by decide +kernel
theorem part6112 : scan (.fork 59 deck) 1 7 6 f6112 3 1486 1783 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part116139
  · apply takeCell
    · decide +kernel
    · exact part116140
  · apply takeCell
    · decide +kernel
    · exact part116141
  · apply takeCell
    · decide +kernel
    · exact part116142
  · apply takeCell
    · decide +kernel
    · exact part116143
  · apply takeCell
    · decide +kernel
    · exact part116144
  · apply takeCell
    · decide +kernel
    · exact part116145
  · apply takeCell
    · decide +kernel
    · exact part116146

theorem part116156 : scan (.fork 59 deck) 1 7 5 f116156 4 10586 17849 = true := by decide +kernel
theorem part116157 : scan (.fork 59 deck) 1 7 5 f116157 4 11586 17850 = true := by decide +kernel
theorem part116158 : scan (.fork 59 deck) 1 7 5 f116158 4 12586 17851 = true := by decide +kernel
theorem part116159 : scan (.fork 59 deck) 1 7 5 f116159 4 13586 17852 = true := by decide +kernel
theorem part6113 : scan (.fork 59 deck) 1 7 6 f6113 3 1586 1784 = true := by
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
    · exact part116156
  · apply takeCell
    · decide +kernel
    · exact part116157
  · apply takeCell
    · decide +kernel
    · exact part116158
  · apply takeCell
    · decide +kernel
    · exact part116159
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116166 : scan (.fork 59 deck) 1 7 5 f116166 4 1686 17850 = true := by decide +kernel
theorem part116167 : scan (.fork 59 deck) 1 7 5 f116167 4 2686 17851 = true := by decide +kernel
theorem part116168 : scan (.fork 59 deck) 1 7 5 f116168 4 3686 17852 = true := by decide +kernel
theorem part116169 : scan (.fork 59 deck) 1 7 5 f116169 4 4686 17853 = true := by decide +kernel
theorem part116170 : scan (.fork 59 deck) 1 7 5 f116170 4 5686 17854 = true := by decide +kernel
theorem part116171 : scan (.fork 59 deck) 1 7 5 f116171 4 6686 17855 = true := by decide +kernel
theorem part116172 : scan (.fork 59 deck) 1 7 5 f116172 4 7686 17856 = true := by decide +kernel
theorem part116173 : scan (.fork 59 deck) 1 7 5 f116173 4 8686 17857 = true := by decide +kernel
theorem part116174 : scan (.fork 59 deck) 1 7 5 f116174 4 9686 17858 = true := by decide +kernel
theorem part116175 : scan (.fork 59 deck) 1 7 5 f116175 4 10686 17859 = true := by decide +kernel
theorem part116176 : scan (.fork 59 deck) 1 7 5 f116176 4 11686 17860 = true := by decide +kernel
theorem part116177 : scan (.fork 59 deck) 1 7 5 f116177 4 12686 17861 = true := by decide +kernel
theorem part116178 : scan (.fork 59 deck) 1 7 5 f116178 4 13686 17862 = true := by decide +kernel
theorem part116179 : scan (.fork 59 deck) 1 7 5 f116179 4 14686 17863 = true := by decide +kernel
theorem part116180 : scan (.fork 59 deck) 1 7 5 f116180 4 15686 17864 = true := by decide +kernel
theorem part116181 : scan (.fork 59 deck) 1 7 5 f116181 4 16686 17865 = true := by decide +kernel
theorem part6114 : scan (.fork 59 deck) 1 7 6 f6114 3 1686 1785 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116166
  · apply takeCell
    · decide +kernel
    · exact part116167
  · apply takeCell
    · decide +kernel
    · exact part116168
  · apply takeCell
    · decide +kernel
    · exact part116169
  · apply takeCell
    · decide +kernel
    · exact part116170
  · apply takeCell
    · decide +kernel
    · exact part116171
  · apply takeCell
    · decide +kernel
    · exact part116172
  · apply takeCell
    · decide +kernel
    · exact part116173
  · apply takeCell
    · decide +kernel
    · exact part116174
  · apply takeCell
    · decide +kernel
    · exact part116175
  · apply takeCell
    · decide +kernel
    · exact part116176
  · apply takeCell
    · decide +kernel
    · exact part116177
  · apply takeCell
    · decide +kernel
    · exact part116178
  · apply takeCell
    · decide +kernel
    · exact part116179
  · apply takeCell
    · decide +kernel
    · exact part116180
  · apply takeCell
    · decide +kernel
    · exact part116181
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116187 : scan (.fork 59 deck) 1 7 5 f116187 4 3786 17862 = true := by decide +kernel
theorem part116189 : scan (.fork 59 deck) 1 7 5 f116189 4 5786 17864 = true := by decide +kernel
theorem part116190 : scan (.fork 59 deck) 1 7 5 f116190 4 6786 17865 = true := by decide +kernel
theorem part116191 : scan (.fork 59 deck) 1 7 5 f116191 4 7786 17866 = true := by decide +kernel
theorem part116192 : scan (.fork 59 deck) 1 7 5 f116192 4 8786 17867 = true := by decide +kernel
theorem part116198 : scan (.fork 59 deck) 1 7 5 f116198 4 14786 17873 = true := by decide +kernel
theorem part6115 : scan (.fork 59 deck) 1 7 6 f6115 3 1786 1786 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116187
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116189
  · apply takeCell
    · decide +kernel
    · exact part116190
  · apply takeCell
    · decide +kernel
    · exact part116191
  · apply takeCell
    · decide +kernel
    · exact part116192
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116198
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116205 : scan (.fork 59 deck) 1 7 5 f116205 4 2886 17871 = true := by decide +kernel
theorem part116206 : scan (.fork 59 deck) 1 7 5 f116206 4 3886 17872 = true := by decide +kernel
theorem part116207 : scan (.fork 59 deck) 1 7 5 f116207 4 4886 17873 = true := by decide +kernel
theorem part116210 : scan (.fork 59 deck) 1 7 5 f116210 4 7886 17876 = true := by decide +kernel
theorem part116219 : scan (.fork 59 deck) 1 7 5 f116219 4 16886 17885 = true := by decide +kernel
theorem part116220 : scan (.fork 59 deck) 1 7 5 f116220 4 17886 17886 = true := by decide +kernel
theorem part2208200 : scan (.fork 59 deck) 1 7 4 f2208200 5 28886 178871 = true := by decide +kernel
theorem part2208204 : scan (.fork 59 deck) 1 7 4 f2208204 5 68886 178875 = true := by decide +kernel
theorem part2208205 : scan (.fork 59 deck) 1 7 4 f2208205 5 78886 178876 = true := by decide +kernel
theorem part2208209 : scan (.fork 59 deck) 1 7 4 f2208209 5 118886 178880 = true := by decide +kernel
theorem part2208217 : scan (.fork 59 deck) 1 7 4 f2208217 5 198886 178888 = true := by decide +kernel
theorem part116221 : scan (.fork 59 deck) 1 7 5 f116221 4 18886 17887 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2208200
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2208204
  · apply takeCell
    · decide +kernel
    · exact part2208205
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2208209
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2208217

theorem part116222 : scan (.fork 59 deck) 1 7 5 f116222 4 19886 17888 = true := by decide +kernel
theorem part6116 : scan (.fork 59 deck) 1 7 6 f6116 3 1886 1787 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116205
  · apply takeCell
    · decide +kernel
    · exact part116206
  · apply takeCell
    · decide +kernel
    · exact part116207
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116210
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
    · exact part116219
  · apply takeCell
    · decide +kernel
    · exact part116220
  · apply takeCell
    · decide +kernel
    · exact part116221
  · apply takeCell
    · decide +kernel
    · exact part116222

theorem part321 : scan (.fork 59 deck) 1 7 7 f321 2 186 177 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6099
  · apply takeCell
    · decide +kernel
    · exact part6100
  · apply takeCell
    · decide +kernel
    · exact part6101
  · apply takeCell
    · decide +kernel
    · exact part6102
  · apply takeCell
    · decide +kernel
    · exact part6103
  · apply takeCell
    · decide +kernel
    · exact part6104
  · apply takeCell
    · decide +kernel
    · exact part6105
  · apply takeCell
    · decide +kernel
    · exact part6106
  · apply takeCell
    · decide +kernel
    · exact part6107
  · apply takeCell
    · decide +kernel
    · exact part6108
  · apply takeCell
    · decide +kernel
    · exact part6109
  · apply takeCell
    · decide +kernel
    · exact part6110
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6112
  · apply takeCell
    · decide +kernel
    · exact part6113
  · apply takeCell
    · decide +kernel
    · exact part6114
  · apply takeCell
    · decide +kernel
    · exact part6115
  · apply takeCell
    · decide +kernel
    · exact part6116
  · decide +kernel

theorem part116244 : scan (.fork 59 deck) 1 7 5 f116244 4 2196 17802 = true := by decide +kernel
theorem part116247 : scan (.fork 59 deck) 1 7 5 f116247 4 5196 17805 = true := by decide +kernel
theorem part116248 : scan (.fork 59 deck) 1 7 5 f116248 4 6196 17806 = true := by decide +kernel
theorem part116249 : scan (.fork 59 deck) 1 7 5 f116249 4 7196 17807 = true := by decide +kernel
theorem part116250 : scan (.fork 59 deck) 1 7 5 f116250 4 8196 17808 = true := by decide +kernel
theorem part116252 : scan (.fork 59 deck) 1 7 5 f116252 4 10196 17810 = true := by decide +kernel
theorem part116253 : scan (.fork 59 deck) 1 7 5 f116253 4 11196 17811 = true := by decide +kernel
theorem part116254 : scan (.fork 59 deck) 1 7 5 f116254 4 12196 17812 = true := by decide +kernel
theorem part116255 : scan (.fork 59 deck) 1 7 5 f116255 4 13196 17813 = true := by decide +kernel
theorem part116256 : scan (.fork 59 deck) 1 7 5 f116256 4 14196 17814 = true := by decide +kernel
theorem part116257 : scan (.fork 59 deck) 1 7 5 f116257 4 15196 17815 = true := by decide +kernel
theorem part116258 : scan (.fork 59 deck) 1 7 5 f116258 4 16196 17816 = true := by decide +kernel
theorem part116259 : scan (.fork 59 deck) 1 7 5 f116259 4 17196 17817 = true := by decide +kernel
theorem part116260 : scan (.fork 59 deck) 1 7 5 f116260 4 18196 17818 = true := by decide +kernel
theorem part6118 : scan (.fork 59 deck) 1 7 6 f6118 3 196 1780 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116244
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116247
  · apply takeCell
    · decide +kernel
    · exact part116248
  · apply takeCell
    · decide +kernel
    · exact part116249
  · apply takeCell
    · decide +kernel
    · exact part116250
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116252
  · apply takeCell
    · decide +kernel
    · exact part116253
  · apply takeCell
    · decide +kernel
    · exact part116254
  · apply takeCell
    · decide +kernel
    · exact part116255
  · apply takeCell
    · decide +kernel
    · exact part116256
  · apply takeCell
    · decide +kernel
    · exact part116257
  · apply takeCell
    · decide +kernel
    · exact part116258
  · apply takeCell
    · decide +kernel
    · exact part116259
  · apply takeCell
    · decide +kernel
    · exact part116260

theorem part116266 : scan (.fork 59 deck) 1 7 5 f116266 4 5296 17815 = true := by decide +kernel
theorem part116268 : scan (.fork 59 deck) 1 7 5 f116268 4 7296 17817 = true := by decide +kernel
theorem part116269 : scan (.fork 59 deck) 1 7 5 f116269 4 8296 17818 = true := by decide +kernel
theorem part116270 : scan (.fork 59 deck) 1 7 5 f116270 4 9296 17819 = true := by decide +kernel
theorem part116272 : scan (.fork 59 deck) 1 7 5 f116272 4 11296 17821 = true := by decide +kernel
theorem part116275 : scan (.fork 59 deck) 1 7 5 f116275 4 14296 17824 = true := by decide +kernel
theorem part116277 : scan (.fork 59 deck) 1 7 5 f116277 4 16296 17826 = true := by decide +kernel
theorem part116278 : scan (.fork 59 deck) 1 7 5 f116278 4 17296 17827 = true := by decide +kernel
theorem part6119 : scan (.fork 59 deck) 1 7 6 f6119 3 296 1781 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116266
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116268
  · apply takeCell
    · decide +kernel
    · exact part116269
  · apply takeCell
    · decide +kernel
    · exact part116270
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116272
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116275
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116277
  · apply takeCell
    · decide +kernel
    · exact part116278
  · decide +kernel

theorem part116280 : scan (.fork 59 deck) 1 7 5 f116280 4 396 17820 = true := by decide +kernel
theorem part116282 : scan (.fork 59 deck) 1 7 5 f116282 4 2396 17822 = true := by decide +kernel
theorem part116284 : scan (.fork 59 deck) 1 7 5 f116284 4 4396 17824 = true := by decide +kernel
theorem part116286 : scan (.fork 59 deck) 1 7 5 f116286 4 6396 17826 = true := by decide +kernel
theorem part116287 : scan (.fork 59 deck) 1 7 5 f116287 4 7396 17827 = true := by decide +kernel
theorem part116290 : scan (.fork 59 deck) 1 7 5 f116290 4 10396 17830 = true := by decide +kernel
theorem part116292 : scan (.fork 59 deck) 1 7 5 f116292 4 12396 17832 = true := by decide +kernel
theorem part116294 : scan (.fork 59 deck) 1 7 5 f116294 4 14396 17834 = true := by decide +kernel
theorem part116296 : scan (.fork 59 deck) 1 7 5 f116296 4 16396 17836 = true := by decide +kernel
theorem part116297 : scan (.fork 59 deck) 1 7 5 f116297 4 17396 17837 = true := by decide +kernel
theorem part6120 : scan (.fork 59 deck) 1 7 6 f6120 3 396 1782 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116284
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116286
  · apply takeCell
    · decide +kernel
    · exact part116287
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116290
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116292
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116294
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116296
  · apply takeCell
    · decide +kernel
    · exact part116297
  · decide +kernel

theorem part6121 : scan (.fork 59 deck) 1 7 6 f6121 3 496 1783 = true := by decide +kernel
theorem part116319 : scan (.fork 59 deck) 1 7 5 f116319 4 1596 17841 = true := by decide +kernel
theorem part116320 : scan (.fork 59 deck) 1 7 5 f116320 4 2596 17842 = true := by decide +kernel
theorem part116322 : scan (.fork 59 deck) 1 7 5 f116322 4 4596 17844 = true := by decide +kernel
theorem part116324 : scan (.fork 59 deck) 1 7 5 f116324 4 6596 17846 = true := by decide +kernel
theorem part116326 : scan (.fork 59 deck) 1 7 5 f116326 4 8596 17848 = true := by decide +kernel
theorem part116328 : scan (.fork 59 deck) 1 7 5 f116328 4 10596 17850 = true := by decide +kernel
theorem part116329 : scan (.fork 59 deck) 1 7 5 f116329 4 11596 17851 = true := by decide +kernel
theorem part116330 : scan (.fork 59 deck) 1 7 5 f116330 4 12596 17852 = true := by decide +kernel
theorem part116331 : scan (.fork 59 deck) 1 7 5 f116331 4 13596 17853 = true := by decide +kernel
theorem part116332 : scan (.fork 59 deck) 1 7 5 f116332 4 14596 17854 = true := by decide +kernel
theorem part116333 : scan (.fork 59 deck) 1 7 5 f116333 4 15596 17855 = true := by decide +kernel
theorem part116336 : scan (.fork 59 deck) 1 7 5 f116336 4 18596 17858 = true := by decide +kernel
theorem part6122 : scan (.fork 59 deck) 1 7 6 f6122 3 596 1784 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116319
  · apply takeCell
    · decide +kernel
    · exact part116320
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116322
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116324
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116326
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116328
  · apply takeCell
    · decide +kernel
    · exact part116329
  · apply takeCell
    · decide +kernel
    · exact part116330
  · apply takeCell
    · decide +kernel
    · exact part116331
  · apply takeCell
    · decide +kernel
    · exact part116332
  · apply takeCell
    · decide +kernel
    · exact part116333
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116336

theorem part6123 : scan (.fork 59 deck) 1 7 6 f6123 3 696 1785 = true := by decide +kernel
theorem part116360 : scan (.fork 59 deck) 1 7 5 f116360 4 4796 17864 = true := by decide +kernel
theorem part116362 : scan (.fork 59 deck) 1 7 5 f116362 4 6796 17866 = true := by decide +kernel
theorem part116363 : scan (.fork 59 deck) 1 7 5 f116363 4 7796 17867 = true := by decide +kernel
theorem part116364 : scan (.fork 59 deck) 1 7 5 f116364 4 8796 17868 = true := by decide +kernel
theorem part116366 : scan (.fork 59 deck) 1 7 5 f116366 4 10796 17870 = true := by decide +kernel
theorem part116368 : scan (.fork 59 deck) 1 7 5 f116368 4 12796 17872 = true := by decide +kernel
theorem part116370 : scan (.fork 59 deck) 1 7 5 f116370 4 14796 17874 = true := by decide +kernel
theorem part116371 : scan (.fork 59 deck) 1 7 5 f116371 4 15796 17875 = true := by decide +kernel
theorem part116372 : scan (.fork 59 deck) 1 7 5 f116372 4 16796 17876 = true := by decide +kernel
theorem part116373 : scan (.fork 59 deck) 1 7 5 f116373 4 17796 17877 = true := by decide +kernel
theorem part116374 : scan (.fork 59 deck) 1 7 5 f116374 4 18796 17878 = true := by decide +kernel
theorem part6124 : scan (.fork 59 deck) 1 7 6 f6124 3 796 1786 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116360
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116362
  · apply takeCell
    · decide +kernel
    · exact part116363
  · apply takeCell
    · decide +kernel
    · exact part116364
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116366
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116368
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116370
  · apply takeCell
    · decide +kernel
    · exact part116371
  · apply takeCell
    · decide +kernel
    · exact part116372
  · apply takeCell
    · decide +kernel
    · exact part116373
  · apply takeCell
    · decide +kernel
    · exact part116374

theorem part116377 : scan (.fork 59 deck) 1 7 5 f116377 4 2896 17872 = true := by decide +kernel
theorem part116378 : scan (.fork 59 deck) 1 7 5 f116378 4 3896 17873 = true := by decide +kernel
theorem part116379 : scan (.fork 59 deck) 1 7 5 f116379 4 4896 17874 = true := by decide +kernel
theorem part116384 : scan (.fork 59 deck) 1 7 5 f116384 4 9896 17879 = true := by decide +kernel
theorem part6125 : scan (.fork 59 deck) 1 7 6 f6125 3 896 1787 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116377
  · apply takeCell
    · decide +kernel
    · exact part116378
  · apply takeCell
    · decide +kernel
    · exact part116379
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116384
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116402 : scan (.fork 59 deck) 1 7 5 f116402 4 8996 17888 = true := by decide +kernel
theorem part116404 : scan (.fork 59 deck) 1 7 5 f116404 4 10996 17890 = true := by decide +kernel
theorem part116406 : scan (.fork 59 deck) 1 7 5 f116406 4 12996 17892 = true := by decide +kernel
theorem part116408 : scan (.fork 59 deck) 1 7 5 f116408 4 14996 17894 = true := by decide +kernel
theorem part116410 : scan (.fork 59 deck) 1 7 5 f116410 4 16996 17896 = true := by decide +kernel
theorem part116412 : scan (.fork 59 deck) 1 7 5 f116412 4 18996 17898 = true := by decide +kernel
theorem part6126 : scan (.fork 59 deck) 1 7 6 f6126 3 996 1788 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part116402
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116406
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116408
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116410
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116412

theorem part6127 : scan (.fork 59 deck) 1 7 6 f6127 3 1096 1789 = true := by decide +kernel
theorem part116439 : scan (.fork 59 deck) 1 7 5 f116439 4 8196 17907 = true := by decide +kernel
theorem part116440 : scan (.fork 59 deck) 1 7 5 f116440 4 9196 17908 = true := by decide +kernel
theorem part116442 : scan (.fork 59 deck) 1 7 5 f116442 4 11196 17910 = true := by decide +kernel
theorem part116444 : scan (.fork 59 deck) 1 7 5 f116444 4 13196 17912 = true := by decide +kernel
theorem part116446 : scan (.fork 59 deck) 1 7 5 f116446 4 15196 17914 = true := by decide +kernel
theorem part116448 : scan (.fork 59 deck) 1 7 5 f116448 4 17196 17916 = true := by decide +kernel
theorem part116449 : scan (.fork 59 deck) 1 7 5 f116449 4 18196 17917 = true := by decide +kernel
theorem part116450 : scan (.fork 59 deck) 1 7 5 f116450 4 19196 17918 = true := by decide +kernel
theorem part6128 : scan (.fork 59 deck) 1 7 6 f6128 3 1196 1790 = true := by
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
    · exact part116439
  · apply takeCell
    · decide +kernel
    · exact part116440
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116442
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116444
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116446
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116448
  · apply takeCell
    · decide +kernel
    · exact part116449
  · apply takeCell
    · decide +kernel
    · exact part116450

theorem part6129 : scan (.fork 59 deck) 1 7 6 f6129 3 1296 1791 = true := by decide +kernel
theorem part116474 : scan (.fork 59 deck) 1 7 5 f116474 4 5396 17924 = true := by decide +kernel
theorem part116476 : scan (.fork 59 deck) 1 7 5 f116476 4 7396 17926 = true := by decide +kernel
theorem part116480 : scan (.fork 59 deck) 1 7 5 f116480 4 11396 17930 = true := by decide +kernel
theorem part116482 : scan (.fork 59 deck) 1 7 5 f116482 4 13396 17932 = true := by decide +kernel
theorem part116484 : scan (.fork 59 deck) 1 7 5 f116484 4 15396 17934 = true := by decide +kernel
theorem part116485 : scan (.fork 59 deck) 1 7 5 f116485 4 16396 17935 = true := by decide +kernel
theorem part116486 : scan (.fork 59 deck) 1 7 5 f116486 4 17396 17936 = true := by decide +kernel
theorem part116488 : scan (.fork 59 deck) 1 7 5 f116488 4 19396 17938 = true := by decide +kernel
theorem part6130 : scan (.fork 59 deck) 1 7 6 f6130 3 1396 1792 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116474
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116476
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116480
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116482
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116484
  · apply takeCell
    · decide +kernel
    · exact part116485
  · apply takeCell
    · decide +kernel
    · exact part116486
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116488

theorem part116489 : scan (.fork 59 deck) 1 7 5 f116489 4 1496 17930 = true := by decide +kernel
theorem part116490 : scan (.fork 59 deck) 1 7 5 f116490 4 2496 17931 = true := by decide +kernel
theorem part116491 : scan (.fork 59 deck) 1 7 5 f116491 4 3496 17932 = true := by decide +kernel
theorem part116492 : scan (.fork 59 deck) 1 7 5 f116492 4 4496 17933 = true := by decide +kernel
theorem part116493 : scan (.fork 59 deck) 1 7 5 f116493 4 5496 17934 = true := by decide +kernel
theorem part116494 : scan (.fork 59 deck) 1 7 5 f116494 4 6496 17935 = true := by decide +kernel
theorem part116495 : scan (.fork 59 deck) 1 7 5 f116495 4 7496 17936 = true := by decide +kernel
theorem part116497 : scan (.fork 59 deck) 1 7 5 f116497 4 9496 17938 = true := by decide +kernel
theorem part116498 : scan (.fork 59 deck) 1 7 5 f116498 4 10496 17939 = true := by decide +kernel
theorem part116500 : scan (.fork 59 deck) 1 7 5 f116500 4 12496 17941 = true := by decide +kernel
theorem part116501 : scan (.fork 59 deck) 1 7 5 f116501 4 13496 17942 = true := by decide +kernel
theorem part116506 : scan (.fork 59 deck) 1 7 5 f116506 4 18496 17947 = true := by decide +kernel
theorem part6131 : scan (.fork 59 deck) 1 7 6 f6131 3 1496 1793 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116489
  · apply takeCell
    · decide +kernel
    · exact part116490
  · apply takeCell
    · decide +kernel
    · exact part116491
  · apply takeCell
    · decide +kernel
    · exact part116492
  · apply takeCell
    · decide +kernel
    · exact part116493
  · apply takeCell
    · decide +kernel
    · exact part116494
  · apply takeCell
    · decide +kernel
    · exact part116495
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116497
  · apply takeCell
    · decide +kernel
    · exact part116498
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116500
  · apply takeCell
    · decide +kernel
    · exact part116501
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116506
  · decide +kernel

theorem part116508 : scan (.fork 59 deck) 1 7 5 f116508 4 1596 17940 = true := by decide +kernel
theorem part116509 : scan (.fork 59 deck) 1 7 5 f116509 4 2596 17941 = true := by decide +kernel
theorem part116510 : scan (.fork 59 deck) 1 7 5 f116510 4 3596 17942 = true := by decide +kernel
theorem part116512 : scan (.fork 59 deck) 1 7 5 f116512 4 5596 17944 = true := by decide +kernel
theorem part116514 : scan (.fork 59 deck) 1 7 5 f116514 4 7596 17946 = true := by decide +kernel
theorem part116516 : scan (.fork 59 deck) 1 7 5 f116516 4 9596 17948 = true := by decide +kernel
theorem part116518 : scan (.fork 59 deck) 1 7 5 f116518 4 11596 17950 = true := by decide +kernel
theorem part116519 : scan (.fork 59 deck) 1 7 5 f116519 4 12596 17951 = true := by decide +kernel
theorem part116520 : scan (.fork 59 deck) 1 7 5 f116520 4 13596 17952 = true := by decide +kernel
theorem part116522 : scan (.fork 59 deck) 1 7 5 f116522 4 15596 17954 = true := by decide +kernel
theorem part116523 : scan (.fork 59 deck) 1 7 5 f116523 4 16596 17955 = true := by decide +kernel
theorem part116524 : scan (.fork 59 deck) 1 7 5 f116524 4 17596 17956 = true := by decide +kernel
theorem part116525 : scan (.fork 59 deck) 1 7 5 f116525 4 18596 17957 = true := by decide +kernel
theorem part6132 : scan (.fork 59 deck) 1 7 6 f6132 3 1596 1794 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116508
  · apply takeCell
    · decide +kernel
    · exact part116509
  · apply takeCell
    · decide +kernel
    · exact part116510
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116512
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116514
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116516
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116518
  · apply takeCell
    · decide +kernel
    · exact part116519
  · apply takeCell
    · decide +kernel
    · exact part116520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116522
  · apply takeCell
    · decide +kernel
    · exact part116523
  · apply takeCell
    · decide +kernel
    · exact part116524
  · apply takeCell
    · decide +kernel
    · exact part116525
  · decide +kernel

theorem part116527 : scan (.fork 59 deck) 1 7 5 f116527 4 1696 17950 = true := by decide +kernel
theorem part116530 : scan (.fork 59 deck) 1 7 5 f116530 4 4696 17953 = true := by decide +kernel
theorem part116536 : scan (.fork 59 deck) 1 7 5 f116536 4 10696 17959 = true := by decide +kernel
theorem part116538 : scan (.fork 59 deck) 1 7 5 f116538 4 12696 17961 = true := by decide +kernel
theorem part116539 : scan (.fork 59 deck) 1 7 5 f116539 4 13696 17962 = true := by decide +kernel
theorem part6133 : scan (.fork 59 deck) 1 7 6 f6133 3 1696 1795 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116527
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116530
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116536
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116538
  · apply takeCell
    · decide +kernel
    · exact part116539
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116557 : scan (.fork 59 deck) 1 7 5 f116557 4 12796 17971 = true := by decide +kernel
theorem part116558 : scan (.fork 59 deck) 1 7 5 f116558 4 13796 17972 = true := by decide +kernel
theorem part116559 : scan (.fork 59 deck) 1 7 5 f116559 4 14796 17973 = true := by decide +kernel
theorem part116560 : scan (.fork 59 deck) 1 7 5 f116560 4 15796 17974 = true := by decide +kernel
theorem part116562 : scan (.fork 59 deck) 1 7 5 f116562 4 17796 17976 = true := by decide +kernel
theorem part116564 : scan (.fork 59 deck) 1 7 5 f116564 4 19796 17978 = true := by decide +kernel
theorem part6134 : scan (.fork 59 deck) 1 7 6 f6134 3 1796 1796 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part116557
  · apply takeCell
    · decide +kernel
    · exact part116558
  · apply takeCell
    · decide +kernel
    · exact part116559
  · apply takeCell
    · decide +kernel
    · exact part116560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116564

theorem part116565 : scan (.fork 59 deck) 1 7 5 f116565 4 1896 17970 = true := by decide +kernel
theorem part116566 : scan (.fork 59 deck) 1 7 5 f116566 4 2896 17971 = true := by decide +kernel
theorem part116574 : scan (.fork 59 deck) 1 7 5 f116574 4 10896 17979 = true := by decide +kernel
theorem part116578 : scan (.fork 59 deck) 1 7 5 f116578 4 14896 17983 = true := by decide +kernel
theorem part116579 : scan (.fork 59 deck) 1 7 5 f116579 4 15896 17984 = true := by decide +kernel
theorem part6135 : scan (.fork 59 deck) 1 7 6 f6135 3 1896 1797 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116565
  · apply takeCell
    · decide +kernel
    · exact part116566
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116574
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116578
  · apply takeCell
    · decide +kernel
    · exact part116579
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116584 : scan (.fork 59 deck) 1 7 5 f116584 4 1996 17980 = true := by decide +kernel
theorem part116586 : scan (.fork 59 deck) 1 7 5 f116586 4 3996 17982 = true := by decide +kernel
theorem part116594 : scan (.fork 59 deck) 1 7 5 f116594 4 11996 17990 = true := by decide +kernel
theorem part116597 : scan (.fork 59 deck) 1 7 5 f116597 4 14996 17993 = true := by decide +kernel
theorem part116598 : scan (.fork 59 deck) 1 7 5 f116598 4 15996 17994 = true := by decide +kernel
theorem part116600 : scan (.fork 59 deck) 1 7 5 f116600 4 17996 17996 = true := by decide +kernel
theorem part116601 : scan (.fork 59 deck) 1 7 5 f116601 4 18996 17997 = true := by decide +kernel
theorem part6136 : scan (.fork 59 deck) 1 7 6 f6136 3 1996 1798 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116584
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116586
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116594
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116597
  · apply takeCell
    · decide +kernel
    · exact part116598
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116600
  · apply takeCell
    · decide +kernel
    · exact part116601
  · decide +kernel

theorem part322 : scan (.fork 59 deck) 1 7 7 f322 2 196 178 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6118
  · apply takeCell
    · decide +kernel
    · exact part6119
  · apply takeCell
    · decide +kernel
    · exact part6120
  · apply takeCell
    · decide +kernel
    · exact part6121
  · apply takeCell
    · decide +kernel
    · exact part6122
  · apply takeCell
    · decide +kernel
    · exact part6123
  · apply takeCell
    · decide +kernel
    · exact part6124
  · apply takeCell
    · decide +kernel
    · exact part6125
  · apply takeCell
    · decide +kernel
    · exact part6126
  · apply takeCell
    · decide +kernel
    · exact part6127
  · apply takeCell
    · decide +kernel
    · exact part6128
  · apply takeCell
    · decide +kernel
    · exact part6129
  · apply takeCell
    · decide +kernel
    · exact part6130
  · apply takeCell
    · decide +kernel
    · exact part6131
  · apply takeCell
    · decide +kernel
    · exact part6132
  · apply takeCell
    · decide +kernel
    · exact part6133
  · apply takeCell
    · decide +kernel
    · exact part6134
  · apply takeCell
    · decide +kernel
    · exact part6135
  · apply takeCell
    · decide +kernel
    · exact part6136

theorem part16 : scan (.fork 59 deck) 1 7 8 f16 1 16 16 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part304
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part312
  · apply takeCell
    · decide +kernel
    · exact part313
  · apply takeCell
    · decide +kernel
    · exact part314
  · apply takeCell
    · decide +kernel
    · exact part315
  · apply takeCell
    · decide +kernel
    · exact part316
  · apply takeCell
    · decide +kernel
    · exact part317
  · apply takeCell
    · decide +kernel
    · exact part318
  · apply takeCell
    · decide +kernel
    · exact part319
  · apply takeCell
    · decide +kernel
    · exact part320
  · apply takeCell
    · decide +kernel
    · exact part321
  · apply takeCell
    · decide +kernel
    · exact part322

end FourPhase.Prefix.Numeric.CardsSeven
