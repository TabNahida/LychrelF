import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part1820 : scan (.fork 59 deck) 1 7 6 f1820 3 1505 515 = true := by decide +kernel
theorem part1821 : scan (.fork 59 deck) 1 7 6 f1821 3 1605 516 = true := by decide +kernel
theorem part34627 : scan (.fork 59 deck) 1 7 5 f34627 4 10705 5179 = true := by decide +kernel
theorem part34630 : scan (.fork 59 deck) 1 7 5 f34630 4 13705 5182 = true := by decide +kernel
theorem part34631 : scan (.fork 59 deck) 1 7 5 f34631 4 14705 5183 = true := by decide +kernel
theorem part34632 : scan (.fork 59 deck) 1 7 5 f34632 4 15705 5184 = true := by decide +kernel
theorem part34634 : scan (.fork 59 deck) 1 7 5 f34634 4 17705 5186 = true := by decide +kernel
theorem part34635 : scan (.fork 59 deck) 1 7 5 f34635 4 18705 5187 = true := by decide +kernel
theorem part1822 : scan (.fork 59 deck) 1 7 6 f1822 3 1705 517 = true := by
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
    · exact part34627
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34630
  · apply takeCell
    · decide +kernel
    · exact part34631
  · apply takeCell
    · decide +kernel
    · exact part34632
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34634
  · apply takeCell
    · decide +kernel
    · exact part34635
  · decide +kernel

theorem part34638 : scan (.fork 59 deck) 1 7 5 f34638 4 2805 5181 = true := by decide +kernel
theorem part34639 : scan (.fork 59 deck) 1 7 5 f34639 4 3805 5182 = true := by decide +kernel
theorem part34642 : scan (.fork 59 deck) 1 7 5 f34642 4 6805 5185 = true := by decide +kernel
theorem part34646 : scan (.fork 59 deck) 1 7 5 f34646 4 10805 5189 = true := by decide +kernel
theorem part1823 : scan (.fork 59 deck) 1 7 6 f1823 3 1805 518 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34638
  · apply takeCell
    · decide +kernel
    · exact part34639
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34642
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34646
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part95 : scan (.fork 59 deck) 1 7 7 f95 2 5 50 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part1820
  · apply takeCell
    · decide +kernel
    · exact part1821
  · apply takeCell
    · decide +kernel
    · exact part1822
  · apply takeCell
    · decide +kernel
    · exact part1823

theorem part1824 : scan (.fork 59 deck) 1 7 6 f1824 3 15 510 = true := by decide +kernel
theorem part34678 : scan (.fork 59 deck) 1 7 5 f34678 4 3115 5113 = true := by decide +kernel
theorem part34679 : scan (.fork 59 deck) 1 7 5 f34679 4 4115 5114 = true := by decide +kernel
theorem part34680 : scan (.fork 59 deck) 1 7 5 f34680 4 5115 5115 = true := by decide +kernel
theorem part34681 : scan (.fork 59 deck) 1 7 5 f34681 4 6115 5116 = true := by decide +kernel
theorem part34684 : scan (.fork 59 deck) 1 7 5 f34684 4 9115 5119 = true := by decide +kernel
theorem part34685 : scan (.fork 59 deck) 1 7 5 f34685 4 10115 5120 = true := by decide +kernel
theorem part34688 : scan (.fork 59 deck) 1 7 5 f34688 4 13115 5123 = true := by decide +kernel
theorem part34689 : scan (.fork 59 deck) 1 7 5 f34689 4 14115 5124 = true := by decide +kernel
theorem part34692 : scan (.fork 59 deck) 1 7 5 f34692 4 17115 5127 = true := by decide +kernel
theorem part34693 : scan (.fork 59 deck) 1 7 5 f34693 4 18115 5128 = true := by decide +kernel
theorem part1825 : scan (.fork 59 deck) 1 7 6 f1825 3 115 511 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34678
  · apply takeCell
    · decide +kernel
    · exact part34679
  · apply takeCell
    · decide +kernel
    · exact part34680
  · apply takeCell
    · decide +kernel
    · exact part34681
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34684
  · apply takeCell
    · decide +kernel
    · exact part34685
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34688
  · apply takeCell
    · decide +kernel
    · exact part34689
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34692
  · apply takeCell
    · decide +kernel
    · exact part34693

theorem part34695 : scan (.fork 59 deck) 1 7 5 f34695 4 1215 5121 = true := by decide +kernel
theorem part659225 : scan (.fork 59 deck) 1 7 4 f659225 5 12215 51221 = true := by decide +kernel
theorem part659226 : scan (.fork 59 deck) 1 7 4 f659226 5 22215 51222 = true := by decide +kernel
theorem part659229 : scan (.fork 59 deck) 1 7 4 f659229 5 52215 51225 = true := by decide +kernel
theorem part659230 : scan (.fork 59 deck) 1 7 4 f659230 5 62215 51226 = true := by decide +kernel
theorem part659234 : scan (.fork 59 deck) 1 7 4 f659234 5 102215 51230 = true := by decide +kernel
theorem part659235 : scan (.fork 59 deck) 1 7 4 f659235 5 112215 51231 = true := by decide +kernel
theorem part34696 : scan (.fork 59 deck) 1 7 5 f34696 4 2215 5122 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part659225
  · apply takeCell
    · decide +kernel
    · exact part659226
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part659229
  · apply takeCell
    · decide +kernel
    · exact part659230
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part659234
  · apply takeCell
    · decide +kernel
    · exact part659235
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34697 : scan (.fork 59 deck) 1 7 5 f34697 4 3215 5123 = true := by decide +kernel
theorem part659301 : scan (.fork 59 deck) 1 7 4 f659301 5 16215 51261 = true := by decide +kernel
theorem part659302 : scan (.fork 59 deck) 1 7 4 f659302 5 26215 51262 = true := by decide +kernel
theorem part659305 : scan (.fork 59 deck) 1 7 4 f659305 5 56215 51265 = true := by decide +kernel
theorem part659306 : scan (.fork 59 deck) 1 7 4 f659306 5 66215 51266 = true := by decide +kernel
theorem part659310 : scan (.fork 59 deck) 1 7 4 f659310 5 106215 51270 = true := by decide +kernel
theorem part34700 : scan (.fork 59 deck) 1 7 5 f34700 4 6215 5126 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part659301
  · apply takeCell
    · decide +kernel
    · exact part659302
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part659305
  · apply takeCell
    · decide +kernel
    · exact part659306
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part659310
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34701 : scan (.fork 59 deck) 1 7 5 f34701 4 7215 5127 = true := by decide +kernel
theorem part659381 : scan (.fork 59 deck) 1 7 4 f659381 5 60215 51305 = true := by decide +kernel
theorem part659382 : scan (.fork 59 deck) 1 7 4 f659382 5 70215 51306 = true := by decide +kernel
theorem part659389 : scan (.fork 59 deck) 1 7 4 f659389 5 140215 51313 = true := by decide +kernel
theorem part34704 : scan (.fork 59 deck) 1 7 5 f34704 4 10215 5130 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part659381
  · apply takeCell
    · decide +kernel
    · exact part659382
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part659389
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34705 : scan (.fork 59 deck) 1 7 5 f34705 4 11215 5131 = true := by decide +kernel
theorem part34706 : scan (.fork 59 deck) 1 7 5 f34706 4 12215 5132 = true := by decide +kernel
theorem part34708 : scan (.fork 59 deck) 1 7 5 f34708 4 14215 5134 = true := by decide +kernel
theorem part34709 : scan (.fork 59 deck) 1 7 5 f34709 4 15215 5135 = true := by decide +kernel
theorem part34710 : scan (.fork 59 deck) 1 7 5 f34710 4 16215 5136 = true := by decide +kernel
theorem part1826 : scan (.fork 59 deck) 1 7 6 f1826 3 215 512 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34695
  · apply takeCell
    · decide +kernel
    · exact part34696
  · apply takeCell
    · decide +kernel
    · exact part34697
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34700
  · apply takeCell
    · decide +kernel
    · exact part34701
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34704
  · apply takeCell
    · decide +kernel
    · exact part34705
  · apply takeCell
    · decide +kernel
    · exact part34706
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34708
  · apply takeCell
    · decide +kernel
    · exact part34709
  · apply takeCell
    · decide +kernel
    · exact part34710
  · decide +kernel
  · decide +kernel

theorem part1827 : scan (.fork 59 deck) 1 7 6 f1827 3 315 513 = true := by decide +kernel
theorem part1828 : scan (.fork 59 deck) 1 7 6 f1828 3 415 514 = true := by decide +kernel
theorem part34759 : scan (.fork 59 deck) 1 7 5 f34759 4 8515 5158 = true := by decide +kernel
theorem part660440 : scan (.fork 59 deck) 1 7 4 f660440 5 9515 51590 = true := by decide +kernel
theorem part660441 : scan (.fork 59 deck) 1 7 4 f660441 5 19515 51591 = true := by decide +kernel
theorem part660444 : scan (.fork 59 deck) 1 7 4 f660444 5 49515 51594 = true := by decide +kernel
theorem part660445 : scan (.fork 59 deck) 1 7 4 f660445 5 59515 51595 = true := by decide +kernel
theorem part660448 : scan (.fork 59 deck) 1 7 4 f660448 5 89515 51598 = true := by decide +kernel
theorem part660449 : scan (.fork 59 deck) 1 7 4 f660449 5 99515 51599 = true := by decide +kernel
theorem part34760 : scan (.fork 59 deck) 1 7 5 f34760 4 9515 5159 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part660440
  · apply takeCell
    · decide +kernel
    · exact part660441
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part660444
  · apply takeCell
    · decide +kernel
    · exact part660445
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part660448
  · apply takeCell
    · decide +kernel
    · exact part660449
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34762 : scan (.fork 59 deck) 1 7 5 f34762 4 11515 5161 = true := by decide +kernel
theorem part34764 : scan (.fork 59 deck) 1 7 5 f34764 4 13515 5163 = true := by decide +kernel
theorem part34768 : scan (.fork 59 deck) 1 7 5 f34768 4 17515 5167 = true := by decide +kernel
theorem part34769 : scan (.fork 59 deck) 1 7 5 f34769 4 18515 5168 = true := by decide +kernel
theorem part1829 : scan (.fork 59 deck) 1 7 6 f1829 3 515 515 = true := by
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
    · exact part34759
  · apply takeCell
    · decide +kernel
    · exact part34760
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34762
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34764
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34768
  · apply takeCell
    · decide +kernel
    · exact part34769

theorem part34770 : scan (.fork 59 deck) 1 7 5 f34770 4 615 5160 = true := by decide +kernel
theorem part34771 : scan (.fork 59 deck) 1 7 5 f34771 4 1615 5161 = true := by decide +kernel
theorem part660668 : scan (.fork 59 deck) 1 7 4 f660668 5 2615 51620 = true := by decide +kernel
theorem part660669 : scan (.fork 59 deck) 1 7 4 f660669 5 12615 51621 = true := by decide +kernel
theorem part660670 : scan (.fork 59 deck) 1 7 4 f660670 5 22615 51622 = true := by decide +kernel
theorem part660672 : scan (.fork 59 deck) 1 7 4 f660672 5 42615 51624 = true := by decide +kernel
theorem part660673 : scan (.fork 59 deck) 1 7 4 f660673 5 52615 51625 = true := by decide +kernel
theorem part660674 : scan (.fork 59 deck) 1 7 4 f660674 5 62615 51626 = true := by decide +kernel
theorem part660675 : scan (.fork 59 deck) 1 7 4 f660675 5 72615 51627 = true := by decide +kernel
theorem part34772 : scan (.fork 59 deck) 1 7 5 f34772 4 2615 5162 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part660668
  · apply takeCell
    · decide +kernel
    · exact part660669
  · apply takeCell
    · decide +kernel
    · exact part660670
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part660672
  · apply takeCell
    · decide +kernel
    · exact part660673
  · apply takeCell
    · decide +kernel
    · exact part660674
  · apply takeCell
    · decide +kernel
    · exact part660675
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

theorem part34773 : scan (.fork 59 deck) 1 7 5 f34773 4 3615 5163 = true := by decide +kernel
theorem part34774 : scan (.fork 59 deck) 1 7 5 f34774 4 4615 5164 = true := by decide +kernel
theorem part34775 : scan (.fork 59 deck) 1 7 5 f34775 4 5615 5165 = true := by decide +kernel
theorem part34776 : scan (.fork 59 deck) 1 7 5 f34776 4 6615 5166 = true := by decide +kernel
theorem part34777 : scan (.fork 59 deck) 1 7 5 f34777 4 7615 5167 = true := by decide +kernel
theorem part34778 : scan (.fork 59 deck) 1 7 5 f34778 4 8615 5168 = true := by decide +kernel
theorem part34779 : scan (.fork 59 deck) 1 7 5 f34779 4 9615 5169 = true := by decide +kernel
theorem part34780 : scan (.fork 59 deck) 1 7 5 f34780 4 10615 5170 = true := by decide +kernel
theorem part34781 : scan (.fork 59 deck) 1 7 5 f34781 4 11615 5171 = true := by decide +kernel
theorem part34784 : scan (.fork 59 deck) 1 7 5 f34784 4 14615 5174 = true := by decide +kernel
theorem part34785 : scan (.fork 59 deck) 1 7 5 f34785 4 15615 5175 = true := by decide +kernel
theorem part1830 : scan (.fork 59 deck) 1 7 6 f1830 3 615 516 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part34770
  · apply takeCell
    · decide +kernel
    · exact part34771
  · apply takeCell
    · decide +kernel
    · exact part34772
  · apply takeCell
    · decide +kernel
    · exact part34773
  · apply takeCell
    · decide +kernel
    · exact part34774
  · apply takeCell
    · decide +kernel
    · exact part34775
  · apply takeCell
    · decide +kernel
    · exact part34776
  · apply takeCell
    · decide +kernel
    · exact part34777
  · apply takeCell
    · decide +kernel
    · exact part34778
  · apply takeCell
    · decide +kernel
    · exact part34779
  · apply takeCell
    · decide +kernel
    · exact part34780
  · apply takeCell
    · decide +kernel
    · exact part34781
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34784
  · apply takeCell
    · decide +kernel
    · exact part34785
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34791 : scan (.fork 59 deck) 1 7 5 f34791 4 2715 5172 = true := by decide +kernel
theorem part34792 : scan (.fork 59 deck) 1 7 5 f34792 4 3715 5173 = true := by decide +kernel
theorem part34793 : scan (.fork 59 deck) 1 7 5 f34793 4 4715 5174 = true := by decide +kernel
theorem part34796 : scan (.fork 59 deck) 1 7 5 f34796 4 7715 5177 = true := by decide +kernel
theorem part34797 : scan (.fork 59 deck) 1 7 5 f34797 4 8715 5178 = true := by decide +kernel
theorem part34798 : scan (.fork 59 deck) 1 7 5 f34798 4 9715 5179 = true := by decide +kernel
theorem part34804 : scan (.fork 59 deck) 1 7 5 f34804 4 15715 5185 = true := by decide +kernel
theorem part1831 : scan (.fork 59 deck) 1 7 6 f1831 3 715 517 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34791
  · apply takeCell
    · decide +kernel
    · exact part34792
  · apply takeCell
    · decide +kernel
    · exact part34793
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34796
  · apply takeCell
    · decide +kernel
    · exact part34797
  · apply takeCell
    · decide +kernel
    · exact part34798
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34804
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34808 : scan (.fork 59 deck) 1 7 5 f34808 4 815 5180 = true := by decide +kernel
theorem part34810 : scan (.fork 59 deck) 1 7 5 f34810 4 2815 5182 = true := by decide +kernel
theorem part34812 : scan (.fork 59 deck) 1 7 5 f34812 4 4815 5184 = true := by decide +kernel
theorem part34814 : scan (.fork 59 deck) 1 7 5 f34814 4 6815 5186 = true := by decide +kernel
theorem part34816 : scan (.fork 59 deck) 1 7 5 f34816 4 8815 5188 = true := by decide +kernel
theorem part1832 : scan (.fork 59 deck) 1 7 6 f1832 3 815 518 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part34808
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34810
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34812
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34814
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34816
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

theorem part1833 : scan (.fork 59 deck) 1 7 6 f1833 3 915 519 = true := by decide +kernel
theorem part34846 : scan (.fork 59 deck) 1 7 5 f34846 4 1015 5200 = true := by decide +kernel
theorem part662102 : scan (.fork 59 deck) 1 7 4 f662102 5 92015 52019 = true := by decide +kernel
theorem part662103 : scan (.fork 59 deck) 1 7 4 f662103 5 102015 52020 = true := by decide +kernel
theorem part662104 : scan (.fork 59 deck) 1 7 4 f662104 5 112015 52021 = true := by decide +kernel
theorem part662106 : scan (.fork 59 deck) 1 7 4 f662106 5 132015 52023 = true := by decide +kernel
theorem part662107 : scan (.fork 59 deck) 1 7 4 f662107 5 142015 52024 = true := by decide +kernel
theorem part662110 : scan (.fork 59 deck) 1 7 4 f662110 5 172015 52027 = true := by decide +kernel
theorem part662111 : scan (.fork 59 deck) 1 7 4 f662111 5 182015 52028 = true := by decide +kernel
theorem part34847 : scan (.fork 59 deck) 1 7 5 f34847 4 2015 5201 = true := by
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
    · exact part662102
  · apply takeCell
    · decide +kernel
    · exact part662103
  · apply takeCell
    · decide +kernel
    · exact part662104
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part662106
  · apply takeCell
    · decide +kernel
    · exact part662107
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part662110
  · apply takeCell
    · decide +kernel
    · exact part662111

theorem part34848 : scan (.fork 59 deck) 1 7 5 f34848 4 3015 5202 = true := by decide +kernel
theorem part34850 : scan (.fork 59 deck) 1 7 5 f34850 4 5015 5204 = true := by decide +kernel
theorem part34851 : scan (.fork 59 deck) 1 7 5 f34851 4 6015 5205 = true := by decide +kernel
theorem part662189 : scan (.fork 59 deck) 1 7 4 f662189 5 17015 52061 = true := by decide +kernel
theorem part662190 : scan (.fork 59 deck) 1 7 4 f662190 5 27015 52062 = true := by decide +kernel
theorem part662193 : scan (.fork 59 deck) 1 7 4 f662193 5 57015 52065 = true := by decide +kernel
theorem part662198 : scan (.fork 59 deck) 1 7 4 f662198 5 107015 52070 = true := by decide +kernel
theorem part662199 : scan (.fork 59 deck) 1 7 4 f662199 5 117015 52071 = true := by decide +kernel
theorem part34852 : scan (.fork 59 deck) 1 7 5 f34852 4 7015 5206 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part662189
  · apply takeCell
    · decide +kernel
    · exact part662190
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part662193
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part662198
  · apply takeCell
    · decide +kernel
    · exact part662199
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34855 : scan (.fork 59 deck) 1 7 5 f34855 4 10015 5209 = true := by decide +kernel
theorem part34856 : scan (.fork 59 deck) 1 7 5 f34856 4 11015 5210 = true := by decide +kernel
theorem part34857 : scan (.fork 59 deck) 1 7 5 f34857 4 12015 5211 = true := by decide +kernel
theorem part34858 : scan (.fork 59 deck) 1 7 5 f34858 4 13015 5212 = true := by decide +kernel
theorem part34860 : scan (.fork 59 deck) 1 7 5 f34860 4 15015 5214 = true := by decide +kernel
theorem part34861 : scan (.fork 59 deck) 1 7 5 f34861 4 16015 5215 = true := by decide +kernel
theorem part34864 : scan (.fork 59 deck) 1 7 5 f34864 4 19015 5218 = true := by decide +kernel
theorem part1834 : scan (.fork 59 deck) 1 7 6 f1834 3 1015 520 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part34846
  · apply takeCell
    · decide +kernel
    · exact part34847
  · apply takeCell
    · decide +kernel
    · exact part34848
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34850
  · apply takeCell
    · decide +kernel
    · exact part34851
  · apply takeCell
    · decide +kernel
    · exact part34852
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34855
  · apply takeCell
    · decide +kernel
    · exact part34856
  · apply takeCell
    · decide +kernel
    · exact part34857
  · apply takeCell
    · decide +kernel
    · exact part34858
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34860
  · apply takeCell
    · decide +kernel
    · exact part34861
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34864

theorem part34867 : scan (.fork 59 deck) 1 7 5 f34867 4 3115 5212 = true := by decide +kernel
theorem part34868 : scan (.fork 59 deck) 1 7 5 f34868 4 4115 5213 = true := by decide +kernel
theorem part34871 : scan (.fork 59 deck) 1 7 5 f34871 4 7115 5216 = true := by decide +kernel
theorem part34872 : scan (.fork 59 deck) 1 7 5 f34872 4 8115 5217 = true := by decide +kernel
theorem part34874 : scan (.fork 59 deck) 1 7 5 f34874 4 10115 5219 = true := by decide +kernel
theorem part34875 : scan (.fork 59 deck) 1 7 5 f34875 4 11115 5220 = true := by decide +kernel
theorem part34876 : scan (.fork 59 deck) 1 7 5 f34876 4 12115 5221 = true := by decide +kernel
theorem part34877 : scan (.fork 59 deck) 1 7 5 f34877 4 13115 5222 = true := by decide +kernel
theorem part34882 : scan (.fork 59 deck) 1 7 5 f34882 4 18115 5227 = true := by decide +kernel
theorem part1835 : scan (.fork 59 deck) 1 7 6 f1835 3 1115 521 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34867
  · apply takeCell
    · decide +kernel
    · exact part34868
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34871
  · apply takeCell
    · decide +kernel
    · exact part34872
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34874
  · apply takeCell
    · decide +kernel
    · exact part34875
  · apply takeCell
    · decide +kernel
    · exact part34876
  · apply takeCell
    · decide +kernel
    · exact part34877
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34882
  · decide +kernel

theorem part1836 : scan (.fork 59 deck) 1 7 6 f1836 3 1215 522 = true := by decide +kernel
theorem part1837 : scan (.fork 59 deck) 1 7 6 f1837 3 1315 523 = true := by decide +kernel
theorem part34923 : scan (.fork 59 deck) 1 7 5 f34923 4 2415 5241 = true := by decide +kernel
theorem part34927 : scan (.fork 59 deck) 1 7 5 f34927 4 6415 5245 = true := by decide +kernel
theorem part34928 : scan (.fork 59 deck) 1 7 5 f34928 4 7415 5246 = true := by decide +kernel
theorem part34931 : scan (.fork 59 deck) 1 7 5 f34931 4 10415 5249 = true := by decide +kernel
theorem part34932 : scan (.fork 59 deck) 1 7 5 f34932 4 11415 5250 = true := by decide +kernel
theorem part34933 : scan (.fork 59 deck) 1 7 5 f34933 4 12415 5251 = true := by decide +kernel
theorem part34935 : scan (.fork 59 deck) 1 7 5 f34935 4 14415 5253 = true := by decide +kernel
theorem part34936 : scan (.fork 59 deck) 1 7 5 f34936 4 15415 5254 = true := by decide +kernel
theorem part34940 : scan (.fork 59 deck) 1 7 5 f34940 4 19415 5258 = true := by decide +kernel
theorem part1838 : scan (.fork 59 deck) 1 7 6 f1838 3 1415 524 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34923
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34927
  · apply takeCell
    · decide +kernel
    · exact part34928
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34931
  · apply takeCell
    · decide +kernel
    · exact part34932
  · apply takeCell
    · decide +kernel
    · exact part34933
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34935
  · apply takeCell
    · decide +kernel
    · exact part34936
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34940

theorem part34943 : scan (.fork 59 deck) 1 7 5 f34943 4 3515 5252 = true := by decide +kernel
theorem part34944 : scan (.fork 59 deck) 1 7 5 f34944 4 4515 5253 = true := by decide +kernel
theorem part34947 : scan (.fork 59 deck) 1 7 5 f34947 4 7515 5256 = true := by decide +kernel
theorem part34948 : scan (.fork 59 deck) 1 7 5 f34948 4 8515 5257 = true := by decide +kernel
theorem part34949 : scan (.fork 59 deck) 1 7 5 f34949 4 9515 5258 = true := by decide +kernel
theorem part34950 : scan (.fork 59 deck) 1 7 5 f34950 4 10515 5259 = true := by decide +kernel
theorem part34953 : scan (.fork 59 deck) 1 7 5 f34953 4 13515 5262 = true := by decide +kernel
theorem part34954 : scan (.fork 59 deck) 1 7 5 f34954 4 14515 5263 = true := by decide +kernel
theorem part34955 : scan (.fork 59 deck) 1 7 5 f34955 4 15515 5264 = true := by decide +kernel
theorem part34956 : scan (.fork 59 deck) 1 7 5 f34956 4 16515 5265 = true := by decide +kernel
theorem part34957 : scan (.fork 59 deck) 1 7 5 f34957 4 17515 5266 = true := by decide +kernel
theorem part34958 : scan (.fork 59 deck) 1 7 5 f34958 4 18515 5267 = true := by decide +kernel
theorem part34959 : scan (.fork 59 deck) 1 7 5 f34959 4 19515 5268 = true := by decide +kernel
theorem part1839 : scan (.fork 59 deck) 1 7 6 f1839 3 1515 525 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34943
  · apply takeCell
    · decide +kernel
    · exact part34944
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34947
  · apply takeCell
    · decide +kernel
    · exact part34948
  · apply takeCell
    · decide +kernel
    · exact part34949
  · apply takeCell
    · decide +kernel
    · exact part34950
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34953
  · apply takeCell
    · decide +kernel
    · exact part34954
  · apply takeCell
    · decide +kernel
    · exact part34955
  · apply takeCell
    · decide +kernel
    · exact part34956
  · apply takeCell
    · decide +kernel
    · exact part34957
  · apply takeCell
    · decide +kernel
    · exact part34958
  · apply takeCell
    · decide +kernel
    · exact part34959

theorem part1840 : scan (.fork 59 deck) 1 7 6 f1840 3 1615 526 = true := by decide +kernel
theorem part34980 : scan (.fork 59 deck) 1 7 5 f34980 4 2715 5271 = true := by decide +kernel
theorem part34982 : scan (.fork 59 deck) 1 7 5 f34982 4 4715 5273 = true := by decide +kernel
theorem part34984 : scan (.fork 59 deck) 1 7 5 f34984 4 6715 5275 = true := by decide +kernel
theorem part34988 : scan (.fork 59 deck) 1 7 5 f34988 4 10715 5279 = true := by decide +kernel
theorem part34993 : scan (.fork 59 deck) 1 7 5 f34993 4 15715 5284 = true := by decide +kernel
theorem part34994 : scan (.fork 59 deck) 1 7 5 f34994 4 16715 5285 = true := by decide +kernel
theorem part34997 : scan (.fork 59 deck) 1 7 5 f34997 4 19715 5288 = true := by decide +kernel
theorem part1841 : scan (.fork 59 deck) 1 7 6 f1841 3 1715 527 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34980
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34982
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34984
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34988
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34993
  · apply takeCell
    · decide +kernel
    · exact part34994
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34997

theorem part34999 : scan (.fork 59 deck) 1 7 5 f34999 4 2815 5281 = true := by decide +kernel
theorem part35000 : scan (.fork 59 deck) 1 7 5 f35000 4 3815 5282 = true := by decide +kernel
theorem part35002 : scan (.fork 59 deck) 1 7 5 f35002 4 5815 5284 = true := by decide +kernel
theorem part35003 : scan (.fork 59 deck) 1 7 5 f35003 4 6815 5285 = true := by decide +kernel
theorem part35007 : scan (.fork 59 deck) 1 7 5 f35007 4 10815 5289 = true := by decide +kernel
theorem part35008 : scan (.fork 59 deck) 1 7 5 f35008 4 11815 5290 = true := by decide +kernel
theorem part35012 : scan (.fork 59 deck) 1 7 5 f35012 4 15815 5294 = true := by decide +kernel
theorem part35013 : scan (.fork 59 deck) 1 7 5 f35013 4 16815 5295 = true := by decide +kernel
theorem part35016 : scan (.fork 59 deck) 1 7 5 f35016 4 19815 5298 = true := by decide +kernel
theorem part1842 : scan (.fork 59 deck) 1 7 6 f1842 3 1815 528 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34999
  · apply takeCell
    · decide +kernel
    · exact part35000
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35002
  · apply takeCell
    · decide +kernel
    · exact part35003
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35007
  · apply takeCell
    · decide +kernel
    · exact part35008
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35012
  · apply takeCell
    · decide +kernel
    · exact part35013
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35016

theorem part96 : scan (.fork 59 deck) 1 7 7 f96 2 15 51 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1824
  · apply takeCell
    · decide +kernel
    · exact part1825
  · apply takeCell
    · decide +kernel
    · exact part1826
  · apply takeCell
    · decide +kernel
    · exact part1827
  · apply takeCell
    · decide +kernel
    · exact part1828
  · apply takeCell
    · decide +kernel
    · exact part1829
  · apply takeCell
    · decide +kernel
    · exact part1830
  · apply takeCell
    · decide +kernel
    · exact part1831
  · apply takeCell
    · decide +kernel
    · exact part1832
  · apply takeCell
    · decide +kernel
    · exact part1833
  · apply takeCell
    · decide +kernel
    · exact part1834
  · apply takeCell
    · decide +kernel
    · exact part1835
  · apply takeCell
    · decide +kernel
    · exact part1836
  · apply takeCell
    · decide +kernel
    · exact part1837
  · apply takeCell
    · decide +kernel
    · exact part1838
  · apply takeCell
    · decide +kernel
    · exact part1839
  · apply takeCell
    · decide +kernel
    · exact part1840
  · apply takeCell
    · decide +kernel
    · exact part1841
  · apply takeCell
    · decide +kernel
    · exact part1842

theorem part35061 : scan (.fork 59 deck) 1 7 5 f35061 4 6225 5226 = true := by decide +kernel
theorem part35062 : scan (.fork 59 deck) 1 7 5 f35062 4 7225 5227 = true := by decide +kernel
theorem part35063 : scan (.fork 59 deck) 1 7 5 f35063 4 8225 5228 = true := by decide +kernel
theorem part35064 : scan (.fork 59 deck) 1 7 5 f35064 4 9225 5229 = true := by decide +kernel
theorem part35065 : scan (.fork 59 deck) 1 7 5 f35065 4 10225 5230 = true := by decide +kernel
theorem part35066 : scan (.fork 59 deck) 1 7 5 f35066 4 11225 5231 = true := by decide +kernel
theorem part35067 : scan (.fork 59 deck) 1 7 5 f35067 4 12225 5232 = true := by decide +kernel
theorem part35069 : scan (.fork 59 deck) 1 7 5 f35069 4 14225 5234 = true := by decide +kernel
theorem part35070 : scan (.fork 59 deck) 1 7 5 f35070 4 15225 5235 = true := by decide +kernel
theorem part1845 : scan (.fork 59 deck) 1 7 6 f1845 3 225 522 = true := by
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
    · exact part35061
  · apply takeCell
    · decide +kernel
    · exact part35062
  · apply takeCell
    · decide +kernel
    · exact part35063
  · apply takeCell
    · decide +kernel
    · exact part35064
  · apply takeCell
    · decide +kernel
    · exact part35065
  · apply takeCell
    · decide +kernel
    · exact part35066
  · apply takeCell
    · decide +kernel
    · exact part35067
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35069
  · apply takeCell
    · decide +kernel
    · exact part35070
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part35074 : scan (.fork 59 deck) 1 7 5 f35074 4 325 5230 = true := by decide +kernel
theorem part35077 : scan (.fork 59 deck) 1 7 5 f35077 4 3325 5233 = true := by decide +kernel
theorem part35078 : scan (.fork 59 deck) 1 7 5 f35078 4 4325 5234 = true := by decide +kernel
theorem part35079 : scan (.fork 59 deck) 1 7 5 f35079 4 5325 5235 = true := by decide +kernel
theorem part35081 : scan (.fork 59 deck) 1 7 5 f35081 4 7325 5237 = true := by decide +kernel
theorem part35082 : scan (.fork 59 deck) 1 7 5 f35082 4 8325 5238 = true := by decide +kernel
theorem part35083 : scan (.fork 59 deck) 1 7 5 f35083 4 9325 5239 = true := by decide +kernel
theorem part35085 : scan (.fork 59 deck) 1 7 5 f35085 4 11325 5241 = true := by decide +kernel
theorem part35086 : scan (.fork 59 deck) 1 7 5 f35086 4 12325 5242 = true := by decide +kernel
theorem part35087 : scan (.fork 59 deck) 1 7 5 f35087 4 13325 5243 = true := by decide +kernel
theorem part35089 : scan (.fork 59 deck) 1 7 5 f35089 4 15325 5245 = true := by decide +kernel
theorem part35090 : scan (.fork 59 deck) 1 7 5 f35090 4 16325 5246 = true := by decide +kernel
theorem part35091 : scan (.fork 59 deck) 1 7 5 f35091 4 17325 5247 = true := by decide +kernel
theorem part1846 : scan (.fork 59 deck) 1 7 6 f1846 3 325 523 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part35074
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35077
  · apply takeCell
    · decide +kernel
    · exact part35078
  · apply takeCell
    · decide +kernel
    · exact part35079
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35081
  · apply takeCell
    · decide +kernel
    · exact part35082
  · apply takeCell
    · decide +kernel
    · exact part35083
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35085
  · apply takeCell
    · decide +kernel
    · exact part35086
  · apply takeCell
    · decide +kernel
    · exact part35087
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35089
  · apply takeCell
    · decide +kernel
    · exact part35090
  · apply takeCell
    · decide +kernel
    · exact part35091
  · decide +kernel

theorem part35093 : scan (.fork 59 deck) 1 7 5 f35093 4 425 5240 = true := by decide +kernel
theorem part35094 : scan (.fork 59 deck) 1 7 5 f35094 4 1425 5241 = true := by decide +kernel
theorem part35096 : scan (.fork 59 deck) 1 7 5 f35096 4 3425 5243 = true := by decide +kernel
theorem part35097 : scan (.fork 59 deck) 1 7 5 f35097 4 4425 5244 = true := by decide +kernel
theorem part35098 : scan (.fork 59 deck) 1 7 5 f35098 4 5425 5245 = true := by decide +kernel
theorem part35099 : scan (.fork 59 deck) 1 7 5 f35099 4 6425 5246 = true := by decide +kernel
theorem part35100 : scan (.fork 59 deck) 1 7 5 f35100 4 7425 5247 = true := by decide +kernel
theorem part1847 : scan (.fork 59 deck) 1 7 6 f1847 3 425 524 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part35093
  · apply takeCell
    · decide +kernel
    · exact part35094
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35096
  · apply takeCell
    · decide +kernel
    · exact part35097
  · apply takeCell
    · decide +kernel
    · exact part35098
  · apply takeCell
    · decide +kernel
    · exact part35099
  · apply takeCell
    · decide +kernel
    · exact part35100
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

theorem part1848 : scan (.fork 59 deck) 1 7 6 f1848 3 525 525 = true := by decide +kernel
theorem part35140 : scan (.fork 59 deck) 1 7 5 f35140 4 9625 5269 = true := by decide +kernel
theorem part35141 : scan (.fork 59 deck) 1 7 5 f35141 4 10625 5270 = true := by decide +kernel
theorem part35142 : scan (.fork 59 deck) 1 7 5 f35142 4 11625 5271 = true := by decide +kernel
theorem part35145 : scan (.fork 59 deck) 1 7 5 f35145 4 14625 5274 = true := by decide +kernel
theorem part35146 : scan (.fork 59 deck) 1 7 5 f35146 4 15625 5275 = true := by decide +kernel
theorem part35147 : scan (.fork 59 deck) 1 7 5 f35147 4 16625 5276 = true := by decide +kernel
theorem part1849 : scan (.fork 59 deck) 1 7 6 f1849 3 625 526 = true := by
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
    · exact part35140
  · apply takeCell
    · decide +kernel
    · exact part35141
  · apply takeCell
    · decide +kernel
    · exact part35142
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35145
  · apply takeCell
    · decide +kernel
    · exact part35146
  · apply takeCell
    · decide +kernel
    · exact part35147
  · decide +kernel
  · decide +kernel

theorem part35150 : scan (.fork 59 deck) 1 7 5 f35150 4 725 5270 = true := by decide +kernel
theorem part35152 : scan (.fork 59 deck) 1 7 5 f35152 4 2725 5272 = true := by decide +kernel
theorem part35153 : scan (.fork 59 deck) 1 7 5 f35153 4 3725 5273 = true := by decide +kernel
theorem part35154 : scan (.fork 59 deck) 1 7 5 f35154 4 4725 5274 = true := by decide +kernel
theorem part35157 : scan (.fork 59 deck) 1 7 5 f35157 4 7725 5277 = true := by decide +kernel
theorem part35158 : scan (.fork 59 deck) 1 7 5 f35158 4 8725 5278 = true := by decide +kernel
theorem part35159 : scan (.fork 59 deck) 1 7 5 f35159 4 9725 5279 = true := by decide +kernel
theorem part35161 : scan (.fork 59 deck) 1 7 5 f35161 4 11725 5281 = true := by decide +kernel
theorem part35162 : scan (.fork 59 deck) 1 7 5 f35162 4 12725 5282 = true := by decide +kernel
theorem part35163 : scan (.fork 59 deck) 1 7 5 f35163 4 13725 5283 = true := by decide +kernel
theorem part35164 : scan (.fork 59 deck) 1 7 5 f35164 4 14725 5284 = true := by decide +kernel
theorem part35165 : scan (.fork 59 deck) 1 7 5 f35165 4 15725 5285 = true := by decide +kernel
theorem part35166 : scan (.fork 59 deck) 1 7 5 f35166 4 16725 5286 = true := by decide +kernel
theorem part35167 : scan (.fork 59 deck) 1 7 5 f35167 4 17725 5287 = true := by decide +kernel
theorem part1850 : scan (.fork 59 deck) 1 7 6 f1850 3 725 527 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part35150
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35152
  · apply takeCell
    · decide +kernel
    · exact part35153
  · apply takeCell
    · decide +kernel
    · exact part35154
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35157
  · apply takeCell
    · decide +kernel
    · exact part35158
  · apply takeCell
    · decide +kernel
    · exact part35159
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35161
  · apply takeCell
    · decide +kernel
    · exact part35162
  · apply takeCell
    · decide +kernel
    · exact part35163
  · apply takeCell
    · decide +kernel
    · exact part35164
  · apply takeCell
    · decide +kernel
    · exact part35165
  · apply takeCell
    · decide +kernel
    · exact part35166
  · apply takeCell
    · decide +kernel
    · exact part35167
  · decide +kernel

theorem part35169 : scan (.fork 59 deck) 1 7 5 f35169 4 825 5280 = true := by decide +kernel
theorem part35170 : scan (.fork 59 deck) 1 7 5 f35170 4 1825 5281 = true := by decide +kernel
theorem part35172 : scan (.fork 59 deck) 1 7 5 f35172 4 3825 5283 = true := by decide +kernel
theorem part35173 : scan (.fork 59 deck) 1 7 5 f35173 4 4825 5284 = true := by decide +kernel
theorem part35174 : scan (.fork 59 deck) 1 7 5 f35174 4 5825 5285 = true := by decide +kernel
theorem part35177 : scan (.fork 59 deck) 1 7 5 f35177 4 8825 5288 = true := by decide +kernel
theorem part35178 : scan (.fork 59 deck) 1 7 5 f35178 4 9825 5289 = true := by decide +kernel
theorem part35179 : scan (.fork 59 deck) 1 7 5 f35179 4 10825 5290 = true := by decide +kernel
theorem part35180 : scan (.fork 59 deck) 1 7 5 f35180 4 11825 5291 = true := by decide +kernel
theorem part1851 : scan (.fork 59 deck) 1 7 6 f1851 3 825 528 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part35169
  · apply takeCell
    · decide +kernel
    · exact part35170
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35172
  · apply takeCell
    · decide +kernel
    · exact part35173
  · apply takeCell
    · decide +kernel
    · exact part35174
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35177
  · apply takeCell
    · decide +kernel
    · exact part35178
  · apply takeCell
    · decide +kernel
    · exact part35179
  · apply takeCell
    · decide +kernel
    · exact part35180
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part35190 : scan (.fork 59 deck) 1 7 5 f35190 4 2925 5292 = true := by decide +kernel
theorem part35191 : scan (.fork 59 deck) 1 7 5 f35191 4 3925 5293 = true := by decide +kernel
theorem part35192 : scan (.fork 59 deck) 1 7 5 f35192 4 4925 5294 = true := by decide +kernel
theorem part35194 : scan (.fork 59 deck) 1 7 5 f35194 4 6925 5296 = true := by decide +kernel
theorem part35195 : scan (.fork 59 deck) 1 7 5 f35195 4 7925 5297 = true := by decide +kernel
theorem part35196 : scan (.fork 59 deck) 1 7 5 f35196 4 8925 5298 = true := by decide +kernel
theorem part35197 : scan (.fork 59 deck) 1 7 5 f35197 4 9925 5299 = true := by decide +kernel
theorem part35198 : scan (.fork 59 deck) 1 7 5 f35198 4 10925 5300 = true := by decide +kernel
theorem part35199 : scan (.fork 59 deck) 1 7 5 f35199 4 11925 5301 = true := by decide +kernel
theorem part35200 : scan (.fork 59 deck) 1 7 5 f35200 4 12925 5302 = true := by decide +kernel
theorem part35202 : scan (.fork 59 deck) 1 7 5 f35202 4 14925 5304 = true := by decide +kernel
theorem part35203 : scan (.fork 59 deck) 1 7 5 f35203 4 15925 5305 = true := by decide +kernel
theorem part35204 : scan (.fork 59 deck) 1 7 5 f35204 4 16925 5306 = true := by decide +kernel
theorem part35206 : scan (.fork 59 deck) 1 7 5 f35206 4 18925 5308 = true := by decide +kernel
theorem part1852 : scan (.fork 59 deck) 1 7 6 f1852 3 925 529 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35190
  · apply takeCell
    · decide +kernel
    · exact part35191
  · apply takeCell
    · decide +kernel
    · exact part35192
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35194
  · apply takeCell
    · decide +kernel
    · exact part35195
  · apply takeCell
    · decide +kernel
    · exact part35196
  · apply takeCell
    · decide +kernel
    · exact part35197
  · apply takeCell
    · decide +kernel
    · exact part35198
  · apply takeCell
    · decide +kernel
    · exact part35199
  · apply takeCell
    · decide +kernel
    · exact part35200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35202
  · apply takeCell
    · decide +kernel
    · exact part35203
  · apply takeCell
    · decide +kernel
    · exact part35204
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35206

theorem part35216 : scan (.fork 59 deck) 1 7 5 f35216 4 10025 5309 = true := by decide +kernel
theorem part35220 : scan (.fork 59 deck) 1 7 5 f35220 4 14025 5313 = true := by decide +kernel
theorem part35221 : scan (.fork 59 deck) 1 7 5 f35221 4 15025 5314 = true := by decide +kernel
theorem part35223 : scan (.fork 59 deck) 1 7 5 f35223 4 17025 5316 = true := by decide +kernel
theorem part35224 : scan (.fork 59 deck) 1 7 5 f35224 4 18025 5317 = true := by decide +kernel
theorem part1853 : scan (.fork 59 deck) 1 7 6 f1853 3 1025 530 = true := by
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
    · exact part35216
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35220
  · apply takeCell
    · decide +kernel
    · exact part35221
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35223
  · apply takeCell
    · decide +kernel
    · exact part35224
  · decide +kernel

theorem part35226 : scan (.fork 59 deck) 1 7 5 f35226 4 1125 5310 = true := by decide +kernel
theorem part35228 : scan (.fork 59 deck) 1 7 5 f35228 4 3125 5312 = true := by decide +kernel
theorem part35229 : scan (.fork 59 deck) 1 7 5 f35229 4 4125 5313 = true := by decide +kernel
theorem part35230 : scan (.fork 59 deck) 1 7 5 f35230 4 5125 5314 = true := by decide +kernel
theorem part35232 : scan (.fork 59 deck) 1 7 5 f35232 4 7125 5316 = true := by decide +kernel
theorem part35233 : scan (.fork 59 deck) 1 7 5 f35233 4 8125 5317 = true := by decide +kernel
theorem part35234 : scan (.fork 59 deck) 1 7 5 f35234 4 9125 5318 = true := by decide +kernel
theorem part35237 : scan (.fork 59 deck) 1 7 5 f35237 4 12125 5321 = true := by decide +kernel
theorem part35238 : scan (.fork 59 deck) 1 7 5 f35238 4 13125 5322 = true := by decide +kernel
theorem part35241 : scan (.fork 59 deck) 1 7 5 f35241 4 16125 5325 = true := by decide +kernel
theorem part35242 : scan (.fork 59 deck) 1 7 5 f35242 4 17125 5326 = true := by decide +kernel
theorem part35243 : scan (.fork 59 deck) 1 7 5 f35243 4 18125 5327 = true := by decide +kernel
theorem part1854 : scan (.fork 59 deck) 1 7 6 f1854 3 1125 531 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part35226
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35228
  · apply takeCell
    · decide +kernel
    · exact part35229
  · apply takeCell
    · decide +kernel
    · exact part35230
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35232
  · apply takeCell
    · decide +kernel
    · exact part35233
  · apply takeCell
    · decide +kernel
    · exact part35234
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35237
  · apply takeCell
    · decide +kernel
    · exact part35238
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35241
  · apply takeCell
    · decide +kernel
    · exact part35242
  · apply takeCell
    · decide +kernel
    · exact part35243
  · decide +kernel

theorem part35245 : scan (.fork 59 deck) 1 7 5 f35245 4 1225 5320 = true := by decide +kernel
theorem part35246 : scan (.fork 59 deck) 1 7 5 f35246 4 2225 5321 = true := by decide +kernel
theorem part35249 : scan (.fork 59 deck) 1 7 5 f35249 4 5225 5324 = true := by decide +kernel
theorem part35250 : scan (.fork 59 deck) 1 7 5 f35250 4 6225 5325 = true := by decide +kernel
theorem part35251 : scan (.fork 59 deck) 1 7 5 f35251 4 7225 5326 = true := by decide +kernel
theorem part35252 : scan (.fork 59 deck) 1 7 5 f35252 4 8225 5327 = true := by decide +kernel
theorem part35253 : scan (.fork 59 deck) 1 7 5 f35253 4 9225 5328 = true := by decide +kernel
theorem part35254 : scan (.fork 59 deck) 1 7 5 f35254 4 10225 5329 = true := by decide +kernel
theorem part35257 : scan (.fork 59 deck) 1 7 5 f35257 4 13225 5332 = true := by decide +kernel
theorem part35259 : scan (.fork 59 deck) 1 7 5 f35259 4 15225 5334 = true := by decide +kernel
theorem part1855 : scan (.fork 59 deck) 1 7 6 f1855 3 1225 532 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part35245
  · apply takeCell
    · decide +kernel
    · exact part35246
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35249
  · apply takeCell
    · decide +kernel
    · exact part35250
  · apply takeCell
    · decide +kernel
    · exact part35251
  · apply takeCell
    · decide +kernel
    · exact part35252
  · apply takeCell
    · decide +kernel
    · exact part35253
  · apply takeCell
    · decide +kernel
    · exact part35254
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35257
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35259
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part35313 : scan (.fork 59 deck) 1 7 5 f35313 4 12525 5361 = true := by decide +kernel
theorem part35314 : scan (.fork 59 deck) 1 7 5 f35314 4 13525 5362 = true := by decide +kernel
theorem part35317 : scan (.fork 59 deck) 1 7 5 f35317 4 16525 5365 = true := by decide +kernel
theorem part35318 : scan (.fork 59 deck) 1 7 5 f35318 4 17525 5366 = true := by decide +kernel
theorem part1858 : scan (.fork 59 deck) 1 7 6 f1858 3 1525 535 = true := by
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
    · exact part35313
  · apply takeCell
    · decide +kernel
    · exact part35314
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35317
  · apply takeCell
    · decide +kernel
    · exact part35318
  · decide +kernel
  · decide +kernel

theorem part35321 : scan (.fork 59 deck) 1 7 5 f35321 4 1625 5360 = true := by decide +kernel
theorem part35324 : scan (.fork 59 deck) 1 7 5 f35324 4 4625 5363 = true := by decide +kernel
theorem part35325 : scan (.fork 59 deck) 1 7 5 f35325 4 5625 5364 = true := by decide +kernel
theorem part35326 : scan (.fork 59 deck) 1 7 5 f35326 4 6625 5365 = true := by decide +kernel
theorem part35328 : scan (.fork 59 deck) 1 7 5 f35328 4 8625 5367 = true := by decide +kernel
theorem part35330 : scan (.fork 59 deck) 1 7 5 f35330 4 10625 5369 = true := by decide +kernel
theorem part35333 : scan (.fork 59 deck) 1 7 5 f35333 4 13625 5372 = true := by decide +kernel
theorem part35338 : scan (.fork 59 deck) 1 7 5 f35338 4 18625 5377 = true := by decide +kernel
theorem part1859 : scan (.fork 59 deck) 1 7 6 f1859 3 1625 536 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part35321
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35324
  · apply takeCell
    · decide +kernel
    · exact part35325
  · apply takeCell
    · decide +kernel
    · exact part35326
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35328
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35330
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35333
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35338
  · decide +kernel

theorem part35342 : scan (.fork 59 deck) 1 7 5 f35342 4 3725 5372 = true := by decide +kernel
theorem part35347 : scan (.fork 59 deck) 1 7 5 f35347 4 8725 5377 = true := by decide +kernel
theorem part35349 : scan (.fork 59 deck) 1 7 5 f35349 4 10725 5379 = true := by decide +kernel
theorem part35350 : scan (.fork 59 deck) 1 7 5 f35350 4 11725 5380 = true := by decide +kernel
theorem part35351 : scan (.fork 59 deck) 1 7 5 f35351 4 12725 5381 = true := by decide +kernel
theorem part35352 : scan (.fork 59 deck) 1 7 5 f35352 4 13725 5382 = true := by decide +kernel
theorem part35354 : scan (.fork 59 deck) 1 7 5 f35354 4 15725 5384 = true := by decide +kernel
theorem part35355 : scan (.fork 59 deck) 1 7 5 f35355 4 16725 5385 = true := by decide +kernel
theorem part35358 : scan (.fork 59 deck) 1 7 5 f35358 4 19725 5388 = true := by decide +kernel
theorem part1860 : scan (.fork 59 deck) 1 7 6 f1860 3 1725 537 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35342
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35347
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35349
  · apply takeCell
    · decide +kernel
    · exact part35350
  · apply takeCell
    · decide +kernel
    · exact part35351
  · apply takeCell
    · decide +kernel
    · exact part35352
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35354
  · apply takeCell
    · decide +kernel
    · exact part35355
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35358

theorem part1861 : scan (.fork 59 deck) 1 7 6 f1861 3 1825 538 = true := by decide +kernel
theorem part97 : scan (.fork 59 deck) 1 7 7 f97 2 25 52 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1845
  · apply takeCell
    · decide +kernel
    · exact part1846
  · apply takeCell
    · decide +kernel
    · exact part1847
  · apply takeCell
    · decide +kernel
    · exact part1848
  · apply takeCell
    · decide +kernel
    · exact part1849
  · apply takeCell
    · decide +kernel
    · exact part1850
  · apply takeCell
    · decide +kernel
    · exact part1851
  · apply takeCell
    · decide +kernel
    · exact part1852
  · apply takeCell
    · decide +kernel
    · exact part1853
  · apply takeCell
    · decide +kernel
    · exact part1854
  · apply takeCell
    · decide +kernel
    · exact part1855
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1858
  · apply takeCell
    · decide +kernel
    · exact part1859
  · apply takeCell
    · decide +kernel
    · exact part1860
  · apply takeCell
    · decide +kernel
    · exact part1861

theorem part35378 : scan (.fork 59 deck) 1 7 5 f35378 4 35 5300 = true := by decide +kernel
theorem part35379 : scan (.fork 59 deck) 1 7 5 f35379 4 1035 5301 = true := by decide +kernel
theorem part35380 : scan (.fork 59 deck) 1 7 5 f35380 4 2035 5302 = true := by decide +kernel
theorem part1862 : scan (.fork 59 deck) 1 7 6 f1862 3 35 530 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part35378
  · apply takeCell
    · decide +kernel
    · exact part35379
  · apply takeCell
    · decide +kernel
    · exact part35380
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

theorem part98 : scan (.fork 59 deck) 1 7 7 f98 2 35 53 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1862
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

theorem part99 : scan (.fork 59 deck) 1 7 7 f99 2 45 54 = true := by decide +kernel
theorem part1900 : scan (.fork 59 deck) 1 7 6 f1900 3 55 550 = true := by decide +kernel
theorem part686280 : scan (.fork 59 deck) 1 7 4 f686280 5 1155 55110 = true := by decide +kernel
theorem part686281 : scan (.fork 59 deck) 1 7 4 f686281 5 11155 55111 = true := by decide +kernel
theorem part686285 : scan (.fork 59 deck) 1 7 4 f686285 5 51155 55115 = true := by decide +kernel
theorem part686286 : scan (.fork 59 deck) 1 7 4 f686286 5 61155 55116 = true := by decide +kernel
theorem part686289 : scan (.fork 59 deck) 1 7 4 f686289 5 91155 55119 = true := by decide +kernel
theorem part36120 : scan (.fork 59 deck) 1 7 5 f36120 4 1155 5511 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part686280
  · apply takeCell
    · decide +kernel
    · exact part686281
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part686285
  · apply takeCell
    · decide +kernel
    · exact part686286
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part686289
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36121 : scan (.fork 59 deck) 1 7 5 f36121 4 2155 5512 = true := by decide +kernel
theorem part36122 : scan (.fork 59 deck) 1 7 5 f36122 4 3155 5513 = true := by decide +kernel
theorem part36124 : scan (.fork 59 deck) 1 7 5 f36124 4 5155 5515 = true := by decide +kernel
theorem part36125 : scan (.fork 59 deck) 1 7 5 f36125 4 6155 5516 = true := by decide +kernel
theorem part36128 : scan (.fork 59 deck) 1 7 5 f36128 4 9155 5519 = true := by decide +kernel
theorem part36129 : scan (.fork 59 deck) 1 7 5 f36129 4 10155 5520 = true := by decide +kernel
theorem part36132 : scan (.fork 59 deck) 1 7 5 f36132 4 13155 5523 = true := by decide +kernel
theorem part36133 : scan (.fork 59 deck) 1 7 5 f36133 4 14155 5524 = true := by decide +kernel
theorem part36134 : scan (.fork 59 deck) 1 7 5 f36134 4 15155 5525 = true := by decide +kernel
theorem part1901 : scan (.fork 59 deck) 1 7 6 f1901 3 155 551 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36120
  · apply takeCell
    · decide +kernel
    · exact part36121
  · apply takeCell
    · decide +kernel
    · exact part36122
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36124
  · apply takeCell
    · decide +kernel
    · exact part36125
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36128
  · apply takeCell
    · decide +kernel
    · exact part36129
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36132
  · apply takeCell
    · decide +kernel
    · exact part36133
  · apply takeCell
    · decide +kernel
    · exact part36134
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1902 : scan (.fork 59 deck) 1 7 6 f1902 3 255 552 = true := by decide +kernel
theorem part1903 : scan (.fork 59 deck) 1 7 6 f1903 3 355 553 = true := by decide +kernel
theorem part1904 : scan (.fork 59 deck) 1 7 6 f1904 3 455 554 = true := by decide +kernel
theorem part36199 : scan (.fork 59 deck) 1 7 5 f36199 4 4555 5554 = true := by decide +kernel
theorem part36200 : scan (.fork 59 deck) 1 7 5 f36200 4 5555 5555 = true := by decide +kernel
theorem part36201 : scan (.fork 59 deck) 1 7 5 f36201 4 6555 5556 = true := by decide +kernel
theorem part36204 : scan (.fork 59 deck) 1 7 5 f36204 4 9555 5559 = true := by decide +kernel
theorem part36205 : scan (.fork 59 deck) 1 7 5 f36205 4 10555 5560 = true := by decide +kernel
theorem part36208 : scan (.fork 59 deck) 1 7 5 f36208 4 13555 5563 = true := by decide +kernel
theorem part36209 : scan (.fork 59 deck) 1 7 5 f36209 4 14555 5564 = true := by decide +kernel
theorem part36213 : scan (.fork 59 deck) 1 7 5 f36213 4 18555 5568 = true := by decide +kernel
theorem part1905 : scan (.fork 59 deck) 1 7 6 f1905 3 555 555 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36199
  · apply takeCell
    · decide +kernel
    · exact part36200
  · apply takeCell
    · decide +kernel
    · exact part36201
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36204
  · apply takeCell
    · decide +kernel
    · exact part36205
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36208
  · apply takeCell
    · decide +kernel
    · exact part36209
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36213

theorem part36216 : scan (.fork 59 deck) 1 7 5 f36216 4 2655 5562 = true := by decide +kernel
theorem part36217 : scan (.fork 59 deck) 1 7 5 f36217 4 3655 5563 = true := by decide +kernel
theorem part36220 : scan (.fork 59 deck) 1 7 5 f36220 4 6655 5566 = true := by decide +kernel
theorem part36221 : scan (.fork 59 deck) 1 7 5 f36221 4 7655 5567 = true := by decide +kernel
theorem part36224 : scan (.fork 59 deck) 1 7 5 f36224 4 10655 5570 = true := by decide +kernel
theorem part36225 : scan (.fork 59 deck) 1 7 5 f36225 4 11655 5571 = true := by decide +kernel
theorem part36228 : scan (.fork 59 deck) 1 7 5 f36228 4 14655 5574 = true := by decide +kernel
theorem part36229 : scan (.fork 59 deck) 1 7 5 f36229 4 15655 5575 = true := by decide +kernel
theorem part1906 : scan (.fork 59 deck) 1 7 6 f1906 3 655 556 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36216
  · apply takeCell
    · decide +kernel
    · exact part36217
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36220
  · apply takeCell
    · decide +kernel
    · exact part36221
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36224
  · apply takeCell
    · decide +kernel
    · exact part36225
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36228
  · apply takeCell
    · decide +kernel
    · exact part36229
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1907 : scan (.fork 59 deck) 1 7 6 f1907 3 755 557 = true := by decide +kernel
theorem part1908 : scan (.fork 59 deck) 1 7 6 f1908 3 855 558 = true := by decide +kernel
theorem part36278 : scan (.fork 59 deck) 1 7 5 f36278 4 7955 5597 = true := by decide +kernel
theorem part36279 : scan (.fork 59 deck) 1 7 5 f36279 4 8955 5598 = true := by decide +kernel
theorem part36280 : scan (.fork 59 deck) 1 7 5 f36280 4 9955 5599 = true := by decide +kernel
theorem part36281 : scan (.fork 59 deck) 1 7 5 f36281 4 10955 5600 = true := by decide +kernel
theorem part36284 : scan (.fork 59 deck) 1 7 5 f36284 4 13955 5603 = true := by decide +kernel
theorem part36285 : scan (.fork 59 deck) 1 7 5 f36285 4 14955 5604 = true := by decide +kernel
theorem part36286 : scan (.fork 59 deck) 1 7 5 f36286 4 15955 5605 = true := by decide +kernel
theorem part36287 : scan (.fork 59 deck) 1 7 5 f36287 4 16955 5606 = true := by decide +kernel
theorem part36288 : scan (.fork 59 deck) 1 7 5 f36288 4 17955 5607 = true := by decide +kernel
theorem part36289 : scan (.fork 59 deck) 1 7 5 f36289 4 18955 5608 = true := by decide +kernel
theorem part1909 : scan (.fork 59 deck) 1 7 6 f1909 3 955 559 = true := by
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
    · exact part36278
  · apply takeCell
    · decide +kernel
    · exact part36279
  · apply takeCell
    · decide +kernel
    · exact part36280
  · apply takeCell
    · decide +kernel
    · exact part36281
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36284
  · apply takeCell
    · decide +kernel
    · exact part36285
  · apply takeCell
    · decide +kernel
    · exact part36286
  · apply takeCell
    · decide +kernel
    · exact part36287
  · apply takeCell
    · decide +kernel
    · exact part36288
  · apply takeCell
    · decide +kernel
    · exact part36289

theorem part36291 : scan (.fork 59 deck) 1 7 5 f36291 4 2055 5601 = true := by decide +kernel
theorem part36292 : scan (.fork 59 deck) 1 7 5 f36292 4 3055 5602 = true := by decide +kernel
theorem part36293 : scan (.fork 59 deck) 1 7 5 f36293 4 4055 5603 = true := by decide +kernel
theorem part36296 : scan (.fork 59 deck) 1 7 5 f36296 4 7055 5606 = true := by decide +kernel
theorem part36297 : scan (.fork 59 deck) 1 7 5 f36297 4 8055 5607 = true := by decide +kernel
theorem part36300 : scan (.fork 59 deck) 1 7 5 f36300 4 11055 5610 = true := by decide +kernel
theorem part36301 : scan (.fork 59 deck) 1 7 5 f36301 4 12055 5611 = true := by decide +kernel
theorem part36304 : scan (.fork 59 deck) 1 7 5 f36304 4 15055 5614 = true := by decide +kernel
theorem part36305 : scan (.fork 59 deck) 1 7 5 f36305 4 16055 5615 = true := by decide +kernel
theorem part36306 : scan (.fork 59 deck) 1 7 5 f36306 4 17055 5616 = true := by decide +kernel
theorem part36308 : scan (.fork 59 deck) 1 7 5 f36308 4 19055 5618 = true := by decide +kernel
theorem part1910 : scan (.fork 59 deck) 1 7 6 f1910 3 1055 560 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36291
  · apply takeCell
    · decide +kernel
    · exact part36292
  · apply takeCell
    · decide +kernel
    · exact part36293
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36296
  · apply takeCell
    · decide +kernel
    · exact part36297
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36300
  · apply takeCell
    · decide +kernel
    · exact part36301
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36304
  · apply takeCell
    · decide +kernel
    · exact part36305
  · apply takeCell
    · decide +kernel
    · exact part36306
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36308

theorem part36312 : scan (.fork 59 deck) 1 7 5 f36312 4 4155 5613 = true := by decide +kernel
theorem part36316 : scan (.fork 59 deck) 1 7 5 f36316 4 8155 5617 = true := by decide +kernel
theorem part36317 : scan (.fork 59 deck) 1 7 5 f36317 4 9155 5618 = true := by decide +kernel
theorem part36318 : scan (.fork 59 deck) 1 7 5 f36318 4 10155 5619 = true := by decide +kernel
theorem part36319 : scan (.fork 59 deck) 1 7 5 f36319 4 11155 5620 = true := by decide +kernel
theorem part1911 : scan (.fork 59 deck) 1 7 6 f1911 3 1155 561 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36312
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36316
  · apply takeCell
    · decide +kernel
    · exact part36317
  · apply takeCell
    · decide +kernel
    · exact part36318
  · apply takeCell
    · decide +kernel
    · exact part36319
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1912 : scan (.fork 59 deck) 1 7 6 f1912 3 1255 562 = true := by decide +kernel
theorem part36360 : scan (.fork 59 deck) 1 7 5 f36360 4 14355 5643 = true := by decide +kernel
theorem part36361 : scan (.fork 59 deck) 1 7 5 f36361 4 15355 5644 = true := by decide +kernel
theorem part36364 : scan (.fork 59 deck) 1 7 5 f36364 4 18355 5647 = true := by decide +kernel
theorem part36365 : scan (.fork 59 deck) 1 7 5 f36365 4 19355 5648 = true := by decide +kernel
theorem part1913 : scan (.fork 59 deck) 1 7 6 f1913 3 1355 563 = true := by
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
    · exact part36360
  · apply takeCell
    · decide +kernel
    · exact part36361
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36364
  · apply takeCell
    · decide +kernel
    · exact part36365

theorem part36366 : scan (.fork 59 deck) 1 7 5 f36366 4 1455 5640 = true := by decide +kernel
theorem part36367 : scan (.fork 59 deck) 1 7 5 f36367 4 2455 5641 = true := by decide +kernel
theorem part36368 : scan (.fork 59 deck) 1 7 5 f36368 4 3455 5642 = true := by decide +kernel
theorem part36369 : scan (.fork 59 deck) 1 7 5 f36369 4 4455 5643 = true := by decide +kernel
theorem part36372 : scan (.fork 59 deck) 1 7 5 f36372 4 7455 5646 = true := by decide +kernel
theorem part36373 : scan (.fork 59 deck) 1 7 5 f36373 4 8455 5647 = true := by decide +kernel
theorem part36376 : scan (.fork 59 deck) 1 7 5 f36376 4 11455 5650 = true := by decide +kernel
theorem part36377 : scan (.fork 59 deck) 1 7 5 f36377 4 12455 5651 = true := by decide +kernel
theorem part691221 : scan (.fork 59 deck) 1 7 4 f691221 5 25455 56541 = true := by decide +kernel
theorem part691225 : scan (.fork 59 deck) 1 7 4 f691225 5 65455 56545 = true := by decide +kernel
theorem part691226 : scan (.fork 59 deck) 1 7 4 f691226 5 75455 56546 = true := by decide +kernel
theorem part691229 : scan (.fork 59 deck) 1 7 4 f691229 5 105455 56549 = true := by decide +kernel
theorem part691230 : scan (.fork 59 deck) 1 7 4 f691230 5 115455 56550 = true := by decide +kernel
theorem part691234 : scan (.fork 59 deck) 1 7 4 f691234 5 155455 56554 = true := by decide +kernel
theorem part691235 : scan (.fork 59 deck) 1 7 4 f691235 5 165455 56555 = true := by decide +kernel
theorem part691238 : scan (.fork 59 deck) 1 7 4 f691238 5 195455 56558 = true := by decide +kernel
theorem part36380 : scan (.fork 59 deck) 1 7 5 f36380 4 15455 5654 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part691221
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part691225
  · apply takeCell
    · decide +kernel
    · exact part691226
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part691229
  · apply takeCell
    · decide +kernel
    · exact part691230
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part691234
  · apply takeCell
    · decide +kernel
    · exact part691235
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part691238

theorem part36381 : scan (.fork 59 deck) 1 7 5 f36381 4 16455 5655 = true := by decide +kernel
theorem part36382 : scan (.fork 59 deck) 1 7 5 f36382 4 17455 5656 = true := by decide +kernel
theorem part36384 : scan (.fork 59 deck) 1 7 5 f36384 4 19455 5658 = true := by decide +kernel
theorem part1914 : scan (.fork 59 deck) 1 7 6 f1914 3 1455 564 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36366
  · apply takeCell
    · decide +kernel
    · exact part36367
  · apply takeCell
    · decide +kernel
    · exact part36368
  · apply takeCell
    · decide +kernel
    · exact part36369
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36372
  · apply takeCell
    · decide +kernel
    · exact part36373
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36376
  · apply takeCell
    · decide +kernel
    · exact part36377
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36380
  · apply takeCell
    · decide +kernel
    · exact part36381
  · apply takeCell
    · decide +kernel
    · exact part36382
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36384

theorem part36388 : scan (.fork 59 deck) 1 7 5 f36388 4 4555 5653 = true := by decide +kernel
theorem part36389 : scan (.fork 59 deck) 1 7 5 f36389 4 5555 5654 = true := by decide +kernel
theorem part36392 : scan (.fork 59 deck) 1 7 5 f36392 4 8555 5657 = true := by decide +kernel
theorem part36393 : scan (.fork 59 deck) 1 7 5 f36393 4 9555 5658 = true := by decide +kernel
theorem part36394 : scan (.fork 59 deck) 1 7 5 f36394 4 10555 5659 = true := by decide +kernel
theorem part36396 : scan (.fork 59 deck) 1 7 5 f36396 4 12555 5661 = true := by decide +kernel
theorem part36397 : scan (.fork 59 deck) 1 7 5 f36397 4 13555 5662 = true := by decide +kernel
theorem part1915 : scan (.fork 59 deck) 1 7 6 f1915 3 1555 565 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36388
  · apply takeCell
    · decide +kernel
    · exact part36389
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36392
  · apply takeCell
    · decide +kernel
    · exact part36393
  · apply takeCell
    · decide +kernel
    · exact part36394
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36396
  · apply takeCell
    · decide +kernel
    · exact part36397
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1917 : scan (.fork 59 deck) 1 7 6 f1917 3 1755 567 = true := by decide +kernel
theorem part36443 : scan (.fork 59 deck) 1 7 5 f36443 4 2855 5681 = true := by decide +kernel
theorem part36444 : scan (.fork 59 deck) 1 7 5 f36444 4 3855 5682 = true := by decide +kernel
theorem part36445 : scan (.fork 59 deck) 1 7 5 f36445 4 4855 5683 = true := by decide +kernel
theorem part36447 : scan (.fork 59 deck) 1 7 5 f36447 4 6855 5685 = true := by decide +kernel
theorem part36448 : scan (.fork 59 deck) 1 7 5 f36448 4 7855 5686 = true := by decide +kernel
theorem part36452 : scan (.fork 59 deck) 1 7 5 f36452 4 11855 5690 = true := by decide +kernel
theorem part36455 : scan (.fork 59 deck) 1 7 5 f36455 4 14855 5693 = true := by decide +kernel
theorem part36456 : scan (.fork 59 deck) 1 7 5 f36456 4 15855 5694 = true := by decide +kernel
theorem part36457 : scan (.fork 59 deck) 1 7 5 f36457 4 16855 5695 = true := by decide +kernel
theorem part36459 : scan (.fork 59 deck) 1 7 5 f36459 4 18855 5697 = true := by decide +kernel
theorem part36460 : scan (.fork 59 deck) 1 7 5 f36460 4 19855 5698 = true := by decide +kernel
theorem part1918 : scan (.fork 59 deck) 1 7 6 f1918 3 1855 568 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36443
  · apply takeCell
    · decide +kernel
    · exact part36444
  · apply takeCell
    · decide +kernel
    · exact part36445
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36447
  · apply takeCell
    · decide +kernel
    · exact part36448
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36452
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36455
  · apply takeCell
    · decide +kernel
    · exact part36456
  · apply takeCell
    · decide +kernel
    · exact part36457
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36459
  · apply takeCell
    · decide +kernel
    · exact part36460

theorem part100 : scan (.fork 59 deck) 1 7 7 f100 2 55 55 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1900
  · apply takeCell
    · decide +kernel
    · exact part1901
  · apply takeCell
    · decide +kernel
    · exact part1902
  · apply takeCell
    · decide +kernel
    · exact part1903
  · apply takeCell
    · decide +kernel
    · exact part1904
  · apply takeCell
    · decide +kernel
    · exact part1905
  · apply takeCell
    · decide +kernel
    · exact part1906
  · apply takeCell
    · decide +kernel
    · exact part1907
  · apply takeCell
    · decide +kernel
    · exact part1908
  · apply takeCell
    · decide +kernel
    · exact part1909
  · apply takeCell
    · decide +kernel
    · exact part1910
  · apply takeCell
    · decide +kernel
    · exact part1911
  · apply takeCell
    · decide +kernel
    · exact part1912
  · apply takeCell
    · decide +kernel
    · exact part1913
  · apply takeCell
    · decide +kernel
    · exact part1914
  · apply takeCell
    · decide +kernel
    · exact part1915
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1917
  · apply takeCell
    · decide +kernel
    · exact part1918

theorem part36499 : scan (.fork 59 deck) 1 7 5 f36499 4 265 5620 = true := by decide +kernel
theorem part36500 : scan (.fork 59 deck) 1 7 5 f36500 4 1265 5621 = true := by decide +kernel
theorem part36501 : scan (.fork 59 deck) 1 7 5 f36501 4 2265 5622 = true := by decide +kernel
theorem part36502 : scan (.fork 59 deck) 1 7 5 f36502 4 3265 5623 = true := by decide +kernel
theorem part36503 : scan (.fork 59 deck) 1 7 5 f36503 4 4265 5624 = true := by decide +kernel
theorem part36504 : scan (.fork 59 deck) 1 7 5 f36504 4 5265 5625 = true := by decide +kernel
theorem part36505 : scan (.fork 59 deck) 1 7 5 f36505 4 6265 5626 = true := by decide +kernel
theorem part36506 : scan (.fork 59 deck) 1 7 5 f36506 4 7265 5627 = true := by decide +kernel
theorem part36508 : scan (.fork 59 deck) 1 7 5 f36508 4 9265 5629 = true := by decide +kernel
theorem part36515 : scan (.fork 59 deck) 1 7 5 f36515 4 16265 5636 = true := by decide +kernel
theorem part1921 : scan (.fork 59 deck) 1 7 6 f1921 3 265 562 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36499
  · apply takeCell
    · decide +kernel
    · exact part36500
  · apply takeCell
    · decide +kernel
    · exact part36501
  · apply takeCell
    · decide +kernel
    · exact part36502
  · apply takeCell
    · decide +kernel
    · exact part36503
  · apply takeCell
    · decide +kernel
    · exact part36504
  · apply takeCell
    · decide +kernel
    · exact part36505
  · apply takeCell
    · decide +kernel
    · exact part36506
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36508
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36515
  · decide +kernel
  · decide +kernel

theorem part36518 : scan (.fork 59 deck) 1 7 5 f36518 4 365 5630 = true := by decide +kernel
theorem part36522 : scan (.fork 59 deck) 1 7 5 f36522 4 4365 5634 = true := by decide +kernel
theorem part36523 : scan (.fork 59 deck) 1 7 5 f36523 4 5365 5635 = true := by decide +kernel
theorem part36525 : scan (.fork 59 deck) 1 7 5 f36525 4 7365 5637 = true := by decide +kernel
theorem part36526 : scan (.fork 59 deck) 1 7 5 f36526 4 8365 5638 = true := by decide +kernel
theorem part36527 : scan (.fork 59 deck) 1 7 5 f36527 4 9365 5639 = true := by decide +kernel
theorem part36530 : scan (.fork 59 deck) 1 7 5 f36530 4 12365 5642 = true := by decide +kernel
theorem part36531 : scan (.fork 59 deck) 1 7 5 f36531 4 13365 5643 = true := by decide +kernel
theorem part36533 : scan (.fork 59 deck) 1 7 5 f36533 4 15365 5645 = true := by decide +kernel
theorem part36534 : scan (.fork 59 deck) 1 7 5 f36534 4 16365 5646 = true := by decide +kernel
theorem part36535 : scan (.fork 59 deck) 1 7 5 f36535 4 17365 5647 = true := by decide +kernel
theorem part1922 : scan (.fork 59 deck) 1 7 6 f1922 3 365 563 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36518
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36522
  · apply takeCell
    · decide +kernel
    · exact part36523
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36525
  · apply takeCell
    · decide +kernel
    · exact part36526
  · apply takeCell
    · decide +kernel
    · exact part36527
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36530
  · apply takeCell
    · decide +kernel
    · exact part36531
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36533
  · apply takeCell
    · decide +kernel
    · exact part36534
  · apply takeCell
    · decide +kernel
    · exact part36535
  · decide +kernel

theorem part36537 : scan (.fork 59 deck) 1 7 5 f36537 4 465 5640 = true := by decide +kernel
theorem part36538 : scan (.fork 59 deck) 1 7 5 f36538 4 1465 5641 = true := by decide +kernel
theorem part36539 : scan (.fork 59 deck) 1 7 5 f36539 4 2465 5642 = true := by decide +kernel
theorem part36543 : scan (.fork 59 deck) 1 7 5 f36543 4 6465 5646 = true := by decide +kernel
theorem part36544 : scan (.fork 59 deck) 1 7 5 f36544 4 7465 5647 = true := by decide +kernel
theorem part36546 : scan (.fork 59 deck) 1 7 5 f36546 4 9465 5649 = true := by decide +kernel
theorem part36547 : scan (.fork 59 deck) 1 7 5 f36547 4 10465 5650 = true := by decide +kernel
theorem part36548 : scan (.fork 59 deck) 1 7 5 f36548 4 11465 5651 = true := by decide +kernel
theorem part1923 : scan (.fork 59 deck) 1 7 6 f1923 3 465 564 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36537
  · apply takeCell
    · decide +kernel
    · exact part36538
  · apply takeCell
    · decide +kernel
    · exact part36539
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36543
  · apply takeCell
    · decide +kernel
    · exact part36544
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36546
  · apply takeCell
    · decide +kernel
    · exact part36547
  · apply takeCell
    · decide +kernel
    · exact part36548
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1924 : scan (.fork 59 deck) 1 7 6 f1924 3 565 565 = true := by decide +kernel
theorem part36579 : scan (.fork 59 deck) 1 7 5 f36579 4 4665 5664 = true := by decide +kernel
theorem part36580 : scan (.fork 59 deck) 1 7 5 f36580 4 5665 5665 = true := by decide +kernel
theorem part36581 : scan (.fork 59 deck) 1 7 5 f36581 4 6665 5666 = true := by decide +kernel
theorem part36582 : scan (.fork 59 deck) 1 7 5 f36582 4 7665 5667 = true := by decide +kernel
theorem part36583 : scan (.fork 59 deck) 1 7 5 f36583 4 8665 5668 = true := by decide +kernel
theorem part36584 : scan (.fork 59 deck) 1 7 5 f36584 4 9665 5669 = true := by decide +kernel
theorem part36585 : scan (.fork 59 deck) 1 7 5 f36585 4 10665 5670 = true := by decide +kernel
theorem part36586 : scan (.fork 59 deck) 1 7 5 f36586 4 11665 5671 = true := by decide +kernel
theorem part36587 : scan (.fork 59 deck) 1 7 5 f36587 4 12665 5672 = true := by decide +kernel
theorem part36589 : scan (.fork 59 deck) 1 7 5 f36589 4 14665 5674 = true := by decide +kernel
theorem part36590 : scan (.fork 59 deck) 1 7 5 f36590 4 15665 5675 = true := by decide +kernel
theorem part1925 : scan (.fork 59 deck) 1 7 6 f1925 3 665 566 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36579
  · apply takeCell
    · decide +kernel
    · exact part36580
  · apply takeCell
    · decide +kernel
    · exact part36581
  · apply takeCell
    · decide +kernel
    · exact part36582
  · apply takeCell
    · decide +kernel
    · exact part36583
  · apply takeCell
    · decide +kernel
    · exact part36584
  · apply takeCell
    · decide +kernel
    · exact part36585
  · apply takeCell
    · decide +kernel
    · exact part36586
  · apply takeCell
    · decide +kernel
    · exact part36587
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36589
  · apply takeCell
    · decide +kernel
    · exact part36590
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36594 : scan (.fork 59 deck) 1 7 5 f36594 4 765 5670 = true := by decide +kernel
theorem part36597 : scan (.fork 59 deck) 1 7 5 f36597 4 3765 5673 = true := by decide +kernel
theorem part36598 : scan (.fork 59 deck) 1 7 5 f36598 4 4765 5674 = true := by decide +kernel
theorem part36599 : scan (.fork 59 deck) 1 7 5 f36599 4 5765 5675 = true := by decide +kernel
theorem part36600 : scan (.fork 59 deck) 1 7 5 f36600 4 6765 5676 = true := by decide +kernel
theorem part36601 : scan (.fork 59 deck) 1 7 5 f36601 4 7765 5677 = true := by decide +kernel
theorem part36602 : scan (.fork 59 deck) 1 7 5 f36602 4 8765 5678 = true := by decide +kernel
theorem part36603 : scan (.fork 59 deck) 1 7 5 f36603 4 9765 5679 = true := by decide +kernel
theorem part36605 : scan (.fork 59 deck) 1 7 5 f36605 4 11765 5681 = true := by decide +kernel
theorem part36606 : scan (.fork 59 deck) 1 7 5 f36606 4 12765 5682 = true := by decide +kernel
theorem part36608 : scan (.fork 59 deck) 1 7 5 f36608 4 14765 5684 = true := by decide +kernel
theorem part36609 : scan (.fork 59 deck) 1 7 5 f36609 4 15765 5685 = true := by decide +kernel
theorem part1926 : scan (.fork 59 deck) 1 7 6 f1926 3 765 567 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36594
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36597
  · apply takeCell
    · decide +kernel
    · exact part36598
  · apply takeCell
    · decide +kernel
    · exact part36599
  · apply takeCell
    · decide +kernel
    · exact part36600
  · apply takeCell
    · decide +kernel
    · exact part36601
  · apply takeCell
    · decide +kernel
    · exact part36602
  · apply takeCell
    · decide +kernel
    · exact part36603
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36605
  · apply takeCell
    · decide +kernel
    · exact part36606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36608
  · apply takeCell
    · decide +kernel
    · exact part36609
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36613 : scan (.fork 59 deck) 1 7 5 f36613 4 865 5680 = true := by decide +kernel
theorem part36614 : scan (.fork 59 deck) 1 7 5 f36614 4 1865 5681 = true := by decide +kernel
theorem part36618 : scan (.fork 59 deck) 1 7 5 f36618 4 5865 5685 = true := by decide +kernel
theorem part36619 : scan (.fork 59 deck) 1 7 5 f36619 4 6865 5686 = true := by decide +kernel
theorem part36620 : scan (.fork 59 deck) 1 7 5 f36620 4 7865 5687 = true := by decide +kernel
theorem part36624 : scan (.fork 59 deck) 1 7 5 f36624 4 11865 5691 = true := by decide +kernel
theorem part1927 : scan (.fork 59 deck) 1 7 6 f1927 3 865 568 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36613
  · apply takeCell
    · decide +kernel
    · exact part36614
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36618
  · apply takeCell
    · decide +kernel
    · exact part36619
  · apply takeCell
    · decide +kernel
    · exact part36620
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36624
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36634 : scan (.fork 59 deck) 1 7 5 f36634 4 2965 5692 = true := by decide +kernel
theorem part36635 : scan (.fork 59 deck) 1 7 5 f36635 4 3965 5693 = true := by decide +kernel
theorem part36636 : scan (.fork 59 deck) 1 7 5 f36636 4 4965 5694 = true := by decide +kernel
theorem part36638 : scan (.fork 59 deck) 1 7 5 f36638 4 6965 5696 = true := by decide +kernel
theorem part36640 : scan (.fork 59 deck) 1 7 5 f36640 4 8965 5698 = true := by decide +kernel
theorem part36641 : scan (.fork 59 deck) 1 7 5 f36641 4 9965 5699 = true := by decide +kernel
theorem part36647 : scan (.fork 59 deck) 1 7 5 f36647 4 15965 5705 = true := by decide +kernel
theorem part36648 : scan (.fork 59 deck) 1 7 5 f36648 4 16965 5706 = true := by decide +kernel
theorem part36649 : scan (.fork 59 deck) 1 7 5 f36649 4 17965 5707 = true := by decide +kernel
theorem part36650 : scan (.fork 59 deck) 1 7 5 f36650 4 18965 5708 = true := by decide +kernel
theorem part1928 : scan (.fork 59 deck) 1 7 6 f1928 3 965 569 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36634
  · apply takeCell
    · decide +kernel
    · exact part36635
  · apply takeCell
    · decide +kernel
    · exact part36636
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36638
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36640
  · apply takeCell
    · decide +kernel
    · exact part36641
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36647
  · apply takeCell
    · decide +kernel
    · exact part36648
  · apply takeCell
    · decide +kernel
    · exact part36649
  · apply takeCell
    · decide +kernel
    · exact part36650

theorem part36660 : scan (.fork 59 deck) 1 7 5 f36660 4 10065 5709 = true := by decide +kernel
theorem part36662 : scan (.fork 59 deck) 1 7 5 f36662 4 12065 5711 = true := by decide +kernel
theorem part36663 : scan (.fork 59 deck) 1 7 5 f36663 4 13065 5712 = true := by decide +kernel
theorem part36665 : scan (.fork 59 deck) 1 7 5 f36665 4 15065 5714 = true := by decide +kernel
theorem part36667 : scan (.fork 59 deck) 1 7 5 f36667 4 17065 5716 = true := by decide +kernel
theorem part1929 : scan (.fork 59 deck) 1 7 6 f1929 3 1065 570 = true := by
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
    · exact part36660
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36662
  · apply takeCell
    · decide +kernel
    · exact part36663
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36665
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36667
  · decide +kernel
  · decide +kernel

theorem part36670 : scan (.fork 59 deck) 1 7 5 f36670 4 1165 5710 = true := by decide +kernel
theorem part36673 : scan (.fork 59 deck) 1 7 5 f36673 4 4165 5713 = true := by decide +kernel
theorem part36674 : scan (.fork 59 deck) 1 7 5 f36674 4 5165 5714 = true := by decide +kernel
theorem part36677 : scan (.fork 59 deck) 1 7 5 f36677 4 8165 5717 = true := by decide +kernel
theorem part36678 : scan (.fork 59 deck) 1 7 5 f36678 4 9165 5718 = true := by decide +kernel
theorem part696948 : scan (.fork 59 deck) 1 7 4 f696948 5 102165 57219 = true := by decide +kernel
theorem part696949 : scan (.fork 59 deck) 1 7 4 f696949 5 112165 57220 = true := by decide +kernel
theorem part696950 : scan (.fork 59 deck) 1 7 4 f696950 5 122165 57221 = true := by decide +kernel
theorem part696951 : scan (.fork 59 deck) 1 7 4 f696951 5 132165 57222 = true := by decide +kernel
theorem part696954 : scan (.fork 59 deck) 1 7 4 f696954 5 162165 57225 = true := by decide +kernel
theorem part696955 : scan (.fork 59 deck) 1 7 4 f696955 5 172165 57226 = true := by decide +kernel
theorem part36681 : scan (.fork 59 deck) 1 7 5 f36681 4 12165 5721 = true := by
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
    · exact part696948
  · apply takeCell
    · decide +kernel
    · exact part696949
  · apply takeCell
    · decide +kernel
    · exact part696950
  · apply takeCell
    · decide +kernel
    · exact part696951
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part696954
  · apply takeCell
    · decide +kernel
    · exact part696955
  · decide +kernel
  · decide +kernel

theorem part696958 : scan (.fork 59 deck) 1 7 4 f696958 5 13165 57220 = true := by decide +kernel
theorem part696966 : scan (.fork 59 deck) 1 7 4 f696966 5 93165 57228 = true := by decide +kernel
theorem part696970 : scan (.fork 59 deck) 1 7 4 f696970 5 133165 57232 = true := by decide +kernel
theorem part36682 : scan (.fork 59 deck) 1 7 5 f36682 4 13165 5722 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part696958
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part696966
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part696970
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36685 : scan (.fork 59 deck) 1 7 5 f36685 4 16165 5725 = true := by decide +kernel
theorem part36686 : scan (.fork 59 deck) 1 7 5 f36686 4 17165 5726 = true := by decide +kernel
theorem part36687 : scan (.fork 59 deck) 1 7 5 f36687 4 18165 5727 = true := by decide +kernel
theorem part1930 : scan (.fork 59 deck) 1 7 6 f1930 3 1165 571 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36670
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36673
  · apply takeCell
    · decide +kernel
    · exact part36674
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36677
  · apply takeCell
    · decide +kernel
    · exact part36678
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36681
  · apply takeCell
    · decide +kernel
    · exact part36682
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36685
  · apply takeCell
    · decide +kernel
    · exact part36686
  · apply takeCell
    · decide +kernel
    · exact part36687
  · decide +kernel

theorem part36689 : scan (.fork 59 deck) 1 7 5 f36689 4 1265 5720 = true := by decide +kernel
theorem part36690 : scan (.fork 59 deck) 1 7 5 f36690 4 2265 5721 = true := by decide +kernel
theorem part36693 : scan (.fork 59 deck) 1 7 5 f36693 4 5265 5724 = true := by decide +kernel
theorem part36694 : scan (.fork 59 deck) 1 7 5 f36694 4 6265 5725 = true := by decide +kernel
theorem part36697 : scan (.fork 59 deck) 1 7 5 f36697 4 9265 5728 = true := by decide +kernel
theorem part36698 : scan (.fork 59 deck) 1 7 5 f36698 4 10265 5729 = true := by decide +kernel
theorem part36699 : scan (.fork 59 deck) 1 7 5 f36699 4 11265 5730 = true := by decide +kernel
theorem part36700 : scan (.fork 59 deck) 1 7 5 f36700 4 12265 5731 = true := by decide +kernel
theorem part1931 : scan (.fork 59 deck) 1 7 6 f1931 3 1265 572 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36689
  · apply takeCell
    · decide +kernel
    · exact part36690
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36693
  · apply takeCell
    · decide +kernel
    · exact part36694
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36697
  · apply takeCell
    · decide +kernel
    · exact part36698
  · apply takeCell
    · decide +kernel
    · exact part36699
  · apply takeCell
    · decide +kernel
    · exact part36700
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1932 : scan (.fork 59 deck) 1 7 6 f1932 3 1365 573 = true := by decide +kernel
theorem part1933 : scan (.fork 59 deck) 1 7 6 f1933 3 1465 574 = true := by decide +kernel
theorem part36746 : scan (.fork 59 deck) 1 7 5 f36746 4 1565 5750 = true := by decide +kernel
theorem part36748 : scan (.fork 59 deck) 1 7 5 f36748 4 3565 5752 = true := by decide +kernel
theorem part36749 : scan (.fork 59 deck) 1 7 5 f36749 4 4565 5753 = true := by decide +kernel
theorem part36750 : scan (.fork 59 deck) 1 7 5 f36750 4 5565 5754 = true := by decide +kernel
theorem part36752 : scan (.fork 59 deck) 1 7 5 f36752 4 7565 5756 = true := by decide +kernel
theorem part36753 : scan (.fork 59 deck) 1 7 5 f36753 4 8565 5757 = true := by decide +kernel
theorem part36754 : scan (.fork 59 deck) 1 7 5 f36754 4 9565 5758 = true := by decide +kernel
theorem part36756 : scan (.fork 59 deck) 1 7 5 f36756 4 11565 5760 = true := by decide +kernel
theorem part36757 : scan (.fork 59 deck) 1 7 5 f36757 4 12565 5761 = true := by decide +kernel
theorem part36758 : scan (.fork 59 deck) 1 7 5 f36758 4 13565 5762 = true := by decide +kernel
theorem part36761 : scan (.fork 59 deck) 1 7 5 f36761 4 16565 5765 = true := by decide +kernel
theorem part36762 : scan (.fork 59 deck) 1 7 5 f36762 4 17565 5766 = true := by decide +kernel
theorem part36763 : scan (.fork 59 deck) 1 7 5 f36763 4 18565 5767 = true := by decide +kernel
theorem part1934 : scan (.fork 59 deck) 1 7 6 f1934 3 1565 575 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36746
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36748
  · apply takeCell
    · decide +kernel
    · exact part36749
  · apply takeCell
    · decide +kernel
    · exact part36750
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36752
  · apply takeCell
    · decide +kernel
    · exact part36753
  · apply takeCell
    · decide +kernel
    · exact part36754
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36756
  · apply takeCell
    · decide +kernel
    · exact part36757
  · apply takeCell
    · decide +kernel
    · exact part36758
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36761
  · apply takeCell
    · decide +kernel
    · exact part36762
  · apply takeCell
    · decide +kernel
    · exact part36763
  · decide +kernel

theorem part36765 : scan (.fork 59 deck) 1 7 5 f36765 4 1665 5760 = true := by decide +kernel
theorem part36766 : scan (.fork 59 deck) 1 7 5 f36766 4 2665 5761 = true := by decide +kernel
theorem part36769 : scan (.fork 59 deck) 1 7 5 f36769 4 5665 5764 = true := by decide +kernel
theorem part36770 : scan (.fork 59 deck) 1 7 5 f36770 4 6665 5765 = true := by decide +kernel
theorem part36778 : scan (.fork 59 deck) 1 7 5 f36778 4 14665 5773 = true := by decide +kernel
theorem part1935 : scan (.fork 59 deck) 1 7 6 f1935 3 1665 576 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36765
  · apply takeCell
    · decide +kernel
    · exact part36766
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36769
  · apply takeCell
    · decide +kernel
    · exact part36770
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36778
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part101 : scan (.fork 59 deck) 1 7 7 f101 2 65 56 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1921
  · apply takeCell
    · decide +kernel
    · exact part1922
  · apply takeCell
    · decide +kernel
    · exact part1923
  · apply takeCell
    · decide +kernel
    · exact part1924
  · apply takeCell
    · decide +kernel
    · exact part1925
  · apply takeCell
    · decide +kernel
    · exact part1926
  · apply takeCell
    · decide +kernel
    · exact part1927
  · apply takeCell
    · decide +kernel
    · exact part1928
  · apply takeCell
    · decide +kernel
    · exact part1929
  · apply takeCell
    · decide +kernel
    · exact part1930
  · apply takeCell
    · decide +kernel
    · exact part1931
  · apply takeCell
    · decide +kernel
    · exact part1932
  · apply takeCell
    · decide +kernel
    · exact part1933
  · apply takeCell
    · decide +kernel
    · exact part1934
  · apply takeCell
    · decide +kernel
    · exact part1935
  · decide +kernel
  · decide +kernel

theorem part699618 : scan (.fork 59 deck) 1 7 4 f699618 5 75 57000 = true := by decide +kernel
theorem part699621 : scan (.fork 59 deck) 1 7 4 f699621 5 30075 57003 = true := by decide +kernel
theorem part699623 : scan (.fork 59 deck) 1 7 4 f699623 5 50075 57005 = true := by decide +kernel
theorem part699625 : scan (.fork 59 deck) 1 7 4 f699625 5 70075 57007 = true := by decide +kernel
theorem part36822 : scan (.fork 59 deck) 1 7 5 f36822 4 75 5700 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part699618
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part699621
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part699623
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part699625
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

theorem part36823 : scan (.fork 59 deck) 1 7 5 f36823 4 1075 5701 = true := by decide +kernel
theorem part36824 : scan (.fork 59 deck) 1 7 5 f36824 4 2075 5702 = true := by decide +kernel
theorem part36826 : scan (.fork 59 deck) 1 7 5 f36826 4 4075 5704 = true := by decide +kernel
theorem part36827 : scan (.fork 59 deck) 1 7 5 f36827 4 5075 5705 = true := by decide +kernel
theorem part36829 : scan (.fork 59 deck) 1 7 5 f36829 4 7075 5707 = true := by decide +kernel
theorem part36830 : scan (.fork 59 deck) 1 7 5 f36830 4 8075 5708 = true := by decide +kernel
theorem part36831 : scan (.fork 59 deck) 1 7 5 f36831 4 9075 5709 = true := by decide +kernel
theorem part36832 : scan (.fork 59 deck) 1 7 5 f36832 4 10075 5710 = true := by decide +kernel
theorem part36835 : scan (.fork 59 deck) 1 7 5 f36835 4 13075 5713 = true := by decide +kernel
theorem part36836 : scan (.fork 59 deck) 1 7 5 f36836 4 14075 5714 = true := by decide +kernel
theorem part36839 : scan (.fork 59 deck) 1 7 5 f36839 4 17075 5717 = true := by decide +kernel
theorem part36840 : scan (.fork 59 deck) 1 7 5 f36840 4 18075 5718 = true := by decide +kernel
theorem part1938 : scan (.fork 59 deck) 1 7 6 f1938 3 75 570 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36822
  · apply takeCell
    · decide +kernel
    · exact part36823
  · apply takeCell
    · decide +kernel
    · exact part36824
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36826
  · apply takeCell
    · decide +kernel
    · exact part36827
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36829
  · apply takeCell
    · decide +kernel
    · exact part36830
  · apply takeCell
    · decide +kernel
    · exact part36831
  · apply takeCell
    · decide +kernel
    · exact part36832
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36835
  · apply takeCell
    · decide +kernel
    · exact part36836
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36839
  · apply takeCell
    · decide +kernel
    · exact part36840

theorem part36844 : scan (.fork 59 deck) 1 7 5 f36844 4 3175 5713 = true := by decide +kernel
theorem part36845 : scan (.fork 59 deck) 1 7 5 f36845 4 4175 5714 = true := by decide +kernel
theorem part36846 : scan (.fork 59 deck) 1 7 5 f36846 4 5175 5715 = true := by decide +kernel
theorem part36848 : scan (.fork 59 deck) 1 7 5 f36848 4 7175 5717 = true := by decide +kernel
theorem part36849 : scan (.fork 59 deck) 1 7 5 f36849 4 8175 5718 = true := by decide +kernel
theorem part36850 : scan (.fork 59 deck) 1 7 5 f36850 4 9175 5719 = true := by decide +kernel
theorem part36853 : scan (.fork 59 deck) 1 7 5 f36853 4 12175 5722 = true := by decide +kernel
theorem part36857 : scan (.fork 59 deck) 1 7 5 f36857 4 16175 5726 = true := by decide +kernel
theorem part36858 : scan (.fork 59 deck) 1 7 5 f36858 4 17175 5727 = true := by decide +kernel
theorem part1939 : scan (.fork 59 deck) 1 7 6 f1939 3 175 571 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36844
  · apply takeCell
    · decide +kernel
    · exact part36845
  · apply takeCell
    · decide +kernel
    · exact part36846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36848
  · apply takeCell
    · decide +kernel
    · exact part36849
  · apply takeCell
    · decide +kernel
    · exact part36850
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36853
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36857
  · apply takeCell
    · decide +kernel
    · exact part36858
  · decide +kernel

theorem part36860 : scan (.fork 59 deck) 1 7 5 f36860 4 275 5720 = true := by decide +kernel
theorem part36861 : scan (.fork 59 deck) 1 7 5 f36861 4 1275 5721 = true := by decide +kernel
theorem part36862 : scan (.fork 59 deck) 1 7 5 f36862 4 2275 5722 = true := by decide +kernel
theorem part36863 : scan (.fork 59 deck) 1 7 5 f36863 4 3275 5723 = true := by decide +kernel
theorem part36864 : scan (.fork 59 deck) 1 7 5 f36864 4 4275 5724 = true := by decide +kernel
theorem part36865 : scan (.fork 59 deck) 1 7 5 f36865 4 5275 5725 = true := by decide +kernel
theorem part36866 : scan (.fork 59 deck) 1 7 5 f36866 4 6275 5726 = true := by decide +kernel
theorem part36867 : scan (.fork 59 deck) 1 7 5 f36867 4 7275 5727 = true := by decide +kernel
theorem part36868 : scan (.fork 59 deck) 1 7 5 f36868 4 8275 5728 = true := by decide +kernel
theorem part36869 : scan (.fork 59 deck) 1 7 5 f36869 4 9275 5729 = true := by decide +kernel
theorem part36870 : scan (.fork 59 deck) 1 7 5 f36870 4 10275 5730 = true := by decide +kernel
theorem part36873 : scan (.fork 59 deck) 1 7 5 f36873 4 13275 5733 = true := by decide +kernel
theorem part1940 : scan (.fork 59 deck) 1 7 6 f1940 3 275 572 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36860
  · apply takeCell
    · decide +kernel
    · exact part36861
  · apply takeCell
    · decide +kernel
    · exact part36862
  · apply takeCell
    · decide +kernel
    · exact part36863
  · apply takeCell
    · decide +kernel
    · exact part36864
  · apply takeCell
    · decide +kernel
    · exact part36865
  · apply takeCell
    · decide +kernel
    · exact part36866
  · apply takeCell
    · decide +kernel
    · exact part36867
  · apply takeCell
    · decide +kernel
    · exact part36868
  · apply takeCell
    · decide +kernel
    · exact part36869
  · apply takeCell
    · decide +kernel
    · exact part36870
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36873
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1941 : scan (.fork 59 deck) 1 7 6 f1941 3 375 573 = true := by decide +kernel
theorem part36899 : scan (.fork 59 deck) 1 7 5 f36899 4 1475 5741 = true := by decide +kernel
theorem part36900 : scan (.fork 59 deck) 1 7 5 f36900 4 2475 5742 = true := by decide +kernel
theorem part36901 : scan (.fork 59 deck) 1 7 5 f36901 4 3475 5743 = true := by decide +kernel
theorem part36903 : scan (.fork 59 deck) 1 7 5 f36903 4 5475 5745 = true := by decide +kernel
theorem part36904 : scan (.fork 59 deck) 1 7 5 f36904 4 6475 5746 = true := by decide +kernel
theorem part36905 : scan (.fork 59 deck) 1 7 5 f36905 4 7475 5747 = true := by decide +kernel
theorem part36906 : scan (.fork 59 deck) 1 7 5 f36906 4 8475 5748 = true := by decide +kernel
theorem part36907 : scan (.fork 59 deck) 1 7 5 f36907 4 9475 5749 = true := by decide +kernel
theorem part36909 : scan (.fork 59 deck) 1 7 5 f36909 4 11475 5751 = true := by decide +kernel
theorem part1942 : scan (.fork 59 deck) 1 7 6 f1942 3 475 574 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36899
  · apply takeCell
    · decide +kernel
    · exact part36900
  · apply takeCell
    · decide +kernel
    · exact part36901
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36903
  · apply takeCell
    · decide +kernel
    · exact part36904
  · apply takeCell
    · decide +kernel
    · exact part36905
  · apply takeCell
    · decide +kernel
    · exact part36906
  · apply takeCell
    · decide +kernel
    · exact part36907
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36909
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36920 : scan (.fork 59 deck) 1 7 5 f36920 4 3575 5753 = true := by decide +kernel
theorem part36922 : scan (.fork 59 deck) 1 7 5 f36922 4 5575 5755 = true := by decide +kernel
theorem part36923 : scan (.fork 59 deck) 1 7 5 f36923 4 6575 5756 = true := by decide +kernel
theorem part36924 : scan (.fork 59 deck) 1 7 5 f36924 4 7575 5757 = true := by decide +kernel
theorem part36925 : scan (.fork 59 deck) 1 7 5 f36925 4 8575 5758 = true := by decide +kernel
theorem part36926 : scan (.fork 59 deck) 1 7 5 f36926 4 9575 5759 = true := by decide +kernel
theorem part36927 : scan (.fork 59 deck) 1 7 5 f36927 4 10575 5760 = true := by decide +kernel
theorem part36928 : scan (.fork 59 deck) 1 7 5 f36928 4 11575 5761 = true := by decide +kernel
theorem part36929 : scan (.fork 59 deck) 1 7 5 f36929 4 12575 5762 = true := by decide +kernel
theorem part1943 : scan (.fork 59 deck) 1 7 6 f1943 3 575 575 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36920
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36922
  · apply takeCell
    · decide +kernel
    · exact part36923
  · apply takeCell
    · decide +kernel
    · exact part36924
  · apply takeCell
    · decide +kernel
    · exact part36925
  · apply takeCell
    · decide +kernel
    · exact part36926
  · apply takeCell
    · decide +kernel
    · exact part36927
  · apply takeCell
    · decide +kernel
    · exact part36928
  · apply takeCell
    · decide +kernel
    · exact part36929
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36940 : scan (.fork 59 deck) 1 7 5 f36940 4 4675 5764 = true := by decide +kernel
theorem part701880 : scan (.fork 59 deck) 1 7 4 f701880 5 15675 57651 = true := by decide +kernel
theorem part701881 : scan (.fork 59 deck) 1 7 4 f701881 5 25675 57652 = true := by decide +kernel
theorem part701882 : scan (.fork 59 deck) 1 7 4 f701882 5 35675 57653 = true := by decide +kernel
theorem part701883 : scan (.fork 59 deck) 1 7 4 f701883 5 45675 57654 = true := by decide +kernel
theorem part701884 : scan (.fork 59 deck) 1 7 4 f701884 5 55675 57655 = true := by decide +kernel
theorem part701885 : scan (.fork 59 deck) 1 7 4 f701885 5 65675 57656 = true := by decide +kernel
theorem part36941 : scan (.fork 59 deck) 1 7 5 f36941 4 5675 5765 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part701880
  · apply takeCell
    · decide +kernel
    · exact part701881
  · apply takeCell
    · decide +kernel
    · exact part701882
  · apply takeCell
    · decide +kernel
    · exact part701883
  · apply takeCell
    · decide +kernel
    · exact part701884
  · apply takeCell
    · decide +kernel
    · exact part701885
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

theorem part36942 : scan (.fork 59 deck) 1 7 5 f36942 4 6675 5766 = true := by decide +kernel
theorem part701920 : scan (.fork 59 deck) 1 7 4 f701920 5 37675 57673 = true := by decide +kernel
theorem part701922 : scan (.fork 59 deck) 1 7 4 f701922 5 57675 57675 = true := by decide +kernel
theorem part701923 : scan (.fork 59 deck) 1 7 4 f701923 5 67675 57676 = true := by decide +kernel
theorem part701926 : scan (.fork 59 deck) 1 7 4 f701926 5 97675 57679 = true := by decide +kernel
theorem part701927 : scan (.fork 59 deck) 1 7 4 f701927 5 107675 57680 = true := by decide +kernel
theorem part36943 : scan (.fork 59 deck) 1 7 5 f36943 4 7675 5767 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part701920
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part701922
  · apply takeCell
    · decide +kernel
    · exact part701923
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part701926
  · apply takeCell
    · decide +kernel
    · exact part701927
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36944 : scan (.fork 59 deck) 1 7 5 f36944 4 8675 5768 = true := by decide +kernel
theorem part36945 : scan (.fork 59 deck) 1 7 5 f36945 4 9675 5769 = true := by decide +kernel
theorem part36946 : scan (.fork 59 deck) 1 7 5 f36946 4 10675 5770 = true := by decide +kernel
theorem part36947 : scan (.fork 59 deck) 1 7 5 f36947 4 11675 5771 = true := by decide +kernel
theorem part36948 : scan (.fork 59 deck) 1 7 5 f36948 4 12675 5772 = true := by decide +kernel
theorem part36949 : scan (.fork 59 deck) 1 7 5 f36949 4 13675 5773 = true := by decide +kernel
theorem part1944 : scan (.fork 59 deck) 1 7 6 f1944 3 675 576 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36940
  · apply takeCell
    · decide +kernel
    · exact part36941
  · apply takeCell
    · decide +kernel
    · exact part36942
  · apply takeCell
    · decide +kernel
    · exact part36943
  · apply takeCell
    · decide +kernel
    · exact part36944
  · apply takeCell
    · decide +kernel
    · exact part36945
  · apply takeCell
    · decide +kernel
    · exact part36946
  · apply takeCell
    · decide +kernel
    · exact part36947
  · apply takeCell
    · decide +kernel
    · exact part36948
  · apply takeCell
    · decide +kernel
    · exact part36949
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36960 : scan (.fork 59 deck) 1 7 5 f36960 4 5775 5775 = true := by decide +kernel
theorem part36961 : scan (.fork 59 deck) 1 7 5 f36961 4 6775 5776 = true := by decide +kernel
theorem part36962 : scan (.fork 59 deck) 1 7 5 f36962 4 7775 5777 = true := by decide +kernel
theorem part36966 : scan (.fork 59 deck) 1 7 5 f36966 4 11775 5781 = true := by decide +kernel
theorem part36969 : scan (.fork 59 deck) 1 7 5 f36969 4 14775 5784 = true := by decide +kernel
theorem part1945 : scan (.fork 59 deck) 1 7 6 f1945 3 775 577 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36960
  · apply takeCell
    · decide +kernel
    · exact part36961
  · apply takeCell
    · decide +kernel
    · exact part36962
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36966
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36969
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36979 : scan (.fork 59 deck) 1 7 5 f36979 4 5875 5785 = true := by decide +kernel
theorem part36980 : scan (.fork 59 deck) 1 7 5 f36980 4 6875 5786 = true := by decide +kernel
theorem part702640 : scan (.fork 59 deck) 1 7 4 f702640 5 17875 57871 = true := by decide +kernel
theorem part702641 : scan (.fork 59 deck) 1 7 4 f702641 5 27875 57872 = true := by decide +kernel
theorem part702642 : scan (.fork 59 deck) 1 7 4 f702642 5 37875 57873 = true := by decide +kernel
theorem part702645 : scan (.fork 59 deck) 1 7 4 f702645 5 67875 57876 = true := by decide +kernel
theorem part702648 : scan (.fork 59 deck) 1 7 4 f702648 5 97875 57879 = true := by decide +kernel
theorem part702649 : scan (.fork 59 deck) 1 7 4 f702649 5 107875 57880 = true := by decide +kernel
theorem part36981 : scan (.fork 59 deck) 1 7 5 f36981 4 7875 5787 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part702640
  · apply takeCell
    · decide +kernel
    · exact part702641
  · apply takeCell
    · decide +kernel
    · exact part702642
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part702645
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part702648
  · apply takeCell
    · decide +kernel
    · exact part702649
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36982 : scan (.fork 59 deck) 1 7 5 f36982 4 8875 5788 = true := by decide +kernel
theorem part36983 : scan (.fork 59 deck) 1 7 5 f36983 4 9875 5789 = true := by decide +kernel
theorem part36985 : scan (.fork 59 deck) 1 7 5 f36985 4 11875 5791 = true := by decide +kernel
theorem part36986 : scan (.fork 59 deck) 1 7 5 f36986 4 12875 5792 = true := by decide +kernel
theorem part36987 : scan (.fork 59 deck) 1 7 5 f36987 4 13875 5793 = true := by decide +kernel
theorem part702800 : scan (.fork 59 deck) 1 7 4 f702800 5 105875 57959 = true := by decide +kernel
theorem part702801 : scan (.fork 59 deck) 1 7 4 f702801 5 115875 57960 = true := by decide +kernel
theorem part702804 : scan (.fork 59 deck) 1 7 4 f702804 5 145875 57963 = true := by decide +kernel
theorem part702805 : scan (.fork 59 deck) 1 7 4 f702805 5 155875 57964 = true := by decide +kernel
theorem part702806 : scan (.fork 59 deck) 1 7 4 f702806 5 165875 57965 = true := by decide +kernel
theorem part702808 : scan (.fork 59 deck) 1 7 4 f702808 5 185875 57967 = true := by decide +kernel
theorem part36989 : scan (.fork 59 deck) 1 7 5 f36989 4 15875 5795 = true := by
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
    · exact part702800
  · apply takeCell
    · decide +kernel
    · exact part702801
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part702804
  · apply takeCell
    · decide +kernel
    · exact part702805
  · apply takeCell
    · decide +kernel
    · exact part702806
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part702808
  · decide +kernel

theorem part1946 : scan (.fork 59 deck) 1 7 6 f1946 3 875 578 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36979
  · apply takeCell
    · decide +kernel
    · exact part36980
  · apply takeCell
    · decide +kernel
    · exact part36981
  · apply takeCell
    · decide +kernel
    · exact part36982
  · apply takeCell
    · decide +kernel
    · exact part36983
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36985
  · apply takeCell
    · decide +kernel
    · exact part36986
  · apply takeCell
    · decide +kernel
    · exact part36987
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36989
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part36999 : scan (.fork 59 deck) 1 7 5 f36999 4 6975 5796 = true := by decide +kernel
theorem part37000 : scan (.fork 59 deck) 1 7 5 f37000 4 7975 5797 = true := by decide +kernel
theorem part37001 : scan (.fork 59 deck) 1 7 5 f37001 4 8975 5798 = true := by decide +kernel
theorem part703041 : scan (.fork 59 deck) 1 7 4 f703041 5 39975 57993 = true := by decide +kernel
theorem part703042 : scan (.fork 59 deck) 1 7 4 f703042 5 49975 57994 = true := by decide +kernel
theorem part703045 : scan (.fork 59 deck) 1 7 4 f703045 5 79975 57997 = true := by decide +kernel
theorem part703046 : scan (.fork 59 deck) 1 7 4 f703046 5 89975 57998 = true := by decide +kernel
theorem part703047 : scan (.fork 59 deck) 1 7 4 f703047 5 99975 57999 = true := by decide +kernel
theorem part37002 : scan (.fork 59 deck) 1 7 5 f37002 4 9975 5799 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part703041
  · apply takeCell
    · decide +kernel
    · exact part703042
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part703045
  · apply takeCell
    · decide +kernel
    · exact part703046
  · apply takeCell
    · decide +kernel
    · exact part703047
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part703061 : scan (.fork 59 deck) 1 7 4 f703061 5 50975 58004 = true := by decide +kernel
theorem part703063 : scan (.fork 59 deck) 1 7 4 f703063 5 70975 58006 = true := by decide +kernel
theorem part703064 : scan (.fork 59 deck) 1 7 4 f703064 5 80975 58007 = true := by decide +kernel
theorem part703066 : scan (.fork 59 deck) 1 7 4 f703066 5 100975 58009 = true := by decide +kernel
theorem part703067 : scan (.fork 59 deck) 1 7 4 f703067 5 110975 58010 = true := by decide +kernel
theorem part703068 : scan (.fork 59 deck) 1 7 4 f703068 5 120975 58011 = true := by decide +kernel
theorem part37003 : scan (.fork 59 deck) 1 7 5 f37003 4 10975 5800 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part703061
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part703063
  · apply takeCell
    · decide +kernel
    · exact part703064
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part703066
  · apply takeCell
    · decide +kernel
    · exact part703067
  · apply takeCell
    · decide +kernel
    · exact part703068
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part37004 : scan (.fork 59 deck) 1 7 5 f37004 4 11975 5801 = true := by decide +kernel
theorem part37005 : scan (.fork 59 deck) 1 7 5 f37005 4 12975 5802 = true := by decide +kernel
theorem part37006 : scan (.fork 59 deck) 1 7 5 f37006 4 13975 5803 = true := by decide +kernel
theorem part37007 : scan (.fork 59 deck) 1 7 5 f37007 4 14975 5804 = true := by decide +kernel
theorem part703161 : scan (.fork 59 deck) 1 7 4 f703161 5 105975 58059 = true := by decide +kernel
theorem part703162 : scan (.fork 59 deck) 1 7 4 f703162 5 115975 58060 = true := by decide +kernel
theorem part703163 : scan (.fork 59 deck) 1 7 4 f703163 5 125975 58061 = true := by decide +kernel
theorem part703164 : scan (.fork 59 deck) 1 7 4 f703164 5 135975 58062 = true := by decide +kernel
theorem part703167 : scan (.fork 59 deck) 1 7 4 f703167 5 165975 58065 = true := by decide +kernel
theorem part703168 : scan (.fork 59 deck) 1 7 4 f703168 5 175975 58066 = true := by decide +kernel
theorem part37008 : scan (.fork 59 deck) 1 7 5 f37008 4 15975 5805 = true := by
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
    · exact part703161
  · apply takeCell
    · decide +kernel
    · exact part703162
  · apply takeCell
    · decide +kernel
    · exact part703163
  · apply takeCell
    · decide +kernel
    · exact part703164
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part703167
  · apply takeCell
    · decide +kernel
    · exact part703168
  · decide +kernel
  · decide +kernel

theorem part37009 : scan (.fork 59 deck) 1 7 5 f37009 4 16975 5806 = true := by decide +kernel
theorem part37010 : scan (.fork 59 deck) 1 7 5 f37010 4 17975 5807 = true := by decide +kernel
theorem part1947 : scan (.fork 59 deck) 1 7 6 f1947 3 975 579 = true := by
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
    · exact part36999
  · apply takeCell
    · decide +kernel
    · exact part37000
  · apply takeCell
    · decide +kernel
    · exact part37001
  · apply takeCell
    · decide +kernel
    · exact part37002
  · apply takeCell
    · decide +kernel
    · exact part37003
  · apply takeCell
    · decide +kernel
    · exact part37004
  · apply takeCell
    · decide +kernel
    · exact part37005
  · apply takeCell
    · decide +kernel
    · exact part37006
  · apply takeCell
    · decide +kernel
    · exact part37007
  · apply takeCell
    · decide +kernel
    · exact part37008
  · apply takeCell
    · decide +kernel
    · exact part37009
  · apply takeCell
    · decide +kernel
    · exact part37010
  · decide +kernel

theorem part37020 : scan (.fork 59 deck) 1 7 5 f37020 4 9075 5808 = true := by decide +kernel
theorem part703406 : scan (.fork 59 deck) 1 7 4 f703406 5 80075 58097 = true := by decide +kernel
theorem part703408 : scan (.fork 59 deck) 1 7 4 f703408 5 100075 58099 = true := by decide +kernel
theorem part703409 : scan (.fork 59 deck) 1 7 4 f703409 5 110075 58100 = true := by decide +kernel
theorem part703410 : scan (.fork 59 deck) 1 7 4 f703410 5 120075 58101 = true := by decide +kernel
theorem part37021 : scan (.fork 59 deck) 1 7 5 f37021 4 10075 5809 = true := by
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
    · exact part703406
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part703408
  · apply takeCell
    · decide +kernel
    · exact part703409
  · apply takeCell
    · decide +kernel
    · exact part703410
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part37022 : scan (.fork 59 deck) 1 7 5 f37022 4 11075 5810 = true := by decide +kernel
theorem part37023 : scan (.fork 59 deck) 1 7 5 f37023 4 12075 5811 = true := by decide +kernel
theorem part37024 : scan (.fork 59 deck) 1 7 5 f37024 4 13075 5812 = true := by decide +kernel
theorem part37025 : scan (.fork 59 deck) 1 7 5 f37025 4 14075 5813 = true := by decide +kernel
theorem part37027 : scan (.fork 59 deck) 1 7 5 f37027 4 16075 5815 = true := by decide +kernel
theorem part37028 : scan (.fork 59 deck) 1 7 5 f37028 4 17075 5816 = true := by decide +kernel
theorem part37029 : scan (.fork 59 deck) 1 7 5 f37029 4 18075 5817 = true := by decide +kernel
theorem part1948 : scan (.fork 59 deck) 1 7 6 f1948 3 1075 580 = true := by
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
    · exact part37020
  · apply takeCell
    · decide +kernel
    · exact part37021
  · apply takeCell
    · decide +kernel
    · exact part37022
  · apply takeCell
    · decide +kernel
    · exact part37023
  · apply takeCell
    · decide +kernel
    · exact part37024
  · apply takeCell
    · decide +kernel
    · exact part37025
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37027
  · apply takeCell
    · decide +kernel
    · exact part37028
  · apply takeCell
    · decide +kernel
    · exact part37029
  · decide +kernel

theorem part102 : scan (.fork 59 deck) 1 7 7 f102 2 75 57 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1938
  · apply takeCell
    · decide +kernel
    · exact part1939
  · apply takeCell
    · decide +kernel
    · exact part1940
  · apply takeCell
    · decide +kernel
    · exact part1941
  · apply takeCell
    · decide +kernel
    · exact part1942
  · apply takeCell
    · decide +kernel
    · exact part1943
  · apply takeCell
    · decide +kernel
    · exact part1944
  · apply takeCell
    · decide +kernel
    · exact part1945
  · apply takeCell
    · decide +kernel
    · exact part1946
  · apply takeCell
    · decide +kernel
    · exact part1947
  · apply takeCell
    · decide +kernel
    · exact part1948
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part37241 : scan (.fork 59 deck) 1 7 5 f37241 4 1385 5831 = true := by decide +kernel
theorem part37243 : scan (.fork 59 deck) 1 7 5 f37243 4 3385 5833 = true := by decide +kernel
theorem part37244 : scan (.fork 59 deck) 1 7 5 f37244 4 4385 5834 = true := by decide +kernel
theorem part37245 : scan (.fork 59 deck) 1 7 5 f37245 4 5385 5835 = true := by decide +kernel
theorem part37247 : scan (.fork 59 deck) 1 7 5 f37247 4 7385 5837 = true := by decide +kernel
theorem part1960 : scan (.fork 59 deck) 1 7 6 f1960 3 385 583 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37241
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37243
  · apply takeCell
    · decide +kernel
    · exact part37244
  · apply takeCell
    · decide +kernel
    · exact part37245
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37247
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

theorem part1961 : scan (.fork 59 deck) 1 7 6 f1961 3 485 584 = true := by decide +kernel
theorem part1962 : scan (.fork 59 deck) 1 7 6 f1962 3 585 585 = true := by decide +kernel
theorem part1963 : scan (.fork 59 deck) 1 7 6 f1963 3 685 586 = true := by decide +kernel
theorem part37323 : scan (.fork 59 deck) 1 7 5 f37323 4 7785 5877 = true := by decide +kernel
theorem part37324 : scan (.fork 59 deck) 1 7 5 f37324 4 8785 5878 = true := by decide +kernel
theorem part37325 : scan (.fork 59 deck) 1 7 5 f37325 4 9785 5879 = true := by decide +kernel
theorem part37327 : scan (.fork 59 deck) 1 7 5 f37327 4 11785 5881 = true := by decide +kernel
theorem part37328 : scan (.fork 59 deck) 1 7 5 f37328 4 12785 5882 = true := by decide +kernel
theorem part37329 : scan (.fork 59 deck) 1 7 5 f37329 4 13785 5883 = true := by decide +kernel
theorem part1964 : scan (.fork 59 deck) 1 7 6 f1964 3 785 587 = true := by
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
    · exact part37323
  · apply takeCell
    · decide +kernel
    · exact part37324
  · apply takeCell
    · decide +kernel
    · exact part37325
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37327
  · apply takeCell
    · decide +kernel
    · exact part37328
  · apply takeCell
    · decide +kernel
    · exact part37329
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part37341 : scan (.fork 59 deck) 1 7 5 f37341 4 6885 5886 = true := by decide +kernel
theorem part37342 : scan (.fork 59 deck) 1 7 5 f37342 4 7885 5887 = true := by decide +kernel
theorem part37344 : scan (.fork 59 deck) 1 7 5 f37344 4 9885 5889 = true := by decide +kernel
theorem part37345 : scan (.fork 59 deck) 1 7 5 f37345 4 10885 5890 = true := by decide +kernel
theorem part1965 : scan (.fork 59 deck) 1 7 6 f1965 3 885 588 = true := by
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
    · exact part37341
  · apply takeCell
    · decide +kernel
    · exact part37342
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37344
  · apply takeCell
    · decide +kernel
    · exact part37345
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1968 : scan (.fork 59 deck) 1 7 6 f1968 3 1185 591 = true := by decide +kernel
theorem part1969 : scan (.fork 59 deck) 1 7 6 f1969 3 1285 592 = true := by decide +kernel
theorem part1970 : scan (.fork 59 deck) 1 7 6 f1970 3 1385 593 = true := by decide +kernel
theorem part103 : scan (.fork 59 deck) 1 7 7 f103 2 85 58 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1960
  · apply takeCell
    · decide +kernel
    · exact part1961
  · apply takeCell
    · decide +kernel
    · exact part1962
  · apply takeCell
    · decide +kernel
    · exact part1963
  · apply takeCell
    · decide +kernel
    · exact part1964
  · apply takeCell
    · decide +kernel
    · exact part1965
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1968
  · apply takeCell
    · decide +kernel
    · exact part1969
  · apply takeCell
    · decide +kernel
    · exact part1970
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1978 : scan (.fork 59 deck) 1 7 6 f1978 3 295 592 = true := by decide +kernel
theorem part37602 : scan (.fork 59 deck) 1 7 5 f37602 4 1395 5931 = true := by decide +kernel
theorem part37603 : scan (.fork 59 deck) 1 7 5 f37603 4 2395 5932 = true := by decide +kernel
theorem part37606 : scan (.fork 59 deck) 1 7 5 f37606 4 5395 5935 = true := by decide +kernel
theorem part37607 : scan (.fork 59 deck) 1 7 5 f37607 4 6395 5936 = true := by decide +kernel
theorem part37610 : scan (.fork 59 deck) 1 7 5 f37610 4 9395 5939 = true := by decide +kernel
theorem part37611 : scan (.fork 59 deck) 1 7 5 f37611 4 10395 5940 = true := by decide +kernel
theorem part37612 : scan (.fork 59 deck) 1 7 5 f37612 4 11395 5941 = true := by decide +kernel
theorem part37614 : scan (.fork 59 deck) 1 7 5 f37614 4 13395 5943 = true := by decide +kernel
theorem part37616 : scan (.fork 59 deck) 1 7 5 f37616 4 15395 5945 = true := by decide +kernel
theorem part1979 : scan (.fork 59 deck) 1 7 6 f1979 3 395 593 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37602
  · apply takeCell
    · decide +kernel
    · exact part37603
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37606
  · apply takeCell
    · decide +kernel
    · exact part37607
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37610
  · apply takeCell
    · decide +kernel
    · exact part37611
  · apply takeCell
    · decide +kernel
    · exact part37612
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37614
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37616
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part37620 : scan (.fork 59 deck) 1 7 5 f37620 4 495 5940 = true := by decide +kernel
theorem part37622 : scan (.fork 59 deck) 1 7 5 f37622 4 2495 5942 = true := by decide +kernel
theorem part37627 : scan (.fork 59 deck) 1 7 5 f37627 4 7495 5947 = true := by decide +kernel
theorem part37628 : scan (.fork 59 deck) 1 7 5 f37628 4 8495 5948 = true := by decide +kernel
theorem part37636 : scan (.fork 59 deck) 1 7 5 f37636 4 16495 5956 = true := by decide +kernel
theorem part1980 : scan (.fork 59 deck) 1 7 6 f1980 3 495 594 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part37620
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37622
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37627
  · apply takeCell
    · decide +kernel
    · exact part37628
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37636
  · decide +kernel
  · decide +kernel

theorem part37640 : scan (.fork 59 deck) 1 7 5 f37640 4 1595 5951 = true := by decide +kernel
theorem part37641 : scan (.fork 59 deck) 1 7 5 f37641 4 2595 5952 = true := by decide +kernel
theorem part37644 : scan (.fork 59 deck) 1 7 5 f37644 4 5595 5955 = true := by decide +kernel
theorem part37645 : scan (.fork 59 deck) 1 7 5 f37645 4 6595 5956 = true := by decide +kernel
theorem part37648 : scan (.fork 59 deck) 1 7 5 f37648 4 9595 5959 = true := by decide +kernel
theorem part715331 : scan (.fork 59 deck) 1 7 4 f715331 5 10595 59600 = true := by decide +kernel
theorem part715332 : scan (.fork 59 deck) 1 7 4 f715332 5 20595 59601 = true := by decide +kernel
theorem part715335 : scan (.fork 59 deck) 1 7 4 f715335 5 50595 59604 = true := by decide +kernel
theorem part715336 : scan (.fork 59 deck) 1 7 4 f715336 5 60595 59605 = true := by decide +kernel
theorem part715340 : scan (.fork 59 deck) 1 7 4 f715340 5 100595 59609 = true := by decide +kernel
theorem part715341 : scan (.fork 59 deck) 1 7 4 f715341 5 110595 59610 = true := by decide +kernel
theorem part715342 : scan (.fork 59 deck) 1 7 4 f715342 5 120595 59611 = true := by decide +kernel
theorem part715344 : scan (.fork 59 deck) 1 7 4 f715344 5 140595 59613 = true := by decide +kernel
theorem part37649 : scan (.fork 59 deck) 1 7 5 f37649 4 10595 5960 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part715331
  · apply takeCell
    · decide +kernel
    · exact part715332
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part715335
  · apply takeCell
    · decide +kernel
    · exact part715336
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part715340
  · apply takeCell
    · decide +kernel
    · exact part715341
  · apply takeCell
    · decide +kernel
    · exact part715342
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part715344
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part37650 : scan (.fork 59 deck) 1 7 5 f37650 4 11595 5961 = true := by decide +kernel
theorem part37653 : scan (.fork 59 deck) 1 7 5 f37653 4 14595 5964 = true := by decide +kernel
theorem part37657 : scan (.fork 59 deck) 1 7 5 f37657 4 18595 5968 = true := by decide +kernel
theorem part1981 : scan (.fork 59 deck) 1 7 6 f1981 3 595 595 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37640
  · apply takeCell
    · decide +kernel
    · exact part37641
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37644
  · apply takeCell
    · decide +kernel
    · exact part37645
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37648
  · apply takeCell
    · decide +kernel
    · exact part37649
  · apply takeCell
    · decide +kernel
    · exact part37650
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37653
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37657

theorem part1982 : scan (.fork 59 deck) 1 7 6 f1982 3 695 596 = true := by decide +kernel
theorem part1983 : scan (.fork 59 deck) 1 7 6 f1983 3 795 597 = true := by decide +kernel
theorem part1984 : scan (.fork 59 deck) 1 7 6 f1984 3 895 598 = true := by decide +kernel
theorem part37715 : scan (.fork 59 deck) 1 7 5 f37715 4 995 5990 = true := by decide +kernel
theorem part37716 : scan (.fork 59 deck) 1 7 5 f37716 4 1995 5991 = true := by decide +kernel
theorem part37717 : scan (.fork 59 deck) 1 7 5 f37717 4 2995 5992 = true := by decide +kernel
theorem part37718 : scan (.fork 59 deck) 1 7 5 f37718 4 3995 5993 = true := by decide +kernel
theorem part37719 : scan (.fork 59 deck) 1 7 5 f37719 4 4995 5994 = true := by decide +kernel
theorem part716680 : scan (.fork 59 deck) 1 7 4 f716680 5 5995 59950 = true := by decide +kernel
theorem part716685 : scan (.fork 59 deck) 1 7 4 f716685 5 55995 59955 = true := by decide +kernel
theorem part716688 : scan (.fork 59 deck) 1 7 4 f716688 5 85995 59958 = true := by decide +kernel
theorem part716689 : scan (.fork 59 deck) 1 7 4 f716689 5 95995 59959 = true := by decide +kernel
theorem part716692 : scan (.fork 59 deck) 1 7 4 f716692 5 125995 59962 = true := by decide +kernel
theorem part716693 : scan (.fork 59 deck) 1 7 4 f716693 5 135995 59963 = true := by decide +kernel
theorem part716694 : scan (.fork 59 deck) 1 7 4 f716694 5 145995 59964 = true := by decide +kernel
theorem part716697 : scan (.fork 59 deck) 1 7 4 f716697 5 175995 59967 = true := by decide +kernel
theorem part37720 : scan (.fork 59 deck) 1 7 5 f37720 4 5995 5995 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part716680
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part716685
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part716688
  · apply takeCell
    · decide +kernel
    · exact part716689
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part716692
  · apply takeCell
    · decide +kernel
    · exact part716693
  · apply takeCell
    · decide +kernel
    · exact part716694
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part716697
  · decide +kernel

theorem part37721 : scan (.fork 59 deck) 1 7 5 f37721 4 6995 5996 = true := by decide +kernel
theorem part37723 : scan (.fork 59 deck) 1 7 5 f37723 4 8995 5998 = true := by decide +kernel
theorem part716756 : scan (.fork 59 deck) 1 7 4 f716756 5 9995 59990 = true := by decide +kernel
theorem part716760 : scan (.fork 59 deck) 1 7 4 f716760 5 49995 59994 = true := by decide +kernel
theorem part716761 : scan (.fork 59 deck) 1 7 4 f716761 5 59995 59995 = true := by decide +kernel
theorem part716765 : scan (.fork 59 deck) 1 7 4 f716765 5 99995 59999 = true := by decide +kernel
theorem part716773 : scan (.fork 59 deck) 1 7 4 f716773 5 179995 60007 = true := by decide +kernel
theorem part37724 : scan (.fork 59 deck) 1 7 5 f37724 4 9995 5999 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part716756
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part716760
  · apply takeCell
    · decide +kernel
    · exact part716761
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part716765
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part716773
  · decide +kernel

theorem part37725 : scan (.fork 59 deck) 1 7 5 f37725 4 10995 6000 = true := by decide +kernel
theorem part37726 : scan (.fork 59 deck) 1 7 5 f37726 4 11995 6001 = true := by decide +kernel
theorem part37729 : scan (.fork 59 deck) 1 7 5 f37729 4 14995 6004 = true := by decide +kernel
theorem part37730 : scan (.fork 59 deck) 1 7 5 f37730 4 15995 6005 = true := by decide +kernel
theorem part37732 : scan (.fork 59 deck) 1 7 5 f37732 4 17995 6007 = true := by decide +kernel
theorem part37733 : scan (.fork 59 deck) 1 7 5 f37733 4 18995 6008 = true := by decide +kernel
theorem part1985 : scan (.fork 59 deck) 1 7 6 f1985 3 995 599 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part37715
  · apply takeCell
    · decide +kernel
    · exact part37716
  · apply takeCell
    · decide +kernel
    · exact part37717
  · apply takeCell
    · decide +kernel
    · exact part37718
  · apply takeCell
    · decide +kernel
    · exact part37719
  · apply takeCell
    · decide +kernel
    · exact part37720
  · apply takeCell
    · decide +kernel
    · exact part37721
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37723
  · apply takeCell
    · decide +kernel
    · exact part37724
  · apply takeCell
    · decide +kernel
    · exact part37725
  · apply takeCell
    · decide +kernel
    · exact part37726
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37729
  · apply takeCell
    · decide +kernel
    · exact part37730
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37732
  · apply takeCell
    · decide +kernel
    · exact part37733

theorem part37735 : scan (.fork 59 deck) 1 7 5 f37735 4 2095 6001 = true := by decide +kernel
theorem part37736 : scan (.fork 59 deck) 1 7 5 f37736 4 3095 6002 = true := by decide +kernel
theorem part37737 : scan (.fork 59 deck) 1 7 5 f37737 4 4095 6003 = true := by decide +kernel
theorem part37740 : scan (.fork 59 deck) 1 7 5 f37740 4 7095 6006 = true := by decide +kernel
theorem part37741 : scan (.fork 59 deck) 1 7 5 f37741 4 8095 6007 = true := by decide +kernel
theorem part37744 : scan (.fork 59 deck) 1 7 5 f37744 4 11095 6010 = true := by decide +kernel
theorem part37745 : scan (.fork 59 deck) 1 7 5 f37745 4 12095 6011 = true := by decide +kernel
theorem part37748 : scan (.fork 59 deck) 1 7 5 f37748 4 15095 6014 = true := by decide +kernel
theorem part37752 : scan (.fork 59 deck) 1 7 5 f37752 4 19095 6018 = true := by decide +kernel
theorem part1986 : scan (.fork 59 deck) 1 7 6 f1986 3 1095 600 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37735
  · apply takeCell
    · decide +kernel
    · exact part37736
  · apply takeCell
    · decide +kernel
    · exact part37737
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37740
  · apply takeCell
    · decide +kernel
    · exact part37741
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37744
  · apply takeCell
    · decide +kernel
    · exact part37745
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37748
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37752

theorem part37757 : scan (.fork 59 deck) 1 7 5 f37757 4 5195 6014 = true := by decide +kernel
theorem part37758 : scan (.fork 59 deck) 1 7 5 f37758 4 6195 6015 = true := by decide +kernel
theorem part37760 : scan (.fork 59 deck) 1 7 5 f37760 4 8195 6017 = true := by decide +kernel
theorem part37761 : scan (.fork 59 deck) 1 7 5 f37761 4 9195 6018 = true := by decide +kernel
theorem part37762 : scan (.fork 59 deck) 1 7 5 f37762 4 10195 6019 = true := by decide +kernel
theorem part37763 : scan (.fork 59 deck) 1 7 5 f37763 4 11195 6020 = true := by decide +kernel
theorem part37765 : scan (.fork 59 deck) 1 7 5 f37765 4 13195 6022 = true := by decide +kernel
theorem part1987 : scan (.fork 59 deck) 1 7 6 f1987 3 1195 601 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37757
  · apply takeCell
    · decide +kernel
    · exact part37758
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37760
  · apply takeCell
    · decide +kernel
    · exact part37761
  · apply takeCell
    · decide +kernel
    · exact part37762
  · apply takeCell
    · decide +kernel
    · exact part37763
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37765
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1988 : scan (.fork 59 deck) 1 7 6 f1988 3 1295 602 = true := by decide +kernel
theorem part37792 : scan (.fork 59 deck) 1 7 5 f37792 4 2395 6031 = true := by decide +kernel
theorem part37800 : scan (.fork 59 deck) 1 7 5 f37800 4 10395 6039 = true := by decide +kernel
theorem part37801 : scan (.fork 59 deck) 1 7 5 f37801 4 11395 6040 = true := by decide +kernel
theorem part37803 : scan (.fork 59 deck) 1 7 5 f37803 4 13395 6042 = true := by decide +kernel
theorem part37805 : scan (.fork 59 deck) 1 7 5 f37805 4 15395 6044 = true := by decide +kernel
theorem part37809 : scan (.fork 59 deck) 1 7 5 f37809 4 19395 6048 = true := by decide +kernel
theorem part1989 : scan (.fork 59 deck) 1 7 6 f1989 3 1395 603 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37792
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37800
  · apply takeCell
    · decide +kernel
    · exact part37801
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37803
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37805
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37809

theorem part37812 : scan (.fork 59 deck) 1 7 5 f37812 4 3495 6042 = true := by decide +kernel
theorem part37820 : scan (.fork 59 deck) 1 7 5 f37820 4 11495 6050 = true := by decide +kernel
theorem part37824 : scan (.fork 59 deck) 1 7 5 f37824 4 15495 6054 = true := by decide +kernel
theorem part1990 : scan (.fork 59 deck) 1 7 6 f1990 3 1495 604 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37812
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37820
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37824
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1991 : scan (.fork 59 deck) 1 7 6 f1991 3 1595 605 = true := by decide +kernel
theorem part37879 : scan (.fork 59 deck) 1 7 5 f37879 4 13795 6082 = true := by decide +kernel
theorem part37880 : scan (.fork 59 deck) 1 7 5 f37880 4 14795 6083 = true := by decide +kernel
theorem part37881 : scan (.fork 59 deck) 1 7 5 f37881 4 15795 6084 = true := by decide +kernel
theorem part37884 : scan (.fork 59 deck) 1 7 5 f37884 4 18795 6087 = true := by decide +kernel
theorem part37885 : scan (.fork 59 deck) 1 7 5 f37885 4 19795 6088 = true := by decide +kernel
theorem part1993 : scan (.fork 59 deck) 1 7 6 f1993 3 1795 607 = true := by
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
    · exact part37879
  · apply takeCell
    · decide +kernel
    · exact part37880
  · apply takeCell
    · decide +kernel
    · exact part37881
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37884
  · apply takeCell
    · decide +kernel
    · exact part37885

theorem part37888 : scan (.fork 59 deck) 1 7 5 f37888 4 3895 6082 = true := by decide +kernel
theorem part37892 : scan (.fork 59 deck) 1 7 5 f37892 4 7895 6086 = true := by decide +kernel
theorem part37895 : scan (.fork 59 deck) 1 7 5 f37895 4 10895 6089 = true := by decide +kernel
theorem part37896 : scan (.fork 59 deck) 1 7 5 f37896 4 11895 6090 = true := by decide +kernel
theorem part37897 : scan (.fork 59 deck) 1 7 5 f37897 4 12895 6091 = true := by decide +kernel
theorem part37900 : scan (.fork 59 deck) 1 7 5 f37900 4 15895 6094 = true := by decide +kernel
theorem part37904 : scan (.fork 59 deck) 1 7 5 f37904 4 19895 6098 = true := by decide +kernel
theorem part1994 : scan (.fork 59 deck) 1 7 6 f1994 3 1895 608 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37888
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37892
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37895
  · apply takeCell
    · decide +kernel
    · exact part37896
  · apply takeCell
    · decide +kernel
    · exact part37897
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37900
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37904

theorem part104 : scan (.fork 59 deck) 1 7 7 f104 2 95 59 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1978
  · apply takeCell
    · decide +kernel
    · exact part1979
  · apply takeCell
    · decide +kernel
    · exact part1980
  · apply takeCell
    · decide +kernel
    · exact part1981
  · apply takeCell
    · decide +kernel
    · exact part1982
  · apply takeCell
    · decide +kernel
    · exact part1983
  · apply takeCell
    · decide +kernel
    · exact part1984
  · apply takeCell
    · decide +kernel
    · exact part1985
  · apply takeCell
    · decide +kernel
    · exact part1986
  · apply takeCell
    · decide +kernel
    · exact part1987
  · apply takeCell
    · decide +kernel
    · exact part1988
  · apply takeCell
    · decide +kernel
    · exact part1989
  · apply takeCell
    · decide +kernel
    · exact part1990
  · apply takeCell
    · decide +kernel
    · exact part1991
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1993
  · apply takeCell
    · decide +kernel
    · exact part1994

theorem part1996 : scan (.fork 59 deck) 1 7 6 f1996 3 205 601 = true := by decide +kernel
theorem part1997 : scan (.fork 59 deck) 1 7 6 f1997 3 305 602 = true := by decide +kernel
theorem part1998 : scan (.fork 59 deck) 1 7 6 f1998 3 405 603 = true := by decide +kernel
theorem part2000 : scan (.fork 59 deck) 1 7 6 f2000 3 605 605 = true := by decide +kernel
theorem part2001 : scan (.fork 59 deck) 1 7 6 f2001 3 705 606 = true := by decide +kernel
theorem part2002 : scan (.fork 59 deck) 1 7 6 f2002 3 805 607 = true := by decide +kernel
theorem part2003 : scan (.fork 59 deck) 1 7 6 f2003 3 905 608 = true := by decide +kernel
theorem part38081 : scan (.fork 59 deck) 1 7 5 f38081 4 6005 6095 = true := by decide +kernel
theorem part38082 : scan (.fork 59 deck) 1 7 5 f38082 4 7005 6096 = true := by decide +kernel
theorem part38083 : scan (.fork 59 deck) 1 7 5 f38083 4 8005 6097 = true := by decide +kernel
theorem part38084 : scan (.fork 59 deck) 1 7 5 f38084 4 9005 6098 = true := by decide +kernel
theorem part38085 : scan (.fork 59 deck) 1 7 5 f38085 4 10005 6099 = true := by decide +kernel
theorem part2004 : scan (.fork 59 deck) 1 7 6 f2004 3 1005 609 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part38081
  · apply takeCell
    · decide +kernel
    · exact part38082
  · apply takeCell
    · decide +kernel
    · exact part38083
  · apply takeCell
    · decide +kernel
    · exact part38084
  · apply takeCell
    · decide +kernel
    · exact part38085
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part38099 : scan (.fork 59 deck) 1 7 5 f38099 4 5105 6104 = true := by decide +kernel
theorem part38100 : scan (.fork 59 deck) 1 7 5 f38100 4 6105 6105 = true := by decide +kernel
theorem part38104 : scan (.fork 59 deck) 1 7 5 f38104 4 10105 6109 = true := by decide +kernel
theorem part38105 : scan (.fork 59 deck) 1 7 5 f38105 4 11105 6110 = true := by decide +kernel
theorem part38109 : scan (.fork 59 deck) 1 7 5 f38109 4 15105 6114 = true := by decide +kernel
theorem part38110 : scan (.fork 59 deck) 1 7 5 f38110 4 16105 6115 = true := by decide +kernel
theorem part2005 : scan (.fork 59 deck) 1 7 6 f2005 3 1105 610 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part38099
  · apply takeCell
    · decide +kernel
    · exact part38100
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part38104
  · apply takeCell
    · decide +kernel
    · exact part38105
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part38109
  · apply takeCell
    · decide +kernel
    · exact part38110
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2006 : scan (.fork 59 deck) 1 7 6 f2006 3 1205 611 = true := by decide +kernel
theorem part2007 : scan (.fork 59 deck) 1 7 6 f2007 3 1305 612 = true := by decide +kernel
theorem part2009 : scan (.fork 59 deck) 1 7 6 f2009 3 1505 614 = true := by decide +kernel
theorem part2010 : scan (.fork 59 deck) 1 7 6 f2010 3 1605 615 = true := by decide +kernel
theorem part2011 : scan (.fork 59 deck) 1 7 6 f2011 3 1705 616 = true := by decide +kernel
theorem part105 : scan (.fork 59 deck) 1 7 7 f105 2 105 60 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1996
  · apply takeCell
    · decide +kernel
    · exact part1997
  · apply takeCell
    · decide +kernel
    · exact part1998
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2000
  · apply takeCell
    · decide +kernel
    · exact part2001
  · apply takeCell
    · decide +kernel
    · exact part2002
  · apply takeCell
    · decide +kernel
    · exact part2003
  · apply takeCell
    · decide +kernel
    · exact part2004
  · apply takeCell
    · decide +kernel
    · exact part2005
  · apply takeCell
    · decide +kernel
    · exact part2006
  · apply takeCell
    · decide +kernel
    · exact part2007
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2009
  · apply takeCell
    · decide +kernel
    · exact part2010
  · apply takeCell
    · decide +kernel
    · exact part2011
  · decide +kernel
  · decide +kernel

theorem part2014 : scan (.fork 59 deck) 1 7 6 f2014 3 115 610 = true := by decide +kernel
theorem part2017 : scan (.fork 59 deck) 1 7 6 f2017 3 415 613 = true := by decide +kernel
theorem part2018 : scan (.fork 59 deck) 1 7 6 f2018 3 515 614 = true := by decide +kernel
theorem part2019 : scan (.fork 59 deck) 1 7 6 f2019 3 615 615 = true := by decide +kernel
theorem part2020 : scan (.fork 59 deck) 1 7 6 f2020 3 715 616 = true := by decide +kernel
theorem part2023 : scan (.fork 59 deck) 1 7 6 f2023 3 1015 619 = true := by decide +kernel
theorem part2024 : scan (.fork 59 deck) 1 7 6 f2024 3 1115 620 = true := by decide +kernel
theorem part2026 : scan (.fork 59 deck) 1 7 6 f2026 3 1315 622 = true := by decide +kernel
theorem part2027 : scan (.fork 59 deck) 1 7 6 f2027 3 1415 623 = true := by decide +kernel
theorem part2028 : scan (.fork 59 deck) 1 7 6 f2028 3 1515 624 = true := by decide +kernel
theorem part106 : scan (.fork 59 deck) 1 7 7 f106 2 115 61 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2014
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2017
  · apply takeCell
    · decide +kernel
    · exact part2018
  · apply takeCell
    · decide +kernel
    · exact part2019
  · apply takeCell
    · decide +kernel
    · exact part2020
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2023
  · apply takeCell
    · decide +kernel
    · exact part2024
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2026
  · apply takeCell
    · decide +kernel
    · exact part2027
  · apply takeCell
    · decide +kernel
    · exact part2028
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107 : scan (.fork 59 deck) 1 7 7 f107 2 125 62 = true := by decide +kernel
theorem part2059 : scan (.fork 59 deck) 1 7 6 f2059 3 835 637 = true := by decide +kernel
theorem part2065 : scan (.fork 59 deck) 1 7 6 f2065 3 1435 643 = true := by decide +kernel
theorem part39264 : scan (.fork 59 deck) 1 7 5 f39264 4 11535 6450 = true := by decide +kernel
theorem part39265 : scan (.fork 59 deck) 1 7 5 f39265 4 12535 6451 = true := by decide +kernel
theorem part39268 : scan (.fork 59 deck) 1 7 5 f39268 4 15535 6454 = true := by decide +kernel
theorem part39269 : scan (.fork 59 deck) 1 7 5 f39269 4 16535 6455 = true := by decide +kernel
theorem part39270 : scan (.fork 59 deck) 1 7 5 f39270 4 17535 6456 = true := by decide +kernel
theorem part2066 : scan (.fork 59 deck) 1 7 6 f2066 3 1535 644 = true := by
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
    · exact part39264
  · apply takeCell
    · decide +kernel
    · exact part39265
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39268
  · apply takeCell
    · decide +kernel
    · exact part39269
  · apply takeCell
    · decide +kernel
    · exact part39270
  · decide +kernel
  · decide +kernel

theorem part2067 : scan (.fork 59 deck) 1 7 6 f2067 3 1635 645 = true := by decide +kernel
theorem part2068 : scan (.fork 59 deck) 1 7 6 f2068 3 1735 646 = true := by decide +kernel
theorem part39320 : scan (.fork 59 deck) 1 7 5 f39320 4 10835 6479 = true := by decide +kernel
theorem part39321 : scan (.fork 59 deck) 1 7 5 f39321 4 11835 6480 = true := by decide +kernel
theorem part39324 : scan (.fork 59 deck) 1 7 5 f39324 4 14835 6483 = true := by decide +kernel
theorem part39325 : scan (.fork 59 deck) 1 7 5 f39325 4 15835 6484 = true := by decide +kernel
theorem part39327 : scan (.fork 59 deck) 1 7 5 f39327 4 17835 6486 = true := by decide +kernel
theorem part39328 : scan (.fork 59 deck) 1 7 5 f39328 4 18835 6487 = true := by decide +kernel
theorem part39329 : scan (.fork 59 deck) 1 7 5 f39329 4 19835 6488 = true := by decide +kernel
theorem part2069 : scan (.fork 59 deck) 1 7 6 f2069 3 1835 647 = true := by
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
    · exact part39320
  · apply takeCell
    · decide +kernel
    · exact part39321
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39324
  · apply takeCell
    · decide +kernel
    · exact part39325
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39327
  · apply takeCell
    · decide +kernel
    · exact part39328
  · apply takeCell
    · decide +kernel
    · exact part39329

theorem part39332 : scan (.fork 59 deck) 1 7 5 f39332 4 3935 6482 = true := by decide +kernel
theorem part39333 : scan (.fork 59 deck) 1 7 5 f39333 4 4935 6483 = true := by decide +kernel
theorem part39335 : scan (.fork 59 deck) 1 7 5 f39335 4 6935 6485 = true := by decide +kernel
theorem part39336 : scan (.fork 59 deck) 1 7 5 f39336 4 7935 6486 = true := by decide +kernel
theorem part39337 : scan (.fork 59 deck) 1 7 5 f39337 4 8935 6487 = true := by decide +kernel
theorem part2070 : scan (.fork 59 deck) 1 7 6 f2070 3 1935 648 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39332
  · apply takeCell
    · decide +kernel
    · exact part39333
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39335
  · apply takeCell
    · decide +kernel
    · exact part39336
  · apply takeCell
    · decide +kernel
    · exact part39337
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

theorem part108 : scan (.fork 59 deck) 1 7 7 f108 2 135 63 = true := by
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
    · exact part2059
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2065
  · apply takeCell
    · decide +kernel
    · exact part2066
  · apply takeCell
    · decide +kernel
    · exact part2067
  · apply takeCell
    · decide +kernel
    · exact part2068
  · apply takeCell
    · decide +kernel
    · exact part2069
  · apply takeCell
    · decide +kernel
    · exact part2070

theorem part2072 : scan (.fork 59 deck) 1 7 6 f2072 3 245 641 = true := by decide +kernel
theorem part39389 : scan (.fork 59 deck) 1 7 5 f39389 4 2345 6422 = true := by decide +kernel
theorem part39390 : scan (.fork 59 deck) 1 7 5 f39390 4 3345 6423 = true := by decide +kernel
theorem part39394 : scan (.fork 59 deck) 1 7 5 f39394 4 7345 6427 = true := by decide +kernel
theorem part39395 : scan (.fork 59 deck) 1 7 5 f39395 4 8345 6428 = true := by decide +kernel
theorem part39396 : scan (.fork 59 deck) 1 7 5 f39396 4 9345 6429 = true := by decide +kernel
theorem part39397 : scan (.fork 59 deck) 1 7 5 f39397 4 10345 6430 = true := by decide +kernel
theorem part39399 : scan (.fork 59 deck) 1 7 5 f39399 4 12345 6432 = true := by decide +kernel
theorem part39403 : scan (.fork 59 deck) 1 7 5 f39403 4 16345 6436 = true := by decide +kernel
theorem part39404 : scan (.fork 59 deck) 1 7 5 f39404 4 17345 6437 = true := by decide +kernel
theorem part2073 : scan (.fork 59 deck) 1 7 6 f2073 3 345 642 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39389
  · apply takeCell
    · decide +kernel
    · exact part39390
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39394
  · apply takeCell
    · decide +kernel
    · exact part39395
  · apply takeCell
    · decide +kernel
    · exact part39396
  · apply takeCell
    · decide +kernel
    · exact part39397
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39399
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39403
  · apply takeCell
    · decide +kernel
    · exact part39404
  · decide +kernel

theorem part2074 : scan (.fork 59 deck) 1 7 6 f2074 3 445 643 = true := by decide +kernel
theorem part2076 : scan (.fork 59 deck) 1 7 6 f2076 3 645 645 = true := by decide +kernel
theorem part39465 : scan (.fork 59 deck) 1 7 5 f39465 4 2745 6462 = true := by decide +kernel
theorem part749856 : scan (.fork 59 deck) 1 7 4 f749856 5 23745 64632 = true := by decide +kernel
theorem part749857 : scan (.fork 59 deck) 1 7 4 f749857 5 33745 64633 = true := by decide +kernel
theorem part749860 : scan (.fork 59 deck) 1 7 4 f749860 5 63745 64636 = true := by decide +kernel
theorem part749861 : scan (.fork 59 deck) 1 7 4 f749861 5 73745 64637 = true := by decide +kernel
theorem part39466 : scan (.fork 59 deck) 1 7 5 f39466 4 3745 6463 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part749856
  · apply takeCell
    · decide +kernel
    · exact part749857
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part749860
  · apply takeCell
    · decide +kernel
    · exact part749861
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

theorem part39467 : scan (.fork 59 deck) 1 7 5 f39467 4 4745 6464 = true := by decide +kernel
theorem part39469 : scan (.fork 59 deck) 1 7 5 f39469 4 6745 6466 = true := by decide +kernel
theorem part39470 : scan (.fork 59 deck) 1 7 5 f39470 4 7745 6467 = true := by decide +kernel
theorem part39471 : scan (.fork 59 deck) 1 7 5 f39471 4 8745 6468 = true := by decide +kernel
theorem part39472 : scan (.fork 59 deck) 1 7 5 f39472 4 9745 6469 = true := by decide +kernel
theorem part39474 : scan (.fork 59 deck) 1 7 5 f39474 4 11745 6471 = true := by decide +kernel
theorem part39475 : scan (.fork 59 deck) 1 7 5 f39475 4 12745 6472 = true := by decide +kernel
theorem part39478 : scan (.fork 59 deck) 1 7 5 f39478 4 15745 6475 = true := by decide +kernel
theorem part2077 : scan (.fork 59 deck) 1 7 6 f2077 3 745 646 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39465
  · apply takeCell
    · decide +kernel
    · exact part39466
  · apply takeCell
    · decide +kernel
    · exact part39467
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39469
  · apply takeCell
    · decide +kernel
    · exact part39470
  · apply takeCell
    · decide +kernel
    · exact part39471
  · apply takeCell
    · decide +kernel
    · exact part39472
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39474
  · apply takeCell
    · decide +kernel
    · exact part39475
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39478
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2078 : scan (.fork 59 deck) 1 7 6 f2078 3 845 647 = true := by decide +kernel
theorem part2079 : scan (.fork 59 deck) 1 7 6 f2079 3 945 648 = true := by decide +kernel
theorem part39521 : scan (.fork 59 deck) 1 7 5 f39521 4 2045 6491 = true := by decide +kernel
theorem part39523 : scan (.fork 59 deck) 1 7 5 f39523 4 4045 6493 = true := by decide +kernel
theorem part39524 : scan (.fork 59 deck) 1 7 5 f39524 4 5045 6494 = true := by decide +kernel
theorem part39525 : scan (.fork 59 deck) 1 7 5 f39525 4 6045 6495 = true := by decide +kernel
theorem part39527 : scan (.fork 59 deck) 1 7 5 f39527 4 8045 6497 = true := by decide +kernel
theorem part39528 : scan (.fork 59 deck) 1 7 5 f39528 4 9045 6498 = true := by decide +kernel
theorem part39529 : scan (.fork 59 deck) 1 7 5 f39529 4 10045 6499 = true := by decide +kernel
theorem part39532 : scan (.fork 59 deck) 1 7 5 f39532 4 13045 6502 = true := by decide +kernel
theorem part39533 : scan (.fork 59 deck) 1 7 5 f39533 4 14045 6503 = true := by decide +kernel
theorem part39536 : scan (.fork 59 deck) 1 7 5 f39536 4 17045 6506 = true := by decide +kernel
theorem part2080 : scan (.fork 59 deck) 1 7 6 f2080 3 1045 649 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39521
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39523
  · apply takeCell
    · decide +kernel
    · exact part39524
  · apply takeCell
    · decide +kernel
    · exact part39525
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39527
  · apply takeCell
    · decide +kernel
    · exact part39528
  · apply takeCell
    · decide +kernel
    · exact part39529
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39532
  · apply takeCell
    · decide +kernel
    · exact part39533
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39536
  · decide +kernel
  · decide +kernel

theorem part39540 : scan (.fork 59 deck) 1 7 5 f39540 4 2145 6501 = true := by decide +kernel
theorem part39541 : scan (.fork 59 deck) 1 7 5 f39541 4 3145 6502 = true := by decide +kernel
theorem part39543 : scan (.fork 59 deck) 1 7 5 f39543 4 5145 6504 = true := by decide +kernel
theorem part39544 : scan (.fork 59 deck) 1 7 5 f39544 4 6145 6505 = true := by decide +kernel
theorem part39545 : scan (.fork 59 deck) 1 7 5 f39545 4 7145 6506 = true := by decide +kernel
theorem part39547 : scan (.fork 59 deck) 1 7 5 f39547 4 9145 6508 = true := by decide +kernel
theorem part39548 : scan (.fork 59 deck) 1 7 5 f39548 4 10145 6509 = true := by decide +kernel
theorem part2081 : scan (.fork 59 deck) 1 7 6 f2081 3 1145 650 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39540
  · apply takeCell
    · decide +kernel
    · exact part39541
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39543
  · apply takeCell
    · decide +kernel
    · exact part39544
  · apply takeCell
    · decide +kernel
    · exact part39545
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39547
  · apply takeCell
    · decide +kernel
    · exact part39548
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part39559 : scan (.fork 59 deck) 1 7 5 f39559 4 2245 6511 = true := by decide +kernel
theorem part39560 : scan (.fork 59 deck) 1 7 5 f39560 4 3245 6512 = true := by decide +kernel
theorem part39561 : scan (.fork 59 deck) 1 7 5 f39561 4 4245 6513 = true := by decide +kernel
theorem part39562 : scan (.fork 59 deck) 1 7 5 f39562 4 5245 6514 = true := by decide +kernel
theorem part39563 : scan (.fork 59 deck) 1 7 5 f39563 4 6245 6515 = true := by decide +kernel
theorem part39565 : scan (.fork 59 deck) 1 7 5 f39565 4 8245 6517 = true := by decide +kernel
theorem part39568 : scan (.fork 59 deck) 1 7 5 f39568 4 11245 6520 = true := by decide +kernel
theorem part39569 : scan (.fork 59 deck) 1 7 5 f39569 4 12245 6521 = true := by decide +kernel
theorem part39570 : scan (.fork 59 deck) 1 7 5 f39570 4 13245 6522 = true := by decide +kernel
theorem part39571 : scan (.fork 59 deck) 1 7 5 f39571 4 14245 6523 = true := by decide +kernel
theorem part39574 : scan (.fork 59 deck) 1 7 5 f39574 4 17245 6526 = true := by decide +kernel
theorem part39575 : scan (.fork 59 deck) 1 7 5 f39575 4 18245 6527 = true := by decide +kernel
theorem part2082 : scan (.fork 59 deck) 1 7 6 f2082 3 1245 651 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39559
  · apply takeCell
    · decide +kernel
    · exact part39560
  · apply takeCell
    · decide +kernel
    · exact part39561
  · apply takeCell
    · decide +kernel
    · exact part39562
  · apply takeCell
    · decide +kernel
    · exact part39563
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39565
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39568
  · apply takeCell
    · decide +kernel
    · exact part39569
  · apply takeCell
    · decide +kernel
    · exact part39570
  · apply takeCell
    · decide +kernel
    · exact part39571
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39574
  · apply takeCell
    · decide +kernel
    · exact part39575
  · decide +kernel

theorem part2083 : scan (.fork 59 deck) 1 7 6 f2083 3 1345 652 = true := by decide +kernel
theorem part2084 : scan (.fork 59 deck) 1 7 6 f2084 3 1445 653 = true := by decide +kernel
theorem part39619 : scan (.fork 59 deck) 1 7 5 f39619 4 5545 6544 = true := by decide +kernel
theorem part39620 : scan (.fork 59 deck) 1 7 5 f39620 4 6545 6545 = true := by decide +kernel
theorem part39621 : scan (.fork 59 deck) 1 7 5 f39621 4 7545 6546 = true := by decide +kernel
theorem part39622 : scan (.fork 59 deck) 1 7 5 f39622 4 8545 6547 = true := by decide +kernel
theorem part39623 : scan (.fork 59 deck) 1 7 5 f39623 4 9545 6548 = true := by decide +kernel
theorem part39624 : scan (.fork 59 deck) 1 7 5 f39624 4 10545 6549 = true := by decide +kernel
theorem part39625 : scan (.fork 59 deck) 1 7 5 f39625 4 11545 6550 = true := by decide +kernel
theorem part39626 : scan (.fork 59 deck) 1 7 5 f39626 4 12545 6551 = true := by decide +kernel
theorem part39627 : scan (.fork 59 deck) 1 7 5 f39627 4 13545 6552 = true := by decide +kernel
theorem part39628 : scan (.fork 59 deck) 1 7 5 f39628 4 14545 6553 = true := by decide +kernel
theorem part39629 : scan (.fork 59 deck) 1 7 5 f39629 4 15545 6554 = true := by decide +kernel
theorem part39630 : scan (.fork 59 deck) 1 7 5 f39630 4 16545 6555 = true := by decide +kernel
theorem part39631 : scan (.fork 59 deck) 1 7 5 f39631 4 17545 6556 = true := by decide +kernel
theorem part2085 : scan (.fork 59 deck) 1 7 6 f2085 3 1545 654 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39619
  · apply takeCell
    · decide +kernel
    · exact part39620
  · apply takeCell
    · decide +kernel
    · exact part39621
  · apply takeCell
    · decide +kernel
    · exact part39622
  · apply takeCell
    · decide +kernel
    · exact part39623
  · apply takeCell
    · decide +kernel
    · exact part39624
  · apply takeCell
    · decide +kernel
    · exact part39625
  · apply takeCell
    · decide +kernel
    · exact part39626
  · apply takeCell
    · decide +kernel
    · exact part39627
  · apply takeCell
    · decide +kernel
    · exact part39628
  · apply takeCell
    · decide +kernel
    · exact part39629
  · apply takeCell
    · decide +kernel
    · exact part39630
  · apply takeCell
    · decide +kernel
    · exact part39631
  · decide +kernel
  · decide +kernel

theorem part39634 : scan (.fork 59 deck) 1 7 5 f39634 4 1645 6550 = true := by decide +kernel
theorem part39637 : scan (.fork 59 deck) 1 7 5 f39637 4 4645 6553 = true := by decide +kernel
theorem part39638 : scan (.fork 59 deck) 1 7 5 f39638 4 5645 6554 = true := by decide +kernel
theorem part39639 : scan (.fork 59 deck) 1 7 5 f39639 4 6645 6555 = true := by decide +kernel
theorem part39640 : scan (.fork 59 deck) 1 7 5 f39640 4 7645 6556 = true := by decide +kernel
theorem part39641 : scan (.fork 59 deck) 1 7 5 f39641 4 8645 6557 = true := by decide +kernel
theorem part39643 : scan (.fork 59 deck) 1 7 5 f39643 4 10645 6559 = true := by decide +kernel
theorem part39646 : scan (.fork 59 deck) 1 7 5 f39646 4 13645 6562 = true := by decide +kernel
theorem part39647 : scan (.fork 59 deck) 1 7 5 f39647 4 14645 6563 = true := by decide +kernel
theorem part39648 : scan (.fork 59 deck) 1 7 5 f39648 4 15645 6564 = true := by decide +kernel
theorem part39650 : scan (.fork 59 deck) 1 7 5 f39650 4 17645 6566 = true := by decide +kernel
theorem part39651 : scan (.fork 59 deck) 1 7 5 f39651 4 18645 6567 = true := by decide +kernel
theorem part2086 : scan (.fork 59 deck) 1 7 6 f2086 3 1645 655 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part39634
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39637
  · apply takeCell
    · decide +kernel
    · exact part39638
  · apply takeCell
    · decide +kernel
    · exact part39639
  · apply takeCell
    · decide +kernel
    · exact part39640
  · apply takeCell
    · decide +kernel
    · exact part39641
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39643
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39646
  · apply takeCell
    · decide +kernel
    · exact part39647
  · apply takeCell
    · decide +kernel
    · exact part39648
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39650
  · apply takeCell
    · decide +kernel
    · exact part39651
  · decide +kernel

theorem part39653 : scan (.fork 59 deck) 1 7 5 f39653 4 1745 6560 = true := by decide +kernel
theorem part39654 : scan (.fork 59 deck) 1 7 5 f39654 4 2745 6561 = true := by decide +kernel
theorem part39658 : scan (.fork 59 deck) 1 7 5 f39658 4 6745 6565 = true := by decide +kernel
theorem part39662 : scan (.fork 59 deck) 1 7 5 f39662 4 10745 6569 = true := by decide +kernel
theorem part39663 : scan (.fork 59 deck) 1 7 5 f39663 4 11745 6570 = true := by decide +kernel
theorem part39667 : scan (.fork 59 deck) 1 7 5 f39667 4 15745 6574 = true := by decide +kernel
theorem part39669 : scan (.fork 59 deck) 1 7 5 f39669 4 17745 6576 = true := by decide +kernel
theorem part2087 : scan (.fork 59 deck) 1 7 6 f2087 3 1745 656 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part39653
  · apply takeCell
    · decide +kernel
    · exact part39654
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39658
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39662
  · apply takeCell
    · decide +kernel
    · exact part39663
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39667
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39669
  · decide +kernel
  · decide +kernel

theorem part2088 : scan (.fork 59 deck) 1 7 6 f2088 3 1845 657 = true := by decide +kernel
theorem part39700 : scan (.fork 59 deck) 1 7 5 f39700 4 10945 6589 = true := by decide +kernel
theorem part39702 : scan (.fork 59 deck) 1 7 5 f39702 4 12945 6591 = true := by decide +kernel
theorem part39704 : scan (.fork 59 deck) 1 7 5 f39704 4 14945 6593 = true := by decide +kernel
theorem part39705 : scan (.fork 59 deck) 1 7 5 f39705 4 15945 6594 = true := by decide +kernel
theorem part39708 : scan (.fork 59 deck) 1 7 5 f39708 4 18945 6597 = true := by decide +kernel
theorem part2089 : scan (.fork 59 deck) 1 7 6 f2089 3 1945 658 = true := by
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
    · exact part39700
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39702
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39704
  · apply takeCell
    · decide +kernel
    · exact part39705
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39708
  · decide +kernel

theorem part109 : scan (.fork 59 deck) 1 7 7 f109 2 145 64 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2072
  · apply takeCell
    · decide +kernel
    · exact part2073
  · apply takeCell
    · decide +kernel
    · exact part2074
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2076
  · apply takeCell
    · decide +kernel
    · exact part2077
  · apply takeCell
    · decide +kernel
    · exact part2078
  · apply takeCell
    · decide +kernel
    · exact part2079
  · apply takeCell
    · decide +kernel
    · exact part2080
  · apply takeCell
    · decide +kernel
    · exact part2081
  · apply takeCell
    · decide +kernel
    · exact part2082
  · apply takeCell
    · decide +kernel
    · exact part2083
  · apply takeCell
    · decide +kernel
    · exact part2084
  · apply takeCell
    · decide +kernel
    · exact part2085
  · apply takeCell
    · decide +kernel
    · exact part2086
  · apply takeCell
    · decide +kernel
    · exact part2087
  · apply takeCell
    · decide +kernel
    · exact part2088
  · apply takeCell
    · decide +kernel
    · exact part2089

theorem part2090 : scan (.fork 59 deck) 1 7 6 f2090 3 155 650 = true := by decide +kernel
theorem part2092 : scan (.fork 59 deck) 1 7 6 f2092 3 355 652 = true := by decide +kernel
theorem part2093 : scan (.fork 59 deck) 1 7 6 f2093 3 455 653 = true := by decide +kernel
theorem part2094 : scan (.fork 59 deck) 1 7 6 f2094 3 555 654 = true := by decide +kernel
theorem part2098 : scan (.fork 59 deck) 1 7 6 f2098 3 955 658 = true := by decide +kernel
theorem part2099 : scan (.fork 59 deck) 1 7 6 f2099 3 1055 659 = true := by decide +kernel
theorem part110 : scan (.fork 59 deck) 1 7 7 f110 2 155 65 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2090
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2092
  · apply takeCell
    · decide +kernel
    · exact part2093
  · apply takeCell
    · decide +kernel
    · exact part2094
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2098
  · apply takeCell
    · decide +kernel
    · exact part2099
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2142 : scan (.fork 59 deck) 1 7 6 f2142 3 1575 684 = true := by decide +kernel
theorem part40760 : scan (.fork 59 deck) 1 7 5 f40760 4 6875 6875 = true := by decide +kernel
theorem part40761 : scan (.fork 59 deck) 1 7 5 f40761 4 7875 6876 = true := by decide +kernel
theorem part40764 : scan (.fork 59 deck) 1 7 5 f40764 4 10875 6879 = true := by decide +kernel
theorem part40765 : scan (.fork 59 deck) 1 7 5 f40765 4 11875 6880 = true := by decide +kernel
theorem part40766 : scan (.fork 59 deck) 1 7 5 f40766 4 12875 6881 = true := by decide +kernel
theorem part40768 : scan (.fork 59 deck) 1 7 5 f40768 4 14875 6883 = true := by decide +kernel
theorem part40769 : scan (.fork 59 deck) 1 7 5 f40769 4 15875 6884 = true := by decide +kernel
theorem part40773 : scan (.fork 59 deck) 1 7 5 f40773 4 19875 6888 = true := by decide +kernel
theorem part2145 : scan (.fork 59 deck) 1 7 6 f2145 3 1875 687 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part40760
  · apply takeCell
    · decide +kernel
    · exact part40761
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part40764
  · apply takeCell
    · decide +kernel
    · exact part40765
  · apply takeCell
    · decide +kernel
    · exact part40766
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part40768
  · apply takeCell
    · decide +kernel
    · exact part40769
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part40773

theorem part40776 : scan (.fork 59 deck) 1 7 5 f40776 4 3975 6882 = true := by decide +kernel
theorem part40777 : scan (.fork 59 deck) 1 7 5 f40777 4 4975 6883 = true := by decide +kernel
theorem part40780 : scan (.fork 59 deck) 1 7 5 f40780 4 7975 6886 = true := by decide +kernel
theorem part40781 : scan (.fork 59 deck) 1 7 5 f40781 4 8975 6887 = true := by decide +kernel
theorem part40782 : scan (.fork 59 deck) 1 7 5 f40782 4 9975 6888 = true := by decide +kernel
theorem part40784 : scan (.fork 59 deck) 1 7 5 f40784 4 11975 6890 = true := by decide +kernel
theorem part40785 : scan (.fork 59 deck) 1 7 5 f40785 4 12975 6891 = true := by decide +kernel
theorem part40788 : scan (.fork 59 deck) 1 7 5 f40788 4 15975 6894 = true := by decide +kernel
theorem part40789 : scan (.fork 59 deck) 1 7 5 f40789 4 16975 6895 = true := by decide +kernel
theorem part40790 : scan (.fork 59 deck) 1 7 5 f40790 4 17975 6896 = true := by decide +kernel
theorem part2146 : scan (.fork 59 deck) 1 7 6 f2146 3 1975 688 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part40776
  · apply takeCell
    · decide +kernel
    · exact part40777
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part40780
  · apply takeCell
    · decide +kernel
    · exact part40781
  · apply takeCell
    · decide +kernel
    · exact part40782
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part40784
  · apply takeCell
    · decide +kernel
    · exact part40785
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part40788
  · apply takeCell
    · decide +kernel
    · exact part40789
  · apply takeCell
    · decide +kernel
    · exact part40790
  · decide +kernel
  · decide +kernel

theorem part112 : scan (.fork 59 deck) 1 7 7 f112 2 175 67 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part2142
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2145
  · apply takeCell
    · decide +kernel
    · exact part2146

theorem part5 : scan (.fork 59 deck) 1 7 8 f5 1 5 5 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part95
  · apply takeCell
    · decide +kernel
    · exact part96
  · apply takeCell
    · decide +kernel
    · exact part97
  · apply takeCell
    · decide +kernel
    · exact part98
  · apply takeCell
    · decide +kernel
    · exact part99
  · apply takeCell
    · decide +kernel
    · exact part100
  · apply takeCell
    · decide +kernel
    · exact part101
  · apply takeCell
    · decide +kernel
    · exact part102
  · apply takeCell
    · decide +kernel
    · exact part103
  · apply takeCell
    · decide +kernel
    · exact part104
  · apply takeCell
    · decide +kernel
    · exact part105
  · apply takeCell
    · decide +kernel
    · exact part106
  · apply takeCell
    · decide +kernel
    · exact part107
  · apply takeCell
    · decide +kernel
    · exact part108
  · apply takeCell
    · decide +kernel
    · exact part109
  · apply takeCell
    · decide +kernel
    · exact part110
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part112
  · decide +kernel

end FourPhase.Prefix.Numeric.CardsSeven
