import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part6138 : scan (.fork 59 deck) 1 7 6 f6138 3 117 1701 = true := by decide +kernel
theorem part6139 : scan (.fork 59 deck) 1 7 6 f6139 3 217 1702 = true := by decide +kernel
theorem part6140 : scan (.fork 59 deck) 1 7 6 f6140 3 317 1703 = true := by decide +kernel
theorem part6141 : scan (.fork 59 deck) 1 7 6 f6141 3 417 1704 = true := by decide +kernel
theorem part116698 : scan (.fork 59 deck) 1 7 5 f116698 4 517 17050 = true := by decide +kernel
theorem part116699 : scan (.fork 59 deck) 1 7 5 f116699 4 1517 17051 = true := by decide +kernel
theorem part116701 : scan (.fork 59 deck) 1 7 5 f116701 4 3517 17053 = true := by decide +kernel
theorem part116702 : scan (.fork 59 deck) 1 7 5 f116702 4 4517 17054 = true := by decide +kernel
theorem part116703 : scan (.fork 59 deck) 1 7 5 f116703 4 5517 17055 = true := by decide +kernel
theorem part116706 : scan (.fork 59 deck) 1 7 5 f116706 4 8517 17058 = true := by decide +kernel
theorem part116707 : scan (.fork 59 deck) 1 7 5 f116707 4 9517 17059 = true := by decide +kernel
theorem part116708 : scan (.fork 59 deck) 1 7 5 f116708 4 10517 17060 = true := by decide +kernel
theorem part116710 : scan (.fork 59 deck) 1 7 5 f116710 4 12517 17062 = true := by decide +kernel
theorem part116711 : scan (.fork 59 deck) 1 7 5 f116711 4 13517 17063 = true := by decide +kernel
theorem part116715 : scan (.fork 59 deck) 1 7 5 f116715 4 17517 17067 = true := by decide +kernel
theorem part6142 : scan (.fork 59 deck) 1 7 6 f6142 3 517 1705 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116698
  · apply takeCell
    · decide +kernel
    · exact part116699
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116701
  · apply takeCell
    · decide +kernel
    · exact part116702
  · apply takeCell
    · decide +kernel
    · exact part116703
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116706
  · apply takeCell
    · decide +kernel
    · exact part116707
  · apply takeCell
    · decide +kernel
    · exact part116708
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116710
  · apply takeCell
    · decide +kernel
    · exact part116711
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116715
  · decide +kernel

theorem part116717 : scan (.fork 59 deck) 1 7 5 f116717 4 617 17060 = true := by decide +kernel
theorem part116718 : scan (.fork 59 deck) 1 7 5 f116718 4 1617 17061 = true := by decide +kernel
theorem part116719 : scan (.fork 59 deck) 1 7 5 f116719 4 2617 17062 = true := by decide +kernel
theorem part116720 : scan (.fork 59 deck) 1 7 5 f116720 4 3617 17063 = true := by decide +kernel
theorem part116721 : scan (.fork 59 deck) 1 7 5 f116721 4 4617 17064 = true := by decide +kernel
theorem part116722 : scan (.fork 59 deck) 1 7 5 f116722 4 5617 17065 = true := by decide +kernel
theorem part116726 : scan (.fork 59 deck) 1 7 5 f116726 4 9617 17069 = true := by decide +kernel
theorem part116727 : scan (.fork 59 deck) 1 7 5 f116727 4 10617 17070 = true := by decide +kernel
theorem part116728 : scan (.fork 59 deck) 1 7 5 f116728 4 11617 17071 = true := by decide +kernel
theorem part6143 : scan (.fork 59 deck) 1 7 6 f6143 3 617 1706 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116717
  · apply takeCell
    · decide +kernel
    · exact part116718
  · apply takeCell
    · decide +kernel
    · exact part116719
  · apply takeCell
    · decide +kernel
    · exact part116720
  · apply takeCell
    · decide +kernel
    · exact part116721
  · apply takeCell
    · decide +kernel
    · exact part116722
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116726
  · apply takeCell
    · decide +kernel
    · exact part116727
  · apply takeCell
    · decide +kernel
    · exact part116728
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116736 : scan (.fork 59 deck) 1 7 5 f116736 4 717 17070 = true := by decide +kernel
theorem part116737 : scan (.fork 59 deck) 1 7 5 f116737 4 1717 17071 = true := by decide +kernel
theorem part116738 : scan (.fork 59 deck) 1 7 5 f116738 4 2717 17072 = true := by decide +kernel
theorem part116746 : scan (.fork 59 deck) 1 7 5 f116746 4 10717 17080 = true := by decide +kernel
theorem part116748 : scan (.fork 59 deck) 1 7 5 f116748 4 12717 17082 = true := by decide +kernel
theorem part116752 : scan (.fork 59 deck) 1 7 5 f116752 4 16717 17086 = true := by decide +kernel
theorem part116753 : scan (.fork 59 deck) 1 7 5 f116753 4 17717 17087 = true := by decide +kernel
theorem part116754 : scan (.fork 59 deck) 1 7 5 f116754 4 18717 17088 = true := by decide +kernel
theorem part6144 : scan (.fork 59 deck) 1 7 6 f6144 3 717 1707 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116736
  · apply takeCell
    · decide +kernel
    · exact part116737
  · apply takeCell
    · decide +kernel
    · exact part116738
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116746
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116748
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116752
  · apply takeCell
    · decide +kernel
    · exact part116753
  · apply takeCell
    · decide +kernel
    · exact part116754

theorem part6145 : scan (.fork 59 deck) 1 7 6 f6145 3 817 1708 = true := by decide +kernel
theorem part116778 : scan (.fork 59 deck) 1 7 5 f116778 4 4917 17094 = true := by decide +kernel
theorem part116779 : scan (.fork 59 deck) 1 7 5 f116779 4 5917 17095 = true := by decide +kernel
theorem part116780 : scan (.fork 59 deck) 1 7 5 f116780 4 6917 17096 = true := by decide +kernel
theorem part116781 : scan (.fork 59 deck) 1 7 5 f116781 4 7917 17097 = true := by decide +kernel
theorem part116782 : scan (.fork 59 deck) 1 7 5 f116782 4 8917 17098 = true := by decide +kernel
theorem part116783 : scan (.fork 59 deck) 1 7 5 f116783 4 9917 17099 = true := by decide +kernel
theorem part116785 : scan (.fork 59 deck) 1 7 5 f116785 4 11917 17101 = true := by decide +kernel
theorem part116786 : scan (.fork 59 deck) 1 7 5 f116786 4 12917 17102 = true := by decide +kernel
theorem part116787 : scan (.fork 59 deck) 1 7 5 f116787 4 13917 17103 = true := by decide +kernel
theorem part116789 : scan (.fork 59 deck) 1 7 5 f116789 4 15917 17105 = true := by decide +kernel
theorem part116790 : scan (.fork 59 deck) 1 7 5 f116790 4 16917 17106 = true := by decide +kernel
theorem part116791 : scan (.fork 59 deck) 1 7 5 f116791 4 17917 17107 = true := by decide +kernel
theorem part116792 : scan (.fork 59 deck) 1 7 5 f116792 4 18917 17108 = true := by decide +kernel
theorem part6146 : scan (.fork 59 deck) 1 7 6 f6146 3 917 1709 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116778
  · apply takeCell
    · decide +kernel
    · exact part116779
  · apply takeCell
    · decide +kernel
    · exact part116780
  · apply takeCell
    · decide +kernel
    · exact part116781
  · apply takeCell
    · decide +kernel
    · exact part116782
  · apply takeCell
    · decide +kernel
    · exact part116783
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116785
  · apply takeCell
    · decide +kernel
    · exact part116786
  · apply takeCell
    · decide +kernel
    · exact part116787
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116789
  · apply takeCell
    · decide +kernel
    · exact part116790
  · apply takeCell
    · decide +kernel
    · exact part116791
  · apply takeCell
    · decide +kernel
    · exact part116792

theorem part116793 : scan (.fork 59 deck) 1 7 5 f116793 4 1017 17100 = true := by decide +kernel
theorem part2219088 : scan (.fork 59 deck) 1 7 4 f2219088 5 22017 171012 = true := by decide +kernel
theorem part2219090 : scan (.fork 59 deck) 1 7 4 f2219090 5 42017 171014 = true := by decide +kernel
theorem part2219092 : scan (.fork 59 deck) 1 7 4 f2219092 5 62017 171016 = true := by decide +kernel
theorem part2219097 : scan (.fork 59 deck) 1 7 4 f2219097 5 112017 171021 = true := by decide +kernel
theorem part2219098 : scan (.fork 59 deck) 1 7 4 f2219098 5 122017 171022 = true := by decide +kernel
theorem part2219100 : scan (.fork 59 deck) 1 7 4 f2219100 5 142017 171024 = true := by decide +kernel
theorem part116794 : scan (.fork 59 deck) 1 7 5 f116794 4 2017 17101 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2219088
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2219090
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2219092
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2219097
  · apply takeCell
    · decide +kernel
    · exact part2219098
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2219100
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116795 : scan (.fork 59 deck) 1 7 5 f116795 4 3017 17102 = true := by decide +kernel
theorem part116796 : scan (.fork 59 deck) 1 7 5 f116796 4 4017 17103 = true := by decide +kernel
theorem part116797 : scan (.fork 59 deck) 1 7 5 f116797 4 5017 17104 = true := by decide +kernel
theorem part116798 : scan (.fork 59 deck) 1 7 5 f116798 4 6017 17105 = true := by decide +kernel
theorem part116801 : scan (.fork 59 deck) 1 7 5 f116801 4 9017 17108 = true := by decide +kernel
theorem part116802 : scan (.fork 59 deck) 1 7 5 f116802 4 10017 17109 = true := by decide +kernel
theorem part116803 : scan (.fork 59 deck) 1 7 5 f116803 4 11017 17110 = true := by decide +kernel
theorem part116804 : scan (.fork 59 deck) 1 7 5 f116804 4 12017 17111 = true := by decide +kernel
theorem part116805 : scan (.fork 59 deck) 1 7 5 f116805 4 13017 17112 = true := by decide +kernel
theorem part116806 : scan (.fork 59 deck) 1 7 5 f116806 4 14017 17113 = true := by decide +kernel
theorem part116810 : scan (.fork 59 deck) 1 7 5 f116810 4 18017 17117 = true := by decide +kernel
theorem part6147 : scan (.fork 59 deck) 1 7 6 f6147 3 1017 1710 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116793
  · apply takeCell
    · decide +kernel
    · exact part116794
  · apply takeCell
    · decide +kernel
    · exact part116795
  · apply takeCell
    · decide +kernel
    · exact part116796
  · apply takeCell
    · decide +kernel
    · exact part116797
  · apply takeCell
    · decide +kernel
    · exact part116798
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116801
  · apply takeCell
    · decide +kernel
    · exact part116802
  · apply takeCell
    · decide +kernel
    · exact part116803
  · apply takeCell
    · decide +kernel
    · exact part116804
  · apply takeCell
    · decide +kernel
    · exact part116805
  · apply takeCell
    · decide +kernel
    · exact part116806
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116810
  · decide +kernel

theorem part116814 : scan (.fork 59 deck) 1 7 5 f116814 4 3117 17112 = true := by decide +kernel
theorem part116815 : scan (.fork 59 deck) 1 7 5 f116815 4 4117 17113 = true := by decide +kernel
theorem part116820 : scan (.fork 59 deck) 1 7 5 f116820 4 9117 17118 = true := by decide +kernel
theorem part116822 : scan (.fork 59 deck) 1 7 5 f116822 4 11117 17120 = true := by decide +kernel
theorem part116823 : scan (.fork 59 deck) 1 7 5 f116823 4 12117 17121 = true := by decide +kernel
theorem part116824 : scan (.fork 59 deck) 1 7 5 f116824 4 13117 17122 = true := by decide +kernel
theorem part116825 : scan (.fork 59 deck) 1 7 5 f116825 4 14117 17123 = true := by decide +kernel
theorem part116827 : scan (.fork 59 deck) 1 7 5 f116827 4 16117 17125 = true := by decide +kernel
theorem part116828 : scan (.fork 59 deck) 1 7 5 f116828 4 17117 17126 = true := by decide +kernel
theorem part116829 : scan (.fork 59 deck) 1 7 5 f116829 4 18117 17127 = true := by decide +kernel
theorem part6148 : scan (.fork 59 deck) 1 7 6 f6148 3 1117 1711 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116814
  · apply takeCell
    · decide +kernel
    · exact part116815
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116820
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116822
  · apply takeCell
    · decide +kernel
    · exact part116823
  · apply takeCell
    · decide +kernel
    · exact part116824
  · apply takeCell
    · decide +kernel
    · exact part116825
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116827
  · apply takeCell
    · decide +kernel
    · exact part116828
  · apply takeCell
    · decide +kernel
    · exact part116829
  · decide +kernel

theorem part116831 : scan (.fork 59 deck) 1 7 5 f116831 4 1217 17120 = true := by decide +kernel
theorem part116832 : scan (.fork 59 deck) 1 7 5 f116832 4 2217 17121 = true := by decide +kernel
theorem part116833 : scan (.fork 59 deck) 1 7 5 f116833 4 3217 17122 = true := by decide +kernel
theorem part116834 : scan (.fork 59 deck) 1 7 5 f116834 4 4217 17123 = true := by decide +kernel
theorem part116836 : scan (.fork 59 deck) 1 7 5 f116836 4 6217 17125 = true := by decide +kernel
theorem part6149 : scan (.fork 59 deck) 1 7 6 f6149 3 1217 1712 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116831
  · apply takeCell
    · decide +kernel
    · exact part116832
  · apply takeCell
    · decide +kernel
    · exact part116833
  · apply takeCell
    · decide +kernel
    · exact part116834
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116836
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

theorem part116851 : scan (.fork 59 deck) 1 7 5 f116851 4 2317 17131 = true := by decide +kernel
theorem part116859 : scan (.fork 59 deck) 1 7 5 f116859 4 10317 17139 = true := by decide +kernel
theorem part116860 : scan (.fork 59 deck) 1 7 5 f116860 4 11317 17140 = true := by decide +kernel
theorem part116861 : scan (.fork 59 deck) 1 7 5 f116861 4 12317 17141 = true := by decide +kernel
theorem part116862 : scan (.fork 59 deck) 1 7 5 f116862 4 13317 17142 = true := by decide +kernel
theorem part116863 : scan (.fork 59 deck) 1 7 5 f116863 4 14317 17143 = true := by decide +kernel
theorem part116864 : scan (.fork 59 deck) 1 7 5 f116864 4 15317 17144 = true := by decide +kernel
theorem part116866 : scan (.fork 59 deck) 1 7 5 f116866 4 17317 17146 = true := by decide +kernel
theorem part6150 : scan (.fork 59 deck) 1 7 6 f6150 3 1317 1713 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116851
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116859
  · apply takeCell
    · decide +kernel
    · exact part116860
  · apply takeCell
    · decide +kernel
    · exact part116861
  · apply takeCell
    · decide +kernel
    · exact part116862
  · apply takeCell
    · decide +kernel
    · exact part116863
  · apply takeCell
    · decide +kernel
    · exact part116864
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116866
  · decide +kernel
  · decide +kernel

theorem part116869 : scan (.fork 59 deck) 1 7 5 f116869 4 1417 17140 = true := by decide +kernel
theorem part116870 : scan (.fork 59 deck) 1 7 5 f116870 4 2417 17141 = true := by decide +kernel
theorem part116871 : scan (.fork 59 deck) 1 7 5 f116871 4 3417 17142 = true := by decide +kernel
theorem part116872 : scan (.fork 59 deck) 1 7 5 f116872 4 4417 17143 = true := by decide +kernel
theorem part116873 : scan (.fork 59 deck) 1 7 5 f116873 4 5417 17144 = true := by decide +kernel
theorem part116878 : scan (.fork 59 deck) 1 7 5 f116878 4 10417 17149 = true := by decide +kernel
theorem part116879 : scan (.fork 59 deck) 1 7 5 f116879 4 11417 17150 = true := by decide +kernel
theorem part116880 : scan (.fork 59 deck) 1 7 5 f116880 4 12417 17151 = true := by decide +kernel
theorem part116882 : scan (.fork 59 deck) 1 7 5 f116882 4 14417 17153 = true := by decide +kernel
theorem part6151 : scan (.fork 59 deck) 1 7 6 f6151 3 1417 1714 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116869
  · apply takeCell
    · decide +kernel
    · exact part116870
  · apply takeCell
    · decide +kernel
    · exact part116871
  · apply takeCell
    · decide +kernel
    · exact part116872
  · apply takeCell
    · decide +kernel
    · exact part116873
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116878
  · apply takeCell
    · decide +kernel
    · exact part116879
  · apply takeCell
    · decide +kernel
    · exact part116880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116882
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6152 : scan (.fork 59 deck) 1 7 6 f6152 3 1517 1715 = true := by decide +kernel
theorem part116907 : scan (.fork 59 deck) 1 7 5 f116907 4 1617 17160 = true := by decide +kernel
theorem part116908 : scan (.fork 59 deck) 1 7 5 f116908 4 2617 17161 = true := by decide +kernel
theorem part116909 : scan (.fork 59 deck) 1 7 5 f116909 4 3617 17162 = true := by decide +kernel
theorem part116910 : scan (.fork 59 deck) 1 7 5 f116910 4 4617 17163 = true := by decide +kernel
theorem part116916 : scan (.fork 59 deck) 1 7 5 f116916 4 10617 17169 = true := by decide +kernel
theorem part116917 : scan (.fork 59 deck) 1 7 5 f116917 4 11617 17170 = true := by decide +kernel
theorem part6153 : scan (.fork 59 deck) 1 7 6 f6153 3 1617 1716 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116907
  · apply takeCell
    · decide +kernel
    · exact part116908
  · apply takeCell
    · decide +kernel
    · exact part116909
  · apply takeCell
    · decide +kernel
    · exact part116910
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116916
  · apply takeCell
    · decide +kernel
    · exact part116917
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part116938 : scan (.fork 59 deck) 1 7 5 f116938 4 13717 17182 = true := by decide +kernel
theorem part116940 : scan (.fork 59 deck) 1 7 5 f116940 4 15717 17184 = true := by decide +kernel
theorem part116941 : scan (.fork 59 deck) 1 7 5 f116941 4 16717 17185 = true := by decide +kernel
theorem part116942 : scan (.fork 59 deck) 1 7 5 f116942 4 17717 17186 = true := by decide +kernel
theorem part116943 : scan (.fork 59 deck) 1 7 5 f116943 4 18717 17187 = true := by decide +kernel
theorem part116944 : scan (.fork 59 deck) 1 7 5 f116944 4 19717 17188 = true := by decide +kernel
theorem part6154 : scan (.fork 59 deck) 1 7 6 f6154 3 1717 1717 = true := by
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
    · exact part116938
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116940
  · apply takeCell
    · decide +kernel
    · exact part116941
  · apply takeCell
    · decide +kernel
    · exact part116942
  · apply takeCell
    · decide +kernel
    · exact part116943
  · apply takeCell
    · decide +kernel
    · exact part116944

theorem part116945 : scan (.fork 59 deck) 1 7 5 f116945 4 1817 17180 = true := by decide +kernel
theorem part116946 : scan (.fork 59 deck) 1 7 5 f116946 4 2817 17181 = true := by decide +kernel
theorem part116947 : scan (.fork 59 deck) 1 7 5 f116947 4 3817 17182 = true := by decide +kernel
theorem part116948 : scan (.fork 59 deck) 1 7 5 f116948 4 4817 17183 = true := by decide +kernel
theorem part116949 : scan (.fork 59 deck) 1 7 5 f116949 4 5817 17184 = true := by decide +kernel
theorem part116950 : scan (.fork 59 deck) 1 7 5 f116950 4 6817 17185 = true := by decide +kernel
theorem part116952 : scan (.fork 59 deck) 1 7 5 f116952 4 8817 17187 = true := by decide +kernel
theorem part116954 : scan (.fork 59 deck) 1 7 5 f116954 4 10817 17189 = true := by decide +kernel
theorem part116956 : scan (.fork 59 deck) 1 7 5 f116956 4 12817 17191 = true := by decide +kernel
theorem part116958 : scan (.fork 59 deck) 1 7 5 f116958 4 14817 17193 = true := by decide +kernel
theorem part116962 : scan (.fork 59 deck) 1 7 5 f116962 4 18817 17197 = true := by decide +kernel
theorem part6155 : scan (.fork 59 deck) 1 7 6 f6155 3 1817 1718 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116945
  · apply takeCell
    · decide +kernel
    · exact part116946
  · apply takeCell
    · decide +kernel
    · exact part116947
  · apply takeCell
    · decide +kernel
    · exact part116948
  · apply takeCell
    · decide +kernel
    · exact part116949
  · apply takeCell
    · decide +kernel
    · exact part116950
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116952
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116954
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116956
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116958
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116962
  · decide +kernel

theorem part323 : scan (.fork 59 deck) 1 7 7 f323 2 17 170 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6138
  · apply takeCell
    · decide +kernel
    · exact part6139
  · apply takeCell
    · decide +kernel
    · exact part6140
  · apply takeCell
    · decide +kernel
    · exact part6141
  · apply takeCell
    · decide +kernel
    · exact part6142
  · apply takeCell
    · decide +kernel
    · exact part6143
  · apply takeCell
    · decide +kernel
    · exact part6144
  · apply takeCell
    · decide +kernel
    · exact part6145
  · apply takeCell
    · decide +kernel
    · exact part6146
  · apply takeCell
    · decide +kernel
    · exact part6147
  · apply takeCell
    · decide +kernel
    · exact part6148
  · apply takeCell
    · decide +kernel
    · exact part6149
  · apply takeCell
    · decide +kernel
    · exact part6150
  · apply takeCell
    · decide +kernel
    · exact part6151
  · apply takeCell
    · decide +kernel
    · exact part6152
  · apply takeCell
    · decide +kernel
    · exact part6153
  · apply takeCell
    · decide +kernel
    · exact part6154
  · apply takeCell
    · decide +kernel
    · exact part6155

theorem part116964 : scan (.fork 59 deck) 1 7 5 f116964 4 27 17100 = true := by decide +kernel
theorem part116965 : scan (.fork 59 deck) 1 7 5 f116965 4 1027 17101 = true := by decide +kernel
theorem part116966 : scan (.fork 59 deck) 1 7 5 f116966 4 2027 17102 = true := by decide +kernel
theorem part116967 : scan (.fork 59 deck) 1 7 5 f116967 4 3027 17103 = true := by decide +kernel
theorem part116969 : scan (.fork 59 deck) 1 7 5 f116969 4 5027 17105 = true := by decide +kernel
theorem part116970 : scan (.fork 59 deck) 1 7 5 f116970 4 6027 17106 = true := by decide +kernel
theorem part116972 : scan (.fork 59 deck) 1 7 5 f116972 4 8027 17108 = true := by decide +kernel
theorem part116973 : scan (.fork 59 deck) 1 7 5 f116973 4 9027 17109 = true := by decide +kernel
theorem part116974 : scan (.fork 59 deck) 1 7 5 f116974 4 10027 17110 = true := by decide +kernel
theorem part116975 : scan (.fork 59 deck) 1 7 5 f116975 4 11027 17111 = true := by decide +kernel
theorem part116976 : scan (.fork 59 deck) 1 7 5 f116976 4 12027 17112 = true := by decide +kernel
theorem part116978 : scan (.fork 59 deck) 1 7 5 f116978 4 14027 17114 = true := by decide +kernel
theorem part6156 : scan (.fork 59 deck) 1 7 6 f6156 3 27 1710 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116964
  · apply takeCell
    · decide +kernel
    · exact part116965
  · apply takeCell
    · decide +kernel
    · exact part116966
  · apply takeCell
    · decide +kernel
    · exact part116967
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116969
  · apply takeCell
    · decide +kernel
    · exact part116970
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116972
  · apply takeCell
    · decide +kernel
    · exact part116973
  · apply takeCell
    · decide +kernel
    · exact part116974
  · apply takeCell
    · decide +kernel
    · exact part116975
  · apply takeCell
    · decide +kernel
    · exact part116976
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116978
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6157 : scan (.fork 59 deck) 1 7 6 f6157 3 127 1711 = true := by decide +kernel
theorem part117003 : scan (.fork 59 deck) 1 7 5 f117003 4 1227 17121 = true := by decide +kernel
theorem part117004 : scan (.fork 59 deck) 1 7 5 f117004 4 2227 17122 = true := by decide +kernel
theorem part117006 : scan (.fork 59 deck) 1 7 5 f117006 4 4227 17124 = true := by decide +kernel
theorem part117007 : scan (.fork 59 deck) 1 7 5 f117007 4 5227 17125 = true := by decide +kernel
theorem part117011 : scan (.fork 59 deck) 1 7 5 f117011 4 9227 17129 = true := by decide +kernel
theorem part117012 : scan (.fork 59 deck) 1 7 5 f117012 4 10227 17130 = true := by decide +kernel
theorem part117013 : scan (.fork 59 deck) 1 7 5 f117013 4 11227 17131 = true := by decide +kernel
theorem part117014 : scan (.fork 59 deck) 1 7 5 f117014 4 12227 17132 = true := by decide +kernel
theorem part117015 : scan (.fork 59 deck) 1 7 5 f117015 4 13227 17133 = true := by decide +kernel
theorem part117016 : scan (.fork 59 deck) 1 7 5 f117016 4 14227 17134 = true := by decide +kernel
theorem part117017 : scan (.fork 59 deck) 1 7 5 f117017 4 15227 17135 = true := by decide +kernel
theorem part117018 : scan (.fork 59 deck) 1 7 5 f117018 4 16227 17136 = true := by decide +kernel
theorem part117020 : scan (.fork 59 deck) 1 7 5 f117020 4 18227 17138 = true := by decide +kernel
theorem part6158 : scan (.fork 59 deck) 1 7 6 f6158 3 227 1712 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117003
  · apply takeCell
    · decide +kernel
    · exact part117004
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117006
  · apply takeCell
    · decide +kernel
    · exact part117007
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117011
  · apply takeCell
    · decide +kernel
    · exact part117012
  · apply takeCell
    · decide +kernel
    · exact part117013
  · apply takeCell
    · decide +kernel
    · exact part117014
  · apply takeCell
    · decide +kernel
    · exact part117015
  · apply takeCell
    · decide +kernel
    · exact part117016
  · apply takeCell
    · decide +kernel
    · exact part117017
  · apply takeCell
    · decide +kernel
    · exact part117018
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117020

theorem part117023 : scan (.fork 59 deck) 1 7 5 f117023 4 2327 17132 = true := by decide +kernel
theorem part117024 : scan (.fork 59 deck) 1 7 5 f117024 4 3327 17133 = true := by decide +kernel
theorem part117025 : scan (.fork 59 deck) 1 7 5 f117025 4 4327 17134 = true := by decide +kernel
theorem part117031 : scan (.fork 59 deck) 1 7 5 f117031 4 10327 17140 = true := by decide +kernel
theorem part117032 : scan (.fork 59 deck) 1 7 5 f117032 4 11327 17141 = true := by decide +kernel
theorem part117033 : scan (.fork 59 deck) 1 7 5 f117033 4 12327 17142 = true := by decide +kernel
theorem part6159 : scan (.fork 59 deck) 1 7 6 f6159 3 327 1713 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117023
  · apply takeCell
    · decide +kernel
    · exact part117024
  · apply takeCell
    · decide +kernel
    · exact part117025
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117031
  · apply takeCell
    · decide +kernel
    · exact part117032
  · apply takeCell
    · decide +kernel
    · exact part117033
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part117040 : scan (.fork 59 deck) 1 7 5 f117040 4 427 17140 = true := by decide +kernel
theorem part117041 : scan (.fork 59 deck) 1 7 5 f117041 4 1427 17141 = true := by decide +kernel
theorem part117043 : scan (.fork 59 deck) 1 7 5 f117043 4 3427 17143 = true := by decide +kernel
theorem part117044 : scan (.fork 59 deck) 1 7 5 f117044 4 4427 17144 = true := by decide +kernel
theorem part117052 : scan (.fork 59 deck) 1 7 5 f117052 4 12427 17152 = true := by decide +kernel
theorem part117053 : scan (.fork 59 deck) 1 7 5 f117053 4 13427 17153 = true := by decide +kernel
theorem part117054 : scan (.fork 59 deck) 1 7 5 f117054 4 14427 17154 = true := by decide +kernel
theorem part6160 : scan (.fork 59 deck) 1 7 6 f6160 3 427 1714 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part117040
  · apply takeCell
    · decide +kernel
    · exact part117041
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117043
  · apply takeCell
    · decide +kernel
    · exact part117044
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117052
  · apply takeCell
    · decide +kernel
    · exact part117053
  · apply takeCell
    · decide +kernel
    · exact part117054
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part117060 : scan (.fork 59 deck) 1 7 5 f117060 4 1527 17151 = true := by decide +kernel
theorem part117062 : scan (.fork 59 deck) 1 7 5 f117062 4 3527 17153 = true := by decide +kernel
theorem part117069 : scan (.fork 59 deck) 1 7 5 f117069 4 10527 17160 = true := by decide +kernel
theorem part117070 : scan (.fork 59 deck) 1 7 5 f117070 4 11527 17161 = true := by decide +kernel
theorem part117071 : scan (.fork 59 deck) 1 7 5 f117071 4 12527 17162 = true := by decide +kernel
theorem part117072 : scan (.fork 59 deck) 1 7 5 f117072 4 13527 17163 = true := by decide +kernel
theorem part117074 : scan (.fork 59 deck) 1 7 5 f117074 4 15527 17165 = true := by decide +kernel
theorem part6161 : scan (.fork 59 deck) 1 7 6 f6161 3 527 1715 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117060
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117062
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117069
  · apply takeCell
    · decide +kernel
    · exact part117070
  · apply takeCell
    · decide +kernel
    · exact part117071
  · apply takeCell
    · decide +kernel
    · exact part117072
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117074
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part117079 : scan (.fork 59 deck) 1 7 5 f117079 4 1627 17161 = true := by decide +kernel
theorem part117080 : scan (.fork 59 deck) 1 7 5 f117080 4 2627 17162 = true := by decide +kernel
theorem part117083 : scan (.fork 59 deck) 1 7 5 f117083 4 5627 17165 = true := by decide +kernel
theorem part117095 : scan (.fork 59 deck) 1 7 5 f117095 4 17627 17177 = true := by decide +kernel
theorem part117096 : scan (.fork 59 deck) 1 7 5 f117096 4 18627 17178 = true := by decide +kernel
theorem part6162 : scan (.fork 59 deck) 1 7 6 f6162 3 627 1716 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117079
  · apply takeCell
    · decide +kernel
    · exact part117080
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117083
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
    · exact part117095
  · apply takeCell
    · decide +kernel
    · exact part117096

theorem part117099 : scan (.fork 59 deck) 1 7 5 f117099 4 2727 17172 = true := by decide +kernel
theorem part117100 : scan (.fork 59 deck) 1 7 5 f117100 4 3727 17173 = true := by decide +kernel
theorem part117104 : scan (.fork 59 deck) 1 7 5 f117104 4 7727 17177 = true := by decide +kernel
theorem part117106 : scan (.fork 59 deck) 1 7 5 f117106 4 9727 17179 = true := by decide +kernel
theorem part117107 : scan (.fork 59 deck) 1 7 5 f117107 4 10727 17180 = true := by decide +kernel
theorem part117108 : scan (.fork 59 deck) 1 7 5 f117108 4 11727 17181 = true := by decide +kernel
theorem part117113 : scan (.fork 59 deck) 1 7 5 f117113 4 16727 17186 = true := by decide +kernel
theorem part6163 : scan (.fork 59 deck) 1 7 6 f6163 3 727 1717 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117099
  · apply takeCell
    · decide +kernel
    · exact part117100
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117104
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117106
  · apply takeCell
    · decide +kernel
    · exact part117107
  · apply takeCell
    · decide +kernel
    · exact part117108
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117113
  · decide +kernel
  · decide +kernel

theorem part6165 : scan (.fork 59 deck) 1 7 6 f6165 3 927 1719 = true := by decide +kernel
theorem part117156 : scan (.fork 59 deck) 1 7 5 f117156 4 3027 17202 = true := by decide +kernel
theorem part117157 : scan (.fork 59 deck) 1 7 5 f117157 4 4027 17203 = true := by decide +kernel
theorem part117158 : scan (.fork 59 deck) 1 7 5 f117158 4 5027 17204 = true := by decide +kernel
theorem part117159 : scan (.fork 59 deck) 1 7 5 f117159 4 6027 17205 = true := by decide +kernel
theorem part117160 : scan (.fork 59 deck) 1 7 5 f117160 4 7027 17206 = true := by decide +kernel
theorem part117163 : scan (.fork 59 deck) 1 7 5 f117163 4 10027 17209 = true := by decide +kernel
theorem part117164 : scan (.fork 59 deck) 1 7 5 f117164 4 11027 17210 = true := by decide +kernel
theorem part117165 : scan (.fork 59 deck) 1 7 5 f117165 4 12027 17211 = true := by decide +kernel
theorem part117166 : scan (.fork 59 deck) 1 7 5 f117166 4 13027 17212 = true := by decide +kernel
theorem part117167 : scan (.fork 59 deck) 1 7 5 f117167 4 14027 17213 = true := by decide +kernel
theorem part117168 : scan (.fork 59 deck) 1 7 5 f117168 4 15027 17214 = true := by decide +kernel
theorem part117169 : scan (.fork 59 deck) 1 7 5 f117169 4 16027 17215 = true := by decide +kernel
theorem part117172 : scan (.fork 59 deck) 1 7 5 f117172 4 19027 17218 = true := by decide +kernel
theorem part6166 : scan (.fork 59 deck) 1 7 6 f6166 3 1027 1720 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117156
  · apply takeCell
    · decide +kernel
    · exact part117157
  · apply takeCell
    · decide +kernel
    · exact part117158
  · apply takeCell
    · decide +kernel
    · exact part117159
  · apply takeCell
    · decide +kernel
    · exact part117160
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117163
  · apply takeCell
    · decide +kernel
    · exact part117164
  · apply takeCell
    · decide +kernel
    · exact part117165
  · apply takeCell
    · decide +kernel
    · exact part117166
  · apply takeCell
    · decide +kernel
    · exact part117167
  · apply takeCell
    · decide +kernel
    · exact part117168
  · apply takeCell
    · decide +kernel
    · exact part117169
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117172

theorem part117176 : scan (.fork 59 deck) 1 7 5 f117176 4 4127 17213 = true := by decide +kernel
theorem part117180 : scan (.fork 59 deck) 1 7 5 f117180 4 8127 17217 = true := by decide +kernel
theorem part117183 : scan (.fork 59 deck) 1 7 5 f117183 4 11127 17220 = true := by decide +kernel
theorem part117184 : scan (.fork 59 deck) 1 7 5 f117184 4 12127 17221 = true := by decide +kernel
theorem part117185 : scan (.fork 59 deck) 1 7 5 f117185 4 13127 17222 = true := by decide +kernel
theorem part117187 : scan (.fork 59 deck) 1 7 5 f117187 4 15127 17224 = true := by decide +kernel
theorem part117188 : scan (.fork 59 deck) 1 7 5 f117188 4 16127 17225 = true := by decide +kernel
theorem part6167 : scan (.fork 59 deck) 1 7 6 f6167 3 1127 1721 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117176
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117180
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117183
  · apply takeCell
    · decide +kernel
    · exact part117184
  · apply takeCell
    · decide +kernel
    · exact part117185
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117187
  · apply takeCell
    · decide +kernel
    · exact part117188
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6168 : scan (.fork 59 deck) 1 7 6 f6168 3 1227 1722 = true := by decide +kernel
theorem part117239 : scan (.fork 59 deck) 1 7 5 f117239 4 10427 17249 = true := by decide +kernel
theorem part117240 : scan (.fork 59 deck) 1 7 5 f117240 4 11427 17250 = true := by decide +kernel
theorem part117248 : scan (.fork 59 deck) 1 7 5 f117248 4 19427 17258 = true := by decide +kernel
theorem part6170 : scan (.fork 59 deck) 1 7 6 f6170 3 1427 1724 = true := by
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
    · exact part117239
  · apply takeCell
    · decide +kernel
    · exact part117240
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117248

theorem part6171 : scan (.fork 59 deck) 1 7 6 f6171 3 1527 1725 = true := by decide +kernel
theorem part117268 : scan (.fork 59 deck) 1 7 5 f117268 4 1627 17260 = true := by decide +kernel
theorem part117271 : scan (.fork 59 deck) 1 7 5 f117271 4 4627 17263 = true := by decide +kernel
theorem part117277 : scan (.fork 59 deck) 1 7 5 f117277 4 10627 17269 = true := by decide +kernel
theorem part117278 : scan (.fork 59 deck) 1 7 5 f117278 4 11627 17270 = true := by decide +kernel
theorem part6172 : scan (.fork 59 deck) 1 7 6 f6172 3 1627 1726 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part117268
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117271
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117277
  · apply takeCell
    · decide +kernel
    · exact part117278
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6173 : scan (.fork 59 deck) 1 7 6 f6173 3 1727 1727 = true := by decide +kernel
theorem part6174 : scan (.fork 59 deck) 1 7 6 f6174 3 1827 1728 = true := by decide +kernel
theorem part324 : scan (.fork 59 deck) 1 7 7 f324 2 27 171 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6156
  · apply takeCell
    · decide +kernel
    · exact part6157
  · apply takeCell
    · decide +kernel
    · exact part6158
  · apply takeCell
    · decide +kernel
    · exact part6159
  · apply takeCell
    · decide +kernel
    · exact part6160
  · apply takeCell
    · decide +kernel
    · exact part6161
  · apply takeCell
    · decide +kernel
    · exact part6162
  · apply takeCell
    · decide +kernel
    · exact part6163
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6165
  · apply takeCell
    · decide +kernel
    · exact part6166
  · apply takeCell
    · decide +kernel
    · exact part6167
  · apply takeCell
    · decide +kernel
    · exact part6168
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6170
  · apply takeCell
    · decide +kernel
    · exact part6171
  · apply takeCell
    · decide +kernel
    · exact part6172
  · apply takeCell
    · decide +kernel
    · exact part6173
  · apply takeCell
    · decide +kernel
    · exact part6174

theorem part6176 : scan (.fork 59 deck) 1 7 6 f6176 3 137 1721 = true := by decide +kernel
theorem part117372 : scan (.fork 59 deck) 1 7 5 f117372 4 9237 17229 = true := by decide +kernel
theorem part117379 : scan (.fork 59 deck) 1 7 5 f117379 4 16237 17236 = true := by decide +kernel
theorem part117380 : scan (.fork 59 deck) 1 7 5 f117380 4 17237 17237 = true := by decide +kernel
theorem part6177 : scan (.fork 59 deck) 1 7 6 f6177 3 237 1722 = true := by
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
    · exact part117372
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117379
  · apply takeCell
    · decide +kernel
    · exact part117380
  · decide +kernel

theorem part6178 : scan (.fork 59 deck) 1 7 6 f6178 3 337 1723 = true := by decide +kernel
theorem part117401 : scan (.fork 59 deck) 1 7 5 f117401 4 437 17240 = true := by decide +kernel
theorem part117402 : scan (.fork 59 deck) 1 7 5 f117402 4 1437 17241 = true := by decide +kernel
theorem part117408 : scan (.fork 59 deck) 1 7 5 f117408 4 7437 17247 = true := by decide +kernel
theorem part117412 : scan (.fork 59 deck) 1 7 5 f117412 4 11437 17251 = true := by decide +kernel
theorem part117413 : scan (.fork 59 deck) 1 7 5 f117413 4 12437 17252 = true := by decide +kernel
theorem part117417 : scan (.fork 59 deck) 1 7 5 f117417 4 16437 17256 = true := by decide +kernel
theorem part6179 : scan (.fork 59 deck) 1 7 6 f6179 3 437 1724 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part117401
  · apply takeCell
    · decide +kernel
    · exact part117402
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117408
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117412
  · apply takeCell
    · decide +kernel
    · exact part117413
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117417
  · decide +kernel
  · decide +kernel

theorem part117448 : scan (.fork 59 deck) 1 7 5 f117448 4 9637 17269 = true := by decide +kernel
theorem part117449 : scan (.fork 59 deck) 1 7 5 f117449 4 10637 17270 = true := by decide +kernel
theorem part117450 : scan (.fork 59 deck) 1 7 5 f117450 4 11637 17271 = true := by decide +kernel
theorem part117454 : scan (.fork 59 deck) 1 7 5 f117454 4 15637 17275 = true := by decide +kernel
theorem part6181 : scan (.fork 59 deck) 1 7 6 f6181 3 637 1726 = true := by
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
    · exact part117448
  · apply takeCell
    · decide +kernel
    · exact part117449
  · apply takeCell
    · decide +kernel
    · exact part117450
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117454
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part117458 : scan (.fork 59 deck) 1 7 5 f117458 4 737 17270 = true := by decide +kernel
theorem part117460 : scan (.fork 59 deck) 1 7 5 f117460 4 2737 17272 = true := by decide +kernel
theorem part117464 : scan (.fork 59 deck) 1 7 5 f117464 4 6737 17276 = true := by decide +kernel
theorem part117466 : scan (.fork 59 deck) 1 7 5 f117466 4 8737 17278 = true := by decide +kernel
theorem part117467 : scan (.fork 59 deck) 1 7 5 f117467 4 9737 17279 = true := by decide +kernel
theorem part117468 : scan (.fork 59 deck) 1 7 5 f117468 4 10737 17280 = true := by decide +kernel
theorem part117469 : scan (.fork 59 deck) 1 7 5 f117469 4 11737 17281 = true := by decide +kernel
theorem part117470 : scan (.fork 59 deck) 1 7 5 f117470 4 12737 17282 = true := by decide +kernel
theorem part117471 : scan (.fork 59 deck) 1 7 5 f117471 4 13737 17283 = true := by decide +kernel
theorem part117472 : scan (.fork 59 deck) 1 7 5 f117472 4 14737 17284 = true := by decide +kernel
theorem part117473 : scan (.fork 59 deck) 1 7 5 f117473 4 15737 17285 = true := by decide +kernel
theorem part117475 : scan (.fork 59 deck) 1 7 5 f117475 4 17737 17287 = true := by decide +kernel
theorem part6182 : scan (.fork 59 deck) 1 7 6 f6182 3 737 1727 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part117458
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117460
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117464
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117466
  · apply takeCell
    · decide +kernel
    · exact part117467
  · apply takeCell
    · decide +kernel
    · exact part117468
  · apply takeCell
    · decide +kernel
    · exact part117469
  · apply takeCell
    · decide +kernel
    · exact part117470
  · apply takeCell
    · decide +kernel
    · exact part117471
  · apply takeCell
    · decide +kernel
    · exact part117472
  · apply takeCell
    · decide +kernel
    · exact part117473
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117475
  · decide +kernel

theorem part6183 : scan (.fork 59 deck) 1 7 6 f6183 3 837 1728 = true := by decide +kernel
theorem part117497 : scan (.fork 59 deck) 1 7 5 f117497 4 1937 17291 = true := by decide +kernel
theorem part117498 : scan (.fork 59 deck) 1 7 5 f117498 4 2937 17292 = true := by decide +kernel
theorem part117502 : scan (.fork 59 deck) 1 7 5 f117502 4 6937 17296 = true := by decide +kernel
theorem part117503 : scan (.fork 59 deck) 1 7 5 f117503 4 7937 17297 = true := by decide +kernel
theorem part117506 : scan (.fork 59 deck) 1 7 5 f117506 4 10937 17300 = true := by decide +kernel
theorem part117507 : scan (.fork 59 deck) 1 7 5 f117507 4 11937 17301 = true := by decide +kernel
theorem part117510 : scan (.fork 59 deck) 1 7 5 f117510 4 14937 17304 = true := by decide +kernel
theorem part117511 : scan (.fork 59 deck) 1 7 5 f117511 4 15937 17305 = true := by decide +kernel
theorem part117513 : scan (.fork 59 deck) 1 7 5 f117513 4 17937 17307 = true := by decide +kernel
theorem part6184 : scan (.fork 59 deck) 1 7 6 f6184 3 937 1729 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117497
  · apply takeCell
    · decide +kernel
    · exact part117498
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117502
  · apply takeCell
    · decide +kernel
    · exact part117503
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117506
  · apply takeCell
    · decide +kernel
    · exact part117507
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117510
  · apply takeCell
    · decide +kernel
    · exact part117511
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117513
  · decide +kernel

theorem part6186 : scan (.fork 59 deck) 1 7 6 f6186 3 1137 1731 = true := by decide +kernel
theorem part6188 : scan (.fork 59 deck) 1 7 6 f6188 3 1337 1733 = true := by decide +kernel
theorem part6189 : scan (.fork 59 deck) 1 7 6 f6189 3 1437 1734 = true := by decide +kernel
theorem part117620 : scan (.fork 59 deck) 1 7 5 f117620 4 11537 17360 = true := by decide +kernel
theorem part117621 : scan (.fork 59 deck) 1 7 5 f117621 4 12537 17361 = true := by decide +kernel
theorem part117624 : scan (.fork 59 deck) 1 7 5 f117624 4 15537 17364 = true := by decide +kernel
theorem part117625 : scan (.fork 59 deck) 1 7 5 f117625 4 16537 17365 = true := by decide +kernel
theorem part117626 : scan (.fork 59 deck) 1 7 5 f117626 4 17537 17366 = true := by decide +kernel
theorem part117627 : scan (.fork 59 deck) 1 7 5 f117627 4 18537 17367 = true := by decide +kernel
theorem part117628 : scan (.fork 59 deck) 1 7 5 f117628 4 19537 17368 = true := by decide +kernel
theorem part6190 : scan (.fork 59 deck) 1 7 6 f6190 3 1537 1735 = true := by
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
    · exact part117620
  · apply takeCell
    · decide +kernel
    · exact part117621
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117624
  · apply takeCell
    · decide +kernel
    · exact part117625
  · apply takeCell
    · decide +kernel
    · exact part117626
  · apply takeCell
    · decide +kernel
    · exact part117627
  · apply takeCell
    · decide +kernel
    · exact part117628

theorem part117629 : scan (.fork 59 deck) 1 7 5 f117629 4 1637 17360 = true := by decide +kernel
theorem part117631 : scan (.fork 59 deck) 1 7 5 f117631 4 3637 17362 = true := by decide +kernel
theorem part117632 : scan (.fork 59 deck) 1 7 5 f117632 4 4637 17363 = true := by decide +kernel
theorem part117638 : scan (.fork 59 deck) 1 7 5 f117638 4 10637 17369 = true := by decide +kernel
theorem part117641 : scan (.fork 59 deck) 1 7 5 f117641 4 13637 17372 = true := by decide +kernel
theorem part6191 : scan (.fork 59 deck) 1 7 6 f6191 3 1637 1736 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part117629
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117631
  · apply takeCell
    · decide +kernel
    · exact part117632
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117638
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117641
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6192 : scan (.fork 59 deck) 1 7 6 f6192 3 1737 1737 = true := by decide +kernel
theorem part6193 : scan (.fork 59 deck) 1 7 6 f6193 3 1837 1738 = true := by decide +kernel
theorem part325 : scan (.fork 59 deck) 1 7 7 f325 2 37 172 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6176
  · apply takeCell
    · decide +kernel
    · exact part6177
  · apply takeCell
    · decide +kernel
    · exact part6178
  · apply takeCell
    · decide +kernel
    · exact part6179
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6181
  · apply takeCell
    · decide +kernel
    · exact part6182
  · apply takeCell
    · decide +kernel
    · exact part6183
  · apply takeCell
    · decide +kernel
    · exact part6184
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6186
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6188
  · apply takeCell
    · decide +kernel
    · exact part6189
  · apply takeCell
    · decide +kernel
    · exact part6190
  · apply takeCell
    · decide +kernel
    · exact part6191
  · apply takeCell
    · decide +kernel
    · exact part6192
  · apply takeCell
    · decide +kernel
    · exact part6193

theorem part6194 : scan (.fork 59 deck) 1 7 6 f6194 3 47 1730 = true := by decide +kernel
theorem part6195 : scan (.fork 59 deck) 1 7 6 f6195 3 147 1731 = true := by decide +kernel
theorem part6196 : scan (.fork 59 deck) 1 7 6 f6196 3 247 1732 = true := by decide +kernel
theorem part6197 : scan (.fork 59 deck) 1 7 6 f6197 3 347 1733 = true := by decide +kernel
theorem part117763 : scan (.fork 59 deck) 1 7 5 f117763 4 1447 17341 = true := by decide +kernel
theorem part117766 : scan (.fork 59 deck) 1 7 5 f117766 4 4447 17344 = true := by decide +kernel
theorem part117769 : scan (.fork 59 deck) 1 7 5 f117769 4 7447 17347 = true := by decide +kernel
theorem part117770 : scan (.fork 59 deck) 1 7 5 f117770 4 8447 17348 = true := by decide +kernel
theorem part117774 : scan (.fork 59 deck) 1 7 5 f117774 4 12447 17352 = true := by decide +kernel
theorem part117775 : scan (.fork 59 deck) 1 7 5 f117775 4 13447 17353 = true := by decide +kernel
theorem part117776 : scan (.fork 59 deck) 1 7 5 f117776 4 14447 17354 = true := by decide +kernel
theorem part117777 : scan (.fork 59 deck) 1 7 5 f117777 4 15447 17355 = true := by decide +kernel
theorem part117778 : scan (.fork 59 deck) 1 7 5 f117778 4 16447 17356 = true := by decide +kernel
theorem part6198 : scan (.fork 59 deck) 1 7 6 f6198 3 447 1734 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117763
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117766
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117769
  · apply takeCell
    · decide +kernel
    · exact part117770
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part117774
  · apply takeCell
    · decide +kernel
    · exact part117775
  · apply takeCell
    · decide +kernel
    · exact part117776
  · apply takeCell
    · decide +kernel
    · exact part117777
  · apply takeCell
    · decide +kernel
    · exact part117778
  · decide +kernel
  · decide +kernel

theorem part6199 : scan (.fork 59 deck) 1 7 6 f6199 3 547 1735 = true := by decide +kernel
theorem part6200 : scan (.fork 59 deck) 1 7 6 f6200 3 647 1736 = true := by decide +kernel
theorem part326 : scan (.fork 59 deck) 1 7 7 f326 2 47 173 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6194
  · apply takeCell
    · decide +kernel
    · exact part6195
  · apply takeCell
    · decide +kernel
    · exact part6196
  · apply takeCell
    · decide +kernel
    · exact part6197
  · apply takeCell
    · decide +kernel
    · exact part6198
  · apply takeCell
    · decide +kernel
    · exact part6199
  · apply takeCell
    · decide +kernel
    · exact part6200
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

theorem part6214 : scan (.fork 59 deck) 1 7 6 f6214 3 157 1741 = true := by decide +kernel
theorem part6215 : scan (.fork 59 deck) 1 7 6 f6215 3 257 1742 = true := by decide +kernel
theorem part6216 : scan (.fork 59 deck) 1 7 6 f6216 3 357 1743 = true := by decide +kernel
theorem part6217 : scan (.fork 59 deck) 1 7 6 f6217 3 457 1744 = true := by decide +kernel
theorem part6218 : scan (.fork 59 deck) 1 7 6 f6218 3 557 1745 = true := by decide +kernel
theorem part6219 : scan (.fork 59 deck) 1 7 6 f6219 3 657 1746 = true := by decide +kernel
theorem part6220 : scan (.fork 59 deck) 1 7 6 f6220 3 757 1747 = true := by decide +kernel
theorem part118218 : scan (.fork 59 deck) 1 7 5 f118218 4 957 17490 = true := by decide +kernel
theorem part118223 : scan (.fork 59 deck) 1 7 5 f118223 4 5957 17495 = true := by decide +kernel
theorem part118226 : scan (.fork 59 deck) 1 7 5 f118226 4 8957 17498 = true := by decide +kernel
theorem part118227 : scan (.fork 59 deck) 1 7 5 f118227 4 9957 17499 = true := by decide +kernel
theorem part118230 : scan (.fork 59 deck) 1 7 5 f118230 4 12957 17502 = true := by decide +kernel
theorem part118231 : scan (.fork 59 deck) 1 7 5 f118231 4 13957 17503 = true := by decide +kernel
theorem part118232 : scan (.fork 59 deck) 1 7 5 f118232 4 14957 17504 = true := by decide +kernel
theorem part118233 : scan (.fork 59 deck) 1 7 5 f118233 4 15957 17505 = true := by decide +kernel
theorem part118234 : scan (.fork 59 deck) 1 7 5 f118234 4 16957 17506 = true := by decide +kernel
theorem part118235 : scan (.fork 59 deck) 1 7 5 f118235 4 17957 17507 = true := by decide +kernel
theorem part6222 : scan (.fork 59 deck) 1 7 6 f6222 3 957 1749 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part118218
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118223
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118226
  · apply takeCell
    · decide +kernel
    · exact part118227
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118230
  · apply takeCell
    · decide +kernel
    · exact part118231
  · apply takeCell
    · decide +kernel
    · exact part118232
  · apply takeCell
    · decide +kernel
    · exact part118233
  · apply takeCell
    · decide +kernel
    · exact part118234
  · apply takeCell
    · decide +kernel
    · exact part118235
  · decide +kernel

theorem part6224 : scan (.fork 59 deck) 1 7 6 f6224 3 1157 1751 = true := by decide +kernel
theorem part6225 : scan (.fork 59 deck) 1 7 6 f6225 3 1257 1752 = true := by decide +kernel
theorem part6226 : scan (.fork 59 deck) 1 7 6 f6226 3 1357 1753 = true := by decide +kernel
theorem part6227 : scan (.fork 59 deck) 1 7 6 f6227 3 1457 1754 = true := by decide +kernel
theorem part6228 : scan (.fork 59 deck) 1 7 6 f6228 3 1557 1755 = true := by decide +kernel
theorem part6229 : scan (.fork 59 deck) 1 7 6 f6229 3 1657 1756 = true := by decide +kernel
theorem part118379 : scan (.fork 59 deck) 1 7 5 f118379 4 10757 17579 = true := by decide +kernel
theorem part118380 : scan (.fork 59 deck) 1 7 5 f118380 4 11757 17580 = true := by decide +kernel
theorem part118384 : scan (.fork 59 deck) 1 7 5 f118384 4 15757 17584 = true := by decide +kernel
theorem part118386 : scan (.fork 59 deck) 1 7 5 f118386 4 17757 17586 = true := by decide +kernel
theorem part118387 : scan (.fork 59 deck) 1 7 5 f118387 4 18757 17587 = true := by decide +kernel
theorem part118388 : scan (.fork 59 deck) 1 7 5 f118388 4 19757 17588 = true := by decide +kernel
theorem part6230 : scan (.fork 59 deck) 1 7 6 f6230 3 1757 1757 = true := by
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
    · exact part118379
  · apply takeCell
    · decide +kernel
    · exact part118380
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118384
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118386
  · apply takeCell
    · decide +kernel
    · exact part118387
  · apply takeCell
    · decide +kernel
    · exact part118388

theorem part6231 : scan (.fork 59 deck) 1 7 6 f6231 3 1857 1758 = true := by decide +kernel
theorem part327 : scan (.fork 59 deck) 1 7 7 f327 2 57 174 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6214
  · apply takeCell
    · decide +kernel
    · exact part6215
  · apply takeCell
    · decide +kernel
    · exact part6216
  · apply takeCell
    · decide +kernel
    · exact part6217
  · apply takeCell
    · decide +kernel
    · exact part6218
  · apply takeCell
    · decide +kernel
    · exact part6219
  · apply takeCell
    · decide +kernel
    · exact part6220
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6222
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6224
  · apply takeCell
    · decide +kernel
    · exact part6225
  · apply takeCell
    · decide +kernel
    · exact part6226
  · apply takeCell
    · decide +kernel
    · exact part6227
  · apply takeCell
    · decide +kernel
    · exact part6228
  · apply takeCell
    · decide +kernel
    · exact part6229
  · apply takeCell
    · decide +kernel
    · exact part6230
  · apply takeCell
    · decide +kernel
    · exact part6231

theorem part6232 : scan (.fork 59 deck) 1 7 6 f6232 3 67 1750 = true := by decide +kernel
theorem part6233 : scan (.fork 59 deck) 1 7 6 f6233 3 167 1751 = true := by decide +kernel
theorem part6234 : scan (.fork 59 deck) 1 7 6 f6234 3 267 1752 = true := by decide +kernel
theorem part118469 : scan (.fork 59 deck) 1 7 5 f118469 4 4367 17534 = true := by decide +kernel
theorem part118474 : scan (.fork 59 deck) 1 7 5 f118474 4 9367 17539 = true := by decide +kernel
theorem part118479 : scan (.fork 59 deck) 1 7 5 f118479 4 14367 17544 = true := by decide +kernel
theorem part118480 : scan (.fork 59 deck) 1 7 5 f118480 4 15367 17545 = true := by decide +kernel
theorem part118482 : scan (.fork 59 deck) 1 7 5 f118482 4 17367 17547 = true := by decide +kernel
theorem part6235 : scan (.fork 59 deck) 1 7 6 f6235 3 367 1753 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118469
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118474
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118479
  · apply takeCell
    · decide +kernel
    · exact part118480
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118482
  · decide +kernel

theorem part118484 : scan (.fork 59 deck) 1 7 5 f118484 4 467 17540 = true := by decide +kernel
theorem part118485 : scan (.fork 59 deck) 1 7 5 f118485 4 1467 17541 = true := by decide +kernel
theorem part118486 : scan (.fork 59 deck) 1 7 5 f118486 4 2467 17542 = true := by decide +kernel
theorem part118487 : scan (.fork 59 deck) 1 7 5 f118487 4 3467 17543 = true := by decide +kernel
theorem part118489 : scan (.fork 59 deck) 1 7 5 f118489 4 5467 17545 = true := by decide +kernel
theorem part118491 : scan (.fork 59 deck) 1 7 5 f118491 4 7467 17547 = true := by decide +kernel
theorem part118493 : scan (.fork 59 deck) 1 7 5 f118493 4 9467 17549 = true := by decide +kernel
theorem part118494 : scan (.fork 59 deck) 1 7 5 f118494 4 10467 17550 = true := by decide +kernel
theorem part118496 : scan (.fork 59 deck) 1 7 5 f118496 4 12467 17552 = true := by decide +kernel
theorem part118498 : scan (.fork 59 deck) 1 7 5 f118498 4 14467 17554 = true := by decide +kernel
theorem part6236 : scan (.fork 59 deck) 1 7 6 f6236 3 467 1754 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part118484
  · apply takeCell
    · decide +kernel
    · exact part118485
  · apply takeCell
    · decide +kernel
    · exact part118486
  · apply takeCell
    · decide +kernel
    · exact part118487
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118489
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118491
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118493
  · apply takeCell
    · decide +kernel
    · exact part118494
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118496
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118498
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6237 : scan (.fork 59 deck) 1 7 6 f6237 3 567 1755 = true := by decide +kernel
theorem part118523 : scan (.fork 59 deck) 1 7 5 f118523 4 1667 17561 = true := by decide +kernel
theorem part118527 : scan (.fork 59 deck) 1 7 5 f118527 4 5667 17565 = true := by decide +kernel
theorem part118528 : scan (.fork 59 deck) 1 7 5 f118528 4 6667 17566 = true := by decide +kernel
theorem part118529 : scan (.fork 59 deck) 1 7 5 f118529 4 7667 17567 = true := by decide +kernel
theorem part118531 : scan (.fork 59 deck) 1 7 5 f118531 4 9667 17569 = true := by decide +kernel
theorem part118532 : scan (.fork 59 deck) 1 7 5 f118532 4 10667 17570 = true := by decide +kernel
theorem part118534 : scan (.fork 59 deck) 1 7 5 f118534 4 12667 17572 = true := by decide +kernel
theorem part118536 : scan (.fork 59 deck) 1 7 5 f118536 4 14667 17574 = true := by decide +kernel
theorem part118537 : scan (.fork 59 deck) 1 7 5 f118537 4 15667 17575 = true := by decide +kernel
theorem part118538 : scan (.fork 59 deck) 1 7 5 f118538 4 16667 17576 = true := by decide +kernel
theorem part118539 : scan (.fork 59 deck) 1 7 5 f118539 4 17667 17577 = true := by decide +kernel
theorem part118540 : scan (.fork 59 deck) 1 7 5 f118540 4 18667 17578 = true := by decide +kernel
theorem part6238 : scan (.fork 59 deck) 1 7 6 f6238 3 667 1756 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118523
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118527
  · apply takeCell
    · decide +kernel
    · exact part118528
  · apply takeCell
    · decide +kernel
    · exact part118529
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118531
  · apply takeCell
    · decide +kernel
    · exact part118532
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118534
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118536
  · apply takeCell
    · decide +kernel
    · exact part118537
  · apply takeCell
    · decide +kernel
    · exact part118538
  · apply takeCell
    · decide +kernel
    · exact part118539
  · apply takeCell
    · decide +kernel
    · exact part118540

theorem part6239 : scan (.fork 59 deck) 1 7 6 f6239 3 767 1757 = true := by decide +kernel
theorem part118561 : scan (.fork 59 deck) 1 7 5 f118561 4 1867 17581 = true := by decide +kernel
theorem part118567 : scan (.fork 59 deck) 1 7 5 f118567 4 7867 17587 = true := by decide +kernel
theorem part118568 : scan (.fork 59 deck) 1 7 5 f118568 4 8867 17588 = true := by decide +kernel
theorem part118569 : scan (.fork 59 deck) 1 7 5 f118569 4 9867 17589 = true := by decide +kernel
theorem part118570 : scan (.fork 59 deck) 1 7 5 f118570 4 10867 17590 = true := by decide +kernel
theorem part118571 : scan (.fork 59 deck) 1 7 5 f118571 4 11867 17591 = true := by decide +kernel
theorem part118572 : scan (.fork 59 deck) 1 7 5 f118572 4 12867 17592 = true := by decide +kernel
theorem part118573 : scan (.fork 59 deck) 1 7 5 f118573 4 13867 17593 = true := by decide +kernel
theorem part118574 : scan (.fork 59 deck) 1 7 5 f118574 4 14867 17594 = true := by decide +kernel
theorem part118576 : scan (.fork 59 deck) 1 7 5 f118576 4 16867 17596 = true := by decide +kernel
theorem part118578 : scan (.fork 59 deck) 1 7 5 f118578 4 18867 17598 = true := by decide +kernel
theorem part6240 : scan (.fork 59 deck) 1 7 6 f6240 3 867 1758 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118561
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118567
  · apply takeCell
    · decide +kernel
    · exact part118568
  · apply takeCell
    · decide +kernel
    · exact part118569
  · apply takeCell
    · decide +kernel
    · exact part118570
  · apply takeCell
    · decide +kernel
    · exact part118571
  · apply takeCell
    · decide +kernel
    · exact part118572
  · apply takeCell
    · decide +kernel
    · exact part118573
  · apply takeCell
    · decide +kernel
    · exact part118574
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118576
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118578

theorem part118585 : scan (.fork 59 deck) 1 7 5 f118585 4 6967 17596 = true := by decide +kernel
theorem part118587 : scan (.fork 59 deck) 1 7 5 f118587 4 8967 17598 = true := by decide +kernel
theorem part118589 : scan (.fork 59 deck) 1 7 5 f118589 4 10967 17600 = true := by decide +kernel
theorem part118592 : scan (.fork 59 deck) 1 7 5 f118592 4 13967 17603 = true := by decide +kernel
theorem part118593 : scan (.fork 59 deck) 1 7 5 f118593 4 14967 17604 = true := by decide +kernel
theorem part118594 : scan (.fork 59 deck) 1 7 5 f118594 4 15967 17605 = true := by decide +kernel
theorem part118595 : scan (.fork 59 deck) 1 7 5 f118595 4 16967 17606 = true := by decide +kernel
theorem part6241 : scan (.fork 59 deck) 1 7 6 f6241 3 967 1759 = true := by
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
    · exact part118585
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118587
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118589
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118592
  · apply takeCell
    · decide +kernel
    · exact part118593
  · apply takeCell
    · decide +kernel
    · exact part118594
  · apply takeCell
    · decide +kernel
    · exact part118595
  · decide +kernel
  · decide +kernel

theorem part6242 : scan (.fork 59 deck) 1 7 6 f6242 3 1067 1760 = true := by decide +kernel
theorem part6246 : scan (.fork 59 deck) 1 7 6 f6246 3 1467 1764 = true := by decide +kernel
theorem part6250 : scan (.fork 59 deck) 1 7 6 f6250 3 1867 1768 = true := by decide +kernel
theorem part328 : scan (.fork 59 deck) 1 7 7 f328 2 67 175 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6232
  · apply takeCell
    · decide +kernel
    · exact part6233
  · apply takeCell
    · decide +kernel
    · exact part6234
  · apply takeCell
    · decide +kernel
    · exact part6235
  · apply takeCell
    · decide +kernel
    · exact part6236
  · apply takeCell
    · decide +kernel
    · exact part6237
  · apply takeCell
    · decide +kernel
    · exact part6238
  · apply takeCell
    · decide +kernel
    · exact part6239
  · apply takeCell
    · decide +kernel
    · exact part6240
  · apply takeCell
    · decide +kernel
    · exact part6241
  · apply takeCell
    · decide +kernel
    · exact part6242
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6246
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6250

theorem part6255 : scan (.fork 59 deck) 1 7 6 f6255 3 477 1764 = true := by decide +kernel
theorem part6258 : scan (.fork 59 deck) 1 7 6 f6258 3 777 1767 = true := by decide +kernel
theorem part6259 : scan (.fork 59 deck) 1 7 6 f6259 3 877 1768 = true := by decide +kernel
theorem part118949 : scan (.fork 59 deck) 1 7 5 f118949 4 9977 17699 = true := by decide +kernel
theorem part118951 : scan (.fork 59 deck) 1 7 5 f118951 4 11977 17701 = true := by decide +kernel
theorem part118954 : scan (.fork 59 deck) 1 7 5 f118954 4 14977 17704 = true := by decide +kernel
theorem part118955 : scan (.fork 59 deck) 1 7 5 f118955 4 15977 17705 = true := by decide +kernel
theorem part118956 : scan (.fork 59 deck) 1 7 5 f118956 4 16977 17706 = true := by decide +kernel
theorem part6260 : scan (.fork 59 deck) 1 7 6 f6260 3 977 1769 = true := by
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
    · exact part118949
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118951
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part118954
  · apply takeCell
    · decide +kernel
    · exact part118955
  · apply takeCell
    · decide +kernel
    · exact part118956
  · decide +kernel
  · decide +kernel

theorem part6262 : scan (.fork 59 deck) 1 7 6 f6262 3 1177 1771 = true := by decide +kernel
theorem part6263 : scan (.fork 59 deck) 1 7 6 f6263 3 1277 1772 = true := by decide +kernel
theorem part119018 : scan (.fork 59 deck) 1 7 5 f119018 4 3377 17732 = true := by decide +kernel
theorem part119020 : scan (.fork 59 deck) 1 7 5 f119020 4 5377 17734 = true := by decide +kernel
theorem part119022 : scan (.fork 59 deck) 1 7 5 f119022 4 7377 17736 = true := by decide +kernel
theorem part119024 : scan (.fork 59 deck) 1 7 5 f119024 4 9377 17738 = true := by decide +kernel
theorem part119025 : scan (.fork 59 deck) 1 7 5 f119025 4 10377 17739 = true := by decide +kernel
theorem part119027 : scan (.fork 59 deck) 1 7 5 f119027 4 12377 17741 = true := by decide +kernel
theorem part119030 : scan (.fork 59 deck) 1 7 5 f119030 4 15377 17744 = true := by decide +kernel
theorem part119031 : scan (.fork 59 deck) 1 7 5 f119031 4 16377 17745 = true := by decide +kernel
theorem part119032 : scan (.fork 59 deck) 1 7 5 f119032 4 17377 17746 = true := by decide +kernel
theorem part119033 : scan (.fork 59 deck) 1 7 5 f119033 4 18377 17747 = true := by decide +kernel
theorem part119034 : scan (.fork 59 deck) 1 7 5 f119034 4 19377 17748 = true := by decide +kernel
theorem part6264 : scan (.fork 59 deck) 1 7 6 f6264 3 1377 1773 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119018
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119020
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119022
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119024
  · apply takeCell
    · decide +kernel
    · exact part119025
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119027
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119030
  · apply takeCell
    · decide +kernel
    · exact part119031
  · apply takeCell
    · decide +kernel
    · exact part119032
  · apply takeCell
    · decide +kernel
    · exact part119033
  · apply takeCell
    · decide +kernel
    · exact part119034

theorem part6265 : scan (.fork 59 deck) 1 7 6 f6265 3 1477 1774 = true := by decide +kernel
theorem part119058 : scan (.fork 59 deck) 1 7 5 f119058 4 5577 17754 = true := by decide +kernel
theorem part119060 : scan (.fork 59 deck) 1 7 5 f119060 4 7577 17756 = true := by decide +kernel
theorem part119061 : scan (.fork 59 deck) 1 7 5 f119061 4 8577 17757 = true := by decide +kernel
theorem part119062 : scan (.fork 59 deck) 1 7 5 f119062 4 9577 17758 = true := by decide +kernel
theorem part119063 : scan (.fork 59 deck) 1 7 5 f119063 4 10577 17759 = true := by decide +kernel
theorem part119064 : scan (.fork 59 deck) 1 7 5 f119064 4 11577 17760 = true := by decide +kernel
theorem part119067 : scan (.fork 59 deck) 1 7 5 f119067 4 14577 17763 = true := by decide +kernel
theorem part119069 : scan (.fork 59 deck) 1 7 5 f119069 4 16577 17765 = true := by decide +kernel
theorem part6266 : scan (.fork 59 deck) 1 7 6 f6266 3 1577 1775 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119058
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119060
  · apply takeCell
    · decide +kernel
    · exact part119061
  · apply takeCell
    · decide +kernel
    · exact part119062
  · apply takeCell
    · decide +kernel
    · exact part119063
  · apply takeCell
    · decide +kernel
    · exact part119064
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119067
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119069
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6267 : scan (.fork 59 deck) 1 7 6 f6267 3 1677 1776 = true := by decide +kernel
theorem part119097 : scan (.fork 59 deck) 1 7 5 f119097 4 6777 17775 = true := by decide +kernel
theorem part119098 : scan (.fork 59 deck) 1 7 5 f119098 4 7777 17776 = true := by decide +kernel
theorem part119100 : scan (.fork 59 deck) 1 7 5 f119100 4 9777 17778 = true := by decide +kernel
theorem part119104 : scan (.fork 59 deck) 1 7 5 f119104 4 13777 17782 = true := by decide +kernel
theorem part119107 : scan (.fork 59 deck) 1 7 5 f119107 4 16777 17785 = true := by decide +kernel
theorem part119108 : scan (.fork 59 deck) 1 7 5 f119108 4 17777 17786 = true := by decide +kernel
theorem part119109 : scan (.fork 59 deck) 1 7 5 f119109 4 18777 17787 = true := by decide +kernel
theorem part119110 : scan (.fork 59 deck) 1 7 5 f119110 4 19777 17788 = true := by decide +kernel
theorem part6268 : scan (.fork 59 deck) 1 7 6 f6268 3 1777 1777 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119097
  · apply takeCell
    · decide +kernel
    · exact part119098
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119100
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119104
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119107
  · apply takeCell
    · decide +kernel
    · exact part119108
  · apply takeCell
    · decide +kernel
    · exact part119109
  · apply takeCell
    · decide +kernel
    · exact part119110

theorem part119111 : scan (.fork 59 deck) 1 7 5 f119111 4 1877 17780 = true := by decide +kernel
theorem part119112 : scan (.fork 59 deck) 1 7 5 f119112 4 2877 17781 = true := by decide +kernel
theorem part119114 : scan (.fork 59 deck) 1 7 5 f119114 4 4877 17783 = true := by decide +kernel
theorem part119117 : scan (.fork 59 deck) 1 7 5 f119117 4 7877 17786 = true := by decide +kernel
theorem part119120 : scan (.fork 59 deck) 1 7 5 f119120 4 10877 17789 = true := by decide +kernel
theorem part6269 : scan (.fork 59 deck) 1 7 6 f6269 3 1877 1778 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part119111
  · apply takeCell
    · decide +kernel
    · exact part119112
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119114
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119117
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119120
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part329 : scan (.fork 59 deck) 1 7 7 f329 2 77 176 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6255
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6258
  · apply takeCell
    · decide +kernel
    · exact part6259
  · apply takeCell
    · decide +kernel
    · exact part6260
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6262
  · apply takeCell
    · decide +kernel
    · exact part6263
  · apply takeCell
    · decide +kernel
    · exact part6264
  · apply takeCell
    · decide +kernel
    · exact part6265
  · apply takeCell
    · decide +kernel
    · exact part6266
  · apply takeCell
    · decide +kernel
    · exact part6267
  · apply takeCell
    · decide +kernel
    · exact part6268
  · apply takeCell
    · decide +kernel
    · exact part6269

theorem part119130 : scan (.fork 59 deck) 1 7 5 f119130 4 87 17700 = true := by decide +kernel
theorem part119131 : scan (.fork 59 deck) 1 7 5 f119131 4 1087 17701 = true := by decide +kernel
theorem part119134 : scan (.fork 59 deck) 1 7 5 f119134 4 4087 17704 = true := by decide +kernel
theorem part119135 : scan (.fork 59 deck) 1 7 5 f119135 4 5087 17705 = true := by decide +kernel
theorem part119136 : scan (.fork 59 deck) 1 7 5 f119136 4 6087 17706 = true := by decide +kernel
theorem part119139 : scan (.fork 59 deck) 1 7 5 f119139 4 9087 17709 = true := by decide +kernel
theorem part6270 : scan (.fork 59 deck) 1 7 6 f6270 3 87 1770 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part119130
  · apply takeCell
    · decide +kernel
    · exact part119131
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119134
  · apply takeCell
    · decide +kernel
    · exact part119135
  · apply takeCell
    · decide +kernel
    · exact part119136
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119139
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6271 : scan (.fork 59 deck) 1 7 6 f6271 3 187 1771 = true := by decide +kernel
theorem part119168 : scan (.fork 59 deck) 1 7 5 f119168 4 287 17720 = true := by decide +kernel
theorem part119169 : scan (.fork 59 deck) 1 7 5 f119169 4 1287 17721 = true := by decide +kernel
theorem part119170 : scan (.fork 59 deck) 1 7 5 f119170 4 2287 17722 = true := by decide +kernel
theorem part119175 : scan (.fork 59 deck) 1 7 5 f119175 4 7287 17727 = true := by decide +kernel
theorem part119176 : scan (.fork 59 deck) 1 7 5 f119176 4 8287 17728 = true := by decide +kernel
theorem part119178 : scan (.fork 59 deck) 1 7 5 f119178 4 10287 17730 = true := by decide +kernel
theorem part119179 : scan (.fork 59 deck) 1 7 5 f119179 4 11287 17731 = true := by decide +kernel
theorem part6272 : scan (.fork 59 deck) 1 7 6 f6272 3 287 1772 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part119168
  · apply takeCell
    · decide +kernel
    · exact part119169
  · apply takeCell
    · decide +kernel
    · exact part119170
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119175
  · apply takeCell
    · decide +kernel
    · exact part119176
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119178
  · apply takeCell
    · decide +kernel
    · exact part119179
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6273 : scan (.fork 59 deck) 1 7 6 f6273 3 387 1773 = true := by decide +kernel
theorem part119208 : scan (.fork 59 deck) 1 7 5 f119208 4 2487 17742 = true := by decide +kernel
theorem part119209 : scan (.fork 59 deck) 1 7 5 f119209 4 3487 17743 = true := by decide +kernel
theorem part119210 : scan (.fork 59 deck) 1 7 5 f119210 4 4487 17744 = true := by decide +kernel
theorem part119212 : scan (.fork 59 deck) 1 7 5 f119212 4 6487 17746 = true := by decide +kernel
theorem part119214 : scan (.fork 59 deck) 1 7 5 f119214 4 8487 17748 = true := by decide +kernel
theorem part119216 : scan (.fork 59 deck) 1 7 5 f119216 4 10487 17750 = true := by decide +kernel
theorem part119218 : scan (.fork 59 deck) 1 7 5 f119218 4 12487 17752 = true := by decide +kernel
theorem part119219 : scan (.fork 59 deck) 1 7 5 f119219 4 13487 17753 = true := by decide +kernel
theorem part6274 : scan (.fork 59 deck) 1 7 6 f6274 3 487 1774 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119208
  · apply takeCell
    · decide +kernel
    · exact part119209
  · apply takeCell
    · decide +kernel
    · exact part119210
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119212
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119214
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119216
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119218
  · apply takeCell
    · decide +kernel
    · exact part119219
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6275 : scan (.fork 59 deck) 1 7 6 f6275 3 587 1775 = true := by decide +kernel
theorem part6276 : scan (.fork 59 deck) 1 7 6 f6276 3 687 1776 = true := by decide +kernel
theorem part6277 : scan (.fork 59 deck) 1 7 6 f6277 3 787 1777 = true := by decide +kernel
theorem part119282 : scan (.fork 59 deck) 1 7 5 f119282 4 887 17780 = true := by decide +kernel
theorem part119284 : scan (.fork 59 deck) 1 7 5 f119284 4 2887 17782 = true := by decide +kernel
theorem part119285 : scan (.fork 59 deck) 1 7 5 f119285 4 3887 17783 = true := by decide +kernel
theorem part119286 : scan (.fork 59 deck) 1 7 5 f119286 4 4887 17784 = true := by decide +kernel
theorem part119287 : scan (.fork 59 deck) 1 7 5 f119287 4 5887 17785 = true := by decide +kernel
theorem part119288 : scan (.fork 59 deck) 1 7 5 f119288 4 6887 17786 = true := by decide +kernel
theorem part119290 : scan (.fork 59 deck) 1 7 5 f119290 4 8887 17788 = true := by decide +kernel
theorem part119294 : scan (.fork 59 deck) 1 7 5 f119294 4 12887 17792 = true := by decide +kernel
theorem part119296 : scan (.fork 59 deck) 1 7 5 f119296 4 14887 17794 = true := by decide +kernel
theorem part119298 : scan (.fork 59 deck) 1 7 5 f119298 4 16887 17796 = true := by decide +kernel
theorem part119299 : scan (.fork 59 deck) 1 7 5 f119299 4 17887 17797 = true := by decide +kernel
theorem part6278 : scan (.fork 59 deck) 1 7 6 f6278 3 887 1778 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part119282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119284
  · apply takeCell
    · decide +kernel
    · exact part119285
  · apply takeCell
    · decide +kernel
    · exact part119286
  · apply takeCell
    · decide +kernel
    · exact part119287
  · apply takeCell
    · decide +kernel
    · exact part119288
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119294
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119296
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119298
  · apply takeCell
    · decide +kernel
    · exact part119299
  · decide +kernel

theorem part6280 : scan (.fork 59 deck) 1 7 6 f6280 3 1087 1780 = true := by decide +kernel
theorem part119340 : scan (.fork 59 deck) 1 7 5 f119340 4 2187 17811 = true := by decide +kernel
theorem part119348 : scan (.fork 59 deck) 1 7 5 f119348 4 10187 17819 = true := by decide +kernel
theorem part119349 : scan (.fork 59 deck) 1 7 5 f119349 4 11187 17820 = true := by decide +kernel
theorem part119351 : scan (.fork 59 deck) 1 7 5 f119351 4 13187 17822 = true := by decide +kernel
theorem part119353 : scan (.fork 59 deck) 1 7 5 f119353 4 15187 17824 = true := by decide +kernel
theorem part6281 : scan (.fork 59 deck) 1 7 6 f6281 3 1187 1781 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119340
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119348
  · apply takeCell
    · decide +kernel
    · exact part119349
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119351
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119353
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6286 : scan (.fork 59 deck) 1 7 6 f6286 3 1687 1786 = true := by decide +kernel
theorem part330 : scan (.fork 59 deck) 1 7 7 f330 2 87 177 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6270
  · apply takeCell
    · decide +kernel
    · exact part6271
  · apply takeCell
    · decide +kernel
    · exact part6272
  · apply takeCell
    · decide +kernel
    · exact part6273
  · apply takeCell
    · decide +kernel
    · exact part6274
  · apply takeCell
    · decide +kernel
    · exact part6275
  · apply takeCell
    · decide +kernel
    · exact part6276
  · apply takeCell
    · decide +kernel
    · exact part6277
  · apply takeCell
    · decide +kernel
    · exact part6278
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6280
  · apply takeCell
    · decide +kernel
    · exact part6281
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6286
  · decide +kernel
  · decide +kernel

theorem part6294 : scan (.fork 59 deck) 1 7 6 f6294 3 597 1785 = true := by decide +kernel
theorem part6298 : scan (.fork 59 deck) 1 7 6 f6298 3 997 1789 = true := by decide +kernel
theorem part6301 : scan (.fork 59 deck) 1 7 6 f6301 3 1297 1792 = true := by decide +kernel
theorem part6303 : scan (.fork 59 deck) 1 7 6 f6303 3 1497 1794 = true := by decide +kernel
theorem part6304 : scan (.fork 59 deck) 1 7 6 f6304 3 1597 1795 = true := by decide +kernel
theorem part6306 : scan (.fork 59 deck) 1 7 6 f6306 3 1797 1797 = true := by decide +kernel
theorem part6307 : scan (.fork 59 deck) 1 7 6 f6307 3 1897 1798 = true := by decide +kernel
theorem part331 : scan (.fork 59 deck) 1 7 7 f331 2 97 178 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6294
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6298
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6301
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6303
  · apply takeCell
    · decide +kernel
    · exact part6304
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6306
  · apply takeCell
    · decide +kernel
    · exact part6307

theorem part6308 : scan (.fork 59 deck) 1 7 6 f6308 3 107 1790 = true := by decide +kernel
theorem part119872 : scan (.fork 59 deck) 1 7 5 f119872 4 1207 17911 = true := by decide +kernel
theorem part119875 : scan (.fork 59 deck) 1 7 5 f119875 4 4207 17914 = true := by decide +kernel
theorem part119879 : scan (.fork 59 deck) 1 7 5 f119879 4 8207 17918 = true := by decide +kernel
theorem part119880 : scan (.fork 59 deck) 1 7 5 f119880 4 9207 17919 = true := by decide +kernel
theorem part119884 : scan (.fork 59 deck) 1 7 5 f119884 4 13207 17923 = true := by decide +kernel
theorem part119887 : scan (.fork 59 deck) 1 7 5 f119887 4 16207 17926 = true := by decide +kernel
theorem part119889 : scan (.fork 59 deck) 1 7 5 f119889 4 18207 17928 = true := by decide +kernel
theorem part6309 : scan (.fork 59 deck) 1 7 6 f6309 3 207 1791 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119872
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119875
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119879
  · apply takeCell
    · decide +kernel
    · exact part119880
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119884
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119887
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119889

theorem part119890 : scan (.fork 59 deck) 1 7 5 f119890 4 307 17920 = true := by decide +kernel
theorem part119891 : scan (.fork 59 deck) 1 7 5 f119891 4 1307 17921 = true := by decide +kernel
theorem part119892 : scan (.fork 59 deck) 1 7 5 f119892 4 2307 17922 = true := by decide +kernel
theorem part119894 : scan (.fork 59 deck) 1 7 5 f119894 4 4307 17924 = true := by decide +kernel
theorem part119895 : scan (.fork 59 deck) 1 7 5 f119895 4 5307 17925 = true := by decide +kernel
theorem part119896 : scan (.fork 59 deck) 1 7 5 f119896 4 6307 17926 = true := by decide +kernel
theorem part119898 : scan (.fork 59 deck) 1 7 5 f119898 4 8307 17928 = true := by decide +kernel
theorem part6310 : scan (.fork 59 deck) 1 7 6 f6310 3 307 1792 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part119890
  · apply takeCell
    · decide +kernel
    · exact part119891
  · apply takeCell
    · decide +kernel
    · exact part119892
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119894
  · apply takeCell
    · decide +kernel
    · exact part119895
  · apply takeCell
    · decide +kernel
    · exact part119896
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119898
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

theorem part6311 : scan (.fork 59 deck) 1 7 6 f6311 3 407 1793 = true := by decide +kernel
theorem part6313 : scan (.fork 59 deck) 1 7 6 f6313 3 607 1795 = true := by decide +kernel
theorem part119967 : scan (.fork 59 deck) 1 7 5 f119967 4 1707 17961 = true := by decide +kernel
theorem part119968 : scan (.fork 59 deck) 1 7 5 f119968 4 2707 17962 = true := by decide +kernel
theorem part119971 : scan (.fork 59 deck) 1 7 5 f119971 4 5707 17965 = true := by decide +kernel
theorem part119972 : scan (.fork 59 deck) 1 7 5 f119972 4 6707 17966 = true := by decide +kernel
theorem part119973 : scan (.fork 59 deck) 1 7 5 f119973 4 7707 17967 = true := by decide +kernel
theorem part119976 : scan (.fork 59 deck) 1 7 5 f119976 4 10707 17970 = true := by decide +kernel
theorem part6314 : scan (.fork 59 deck) 1 7 6 f6314 3 707 1796 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119967
  · apply takeCell
    · decide +kernel
    · exact part119968
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119971
  · apply takeCell
    · decide +kernel
    · exact part119972
  · apply takeCell
    · decide +kernel
    · exact part119973
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119976
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part119992 : scan (.fork 59 deck) 1 7 5 f119992 4 7807 17977 = true := by decide +kernel
theorem part119993 : scan (.fork 59 deck) 1 7 5 f119993 4 8807 17978 = true := by decide +kernel
theorem part119994 : scan (.fork 59 deck) 1 7 5 f119994 4 9807 17979 = true := by decide +kernel
theorem part119995 : scan (.fork 59 deck) 1 7 5 f119995 4 10807 17980 = true := by decide +kernel
theorem part120000 : scan (.fork 59 deck) 1 7 5 f120000 4 15807 17985 = true := by decide +kernel
theorem part120001 : scan (.fork 59 deck) 1 7 5 f120001 4 16807 17986 = true := by decide +kernel
theorem part120002 : scan (.fork 59 deck) 1 7 5 f120002 4 17807 17987 = true := by decide +kernel
theorem part6315 : scan (.fork 59 deck) 1 7 6 f6315 3 807 1797 = true := by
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
    · exact part119992
  · apply takeCell
    · decide +kernel
    · exact part119993
  · apply takeCell
    · decide +kernel
    · exact part119994
  · apply takeCell
    · decide +kernel
    · exact part119995
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120000
  · apply takeCell
    · decide +kernel
    · exact part120001
  · apply takeCell
    · decide +kernel
    · exact part120002
  · decide +kernel

theorem part120006 : scan (.fork 59 deck) 1 7 5 f120006 4 2907 17982 = true := by decide +kernel
theorem part120008 : scan (.fork 59 deck) 1 7 5 f120008 4 4907 17984 = true := by decide +kernel
theorem part120009 : scan (.fork 59 deck) 1 7 5 f120009 4 5907 17985 = true := by decide +kernel
theorem part120010 : scan (.fork 59 deck) 1 7 5 f120010 4 6907 17986 = true := by decide +kernel
theorem part120019 : scan (.fork 59 deck) 1 7 5 f120019 4 15907 17995 = true := by decide +kernel
theorem part6316 : scan (.fork 59 deck) 1 7 6 f6316 3 907 1798 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120008
  · apply takeCell
    · decide +kernel
    · exact part120009
  · apply takeCell
    · decide +kernel
    · exact part120010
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
    · exact part120019
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part120032 : scan (.fork 59 deck) 1 7 5 f120032 4 10007 17999 = true := by decide +kernel
theorem part120033 : scan (.fork 59 deck) 1 7 5 f120033 4 11007 18000 = true := by decide +kernel
theorem part120034 : scan (.fork 59 deck) 1 7 5 f120034 4 12007 18001 = true := by decide +kernel
theorem part120035 : scan (.fork 59 deck) 1 7 5 f120035 4 13007 18002 = true := by decide +kernel
theorem part120036 : scan (.fork 59 deck) 1 7 5 f120036 4 14007 18003 = true := by decide +kernel
theorem part120037 : scan (.fork 59 deck) 1 7 5 f120037 4 15007 18004 = true := by decide +kernel
theorem part120038 : scan (.fork 59 deck) 1 7 5 f120038 4 16007 18005 = true := by decide +kernel
theorem part120039 : scan (.fork 59 deck) 1 7 5 f120039 4 17007 18006 = true := by decide +kernel
theorem part120040 : scan (.fork 59 deck) 1 7 5 f120040 4 18007 18007 = true := by decide +kernel
theorem part6317 : scan (.fork 59 deck) 1 7 6 f6317 3 1007 1799 = true := by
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
    · exact part120032
  · apply takeCell
    · decide +kernel
    · exact part120033
  · apply takeCell
    · decide +kernel
    · exact part120034
  · apply takeCell
    · decide +kernel
    · exact part120035
  · apply takeCell
    · decide +kernel
    · exact part120036
  · apply takeCell
    · decide +kernel
    · exact part120037
  · apply takeCell
    · decide +kernel
    · exact part120038
  · apply takeCell
    · decide +kernel
    · exact part120039
  · apply takeCell
    · decide +kernel
    · exact part120040
  · decide +kernel

theorem part120043 : scan (.fork 59 deck) 1 7 5 f120043 4 2107 18001 = true := by decide +kernel
theorem part120044 : scan (.fork 59 deck) 1 7 5 f120044 4 3107 18002 = true := by decide +kernel
theorem part120045 : scan (.fork 59 deck) 1 7 5 f120045 4 4107 18003 = true := by decide +kernel
theorem part120046 : scan (.fork 59 deck) 1 7 5 f120046 4 5107 18004 = true := by decide +kernel
theorem part120047 : scan (.fork 59 deck) 1 7 5 f120047 4 6107 18005 = true := by decide +kernel
theorem part120050 : scan (.fork 59 deck) 1 7 5 f120050 4 9107 18008 = true := by decide +kernel
theorem part120051 : scan (.fork 59 deck) 1 7 5 f120051 4 10107 18009 = true := by decide +kernel
theorem part120052 : scan (.fork 59 deck) 1 7 5 f120052 4 11107 18010 = true := by decide +kernel
theorem part120053 : scan (.fork 59 deck) 1 7 5 f120053 4 12107 18011 = true := by decide +kernel
theorem part120054 : scan (.fork 59 deck) 1 7 5 f120054 4 13107 18012 = true := by decide +kernel
theorem part120055 : scan (.fork 59 deck) 1 7 5 f120055 4 14107 18013 = true := by decide +kernel
theorem part120056 : scan (.fork 59 deck) 1 7 5 f120056 4 15107 18014 = true := by decide +kernel
theorem part120058 : scan (.fork 59 deck) 1 7 5 f120058 4 17107 18016 = true := by decide +kernel
theorem part120059 : scan (.fork 59 deck) 1 7 5 f120059 4 18107 18017 = true := by decide +kernel
theorem part120060 : scan (.fork 59 deck) 1 7 5 f120060 4 19107 18018 = true := by decide +kernel
theorem part6318 : scan (.fork 59 deck) 1 7 6 f6318 3 1107 1800 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120043
  · apply takeCell
    · decide +kernel
    · exact part120044
  · apply takeCell
    · decide +kernel
    · exact part120045
  · apply takeCell
    · decide +kernel
    · exact part120046
  · apply takeCell
    · decide +kernel
    · exact part120047
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120050
  · apply takeCell
    · decide +kernel
    · exact part120051
  · apply takeCell
    · decide +kernel
    · exact part120052
  · apply takeCell
    · decide +kernel
    · exact part120053
  · apply takeCell
    · decide +kernel
    · exact part120054
  · apply takeCell
    · decide +kernel
    · exact part120055
  · apply takeCell
    · decide +kernel
    · exact part120056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120058
  · apply takeCell
    · decide +kernel
    · exact part120059
  · apply takeCell
    · decide +kernel
    · exact part120060

theorem part120064 : scan (.fork 59 deck) 1 7 5 f120064 4 4207 18013 = true := by decide +kernel
theorem part120065 : scan (.fork 59 deck) 1 7 5 f120065 4 5207 18014 = true := by decide +kernel
theorem part120070 : scan (.fork 59 deck) 1 7 5 f120070 4 10207 18019 = true := by decide +kernel
theorem part120074 : scan (.fork 59 deck) 1 7 5 f120074 4 14207 18023 = true := by decide +kernel
theorem part120079 : scan (.fork 59 deck) 1 7 5 f120079 4 19207 18028 = true := by decide +kernel
theorem part6319 : scan (.fork 59 deck) 1 7 6 f6319 3 1207 1801 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120064
  · apply takeCell
    · decide +kernel
    · exact part120065
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120070
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120074
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120079

theorem part120081 : scan (.fork 59 deck) 1 7 5 f120081 4 2307 18021 = true := by decide +kernel
theorem part120082 : scan (.fork 59 deck) 1 7 5 f120082 4 3307 18022 = true := by decide +kernel
theorem part120085 : scan (.fork 59 deck) 1 7 5 f120085 4 6307 18025 = true := by decide +kernel
theorem part120086 : scan (.fork 59 deck) 1 7 5 f120086 4 7307 18026 = true := by decide +kernel
theorem part120090 : scan (.fork 59 deck) 1 7 5 f120090 4 11307 18030 = true := by decide +kernel
theorem part120091 : scan (.fork 59 deck) 1 7 5 f120091 4 12307 18031 = true := by decide +kernel
theorem part120092 : scan (.fork 59 deck) 1 7 5 f120092 4 13307 18032 = true := by decide +kernel
theorem part120097 : scan (.fork 59 deck) 1 7 5 f120097 4 18307 18037 = true := by decide +kernel
theorem part120098 : scan (.fork 59 deck) 1 7 5 f120098 4 19307 18038 = true := by decide +kernel
theorem part6320 : scan (.fork 59 deck) 1 7 6 f6320 3 1307 1802 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120081
  · apply takeCell
    · decide +kernel
    · exact part120082
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120085
  · apply takeCell
    · decide +kernel
    · exact part120086
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120090
  · apply takeCell
    · decide +kernel
    · exact part120091
  · apply takeCell
    · decide +kernel
    · exact part120092
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120097
  · apply takeCell
    · decide +kernel
    · exact part120098

theorem part120102 : scan (.fork 59 deck) 1 7 5 f120102 4 4407 18033 = true := by decide +kernel
theorem part120103 : scan (.fork 59 deck) 1 7 5 f120103 4 5407 18034 = true := by decide +kernel
theorem part120108 : scan (.fork 59 deck) 1 7 5 f120108 4 10407 18039 = true := by decide +kernel
theorem part120110 : scan (.fork 59 deck) 1 7 5 f120110 4 12407 18041 = true := by decide +kernel
theorem part120111 : scan (.fork 59 deck) 1 7 5 f120111 4 13407 18042 = true := by decide +kernel
theorem part120112 : scan (.fork 59 deck) 1 7 5 f120112 4 14407 18043 = true := by decide +kernel
theorem part6321 : scan (.fork 59 deck) 1 7 6 f6321 3 1407 1803 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120102
  · apply takeCell
    · decide +kernel
    · exact part120103
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120108
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120110
  · apply takeCell
    · decide +kernel
    · exact part120111
  · apply takeCell
    · decide +kernel
    · exact part120112
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6322 : scan (.fork 59 deck) 1 7 6 f6322 3 1507 1804 = true := by decide +kernel
theorem part6323 : scan (.fork 59 deck) 1 7 6 f6323 3 1607 1805 = true := by decide +kernel
theorem part6325 : scan (.fork 59 deck) 1 7 6 f6325 3 1807 1807 = true := by decide +kernel
theorem part6326 : scan (.fork 59 deck) 1 7 6 f6326 3 1907 1808 = true := by decide +kernel
theorem part332 : scan (.fork 59 deck) 1 7 7 f332 2 107 179 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6308
  · apply takeCell
    · decide +kernel
    · exact part6309
  · apply takeCell
    · decide +kernel
    · exact part6310
  · apply takeCell
    · decide +kernel
    · exact part6311
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6313
  · apply takeCell
    · decide +kernel
    · exact part6314
  · apply takeCell
    · decide +kernel
    · exact part6315
  · apply takeCell
    · decide +kernel
    · exact part6316
  · apply takeCell
    · decide +kernel
    · exact part6317
  · apply takeCell
    · decide +kernel
    · exact part6318
  · apply takeCell
    · decide +kernel
    · exact part6319
  · apply takeCell
    · decide +kernel
    · exact part6320
  · apply takeCell
    · decide +kernel
    · exact part6321
  · apply takeCell
    · decide +kernel
    · exact part6322
  · apply takeCell
    · decide +kernel
    · exact part6323
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6325
  · apply takeCell
    · decide +kernel
    · exact part6326

theorem part6331 : scan (.fork 59 deck) 1 7 6 f6331 3 517 1804 = true := by decide +kernel
theorem part120388 : scan (.fork 59 deck) 1 7 5 f120388 4 5017 18094 = true := by decide +kernel
theorem part120389 : scan (.fork 59 deck) 1 7 5 f120389 4 6017 18095 = true := by decide +kernel
theorem part120391 : scan (.fork 59 deck) 1 7 5 f120391 4 8017 18097 = true := by decide +kernel
theorem part120393 : scan (.fork 59 deck) 1 7 5 f120393 4 10017 18099 = true := by decide +kernel
theorem part120395 : scan (.fork 59 deck) 1 7 5 f120395 4 12017 18101 = true := by decide +kernel
theorem part120398 : scan (.fork 59 deck) 1 7 5 f120398 4 15017 18104 = true := by decide +kernel
theorem part120400 : scan (.fork 59 deck) 1 7 5 f120400 4 17017 18106 = true := by decide +kernel
theorem part6336 : scan (.fork 59 deck) 1 7 6 f6336 3 1017 1809 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120388
  · apply takeCell
    · decide +kernel
    · exact part120389
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120391
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120393
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120395
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120398
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120400
  · decide +kernel
  · decide +kernel

theorem part6341 : scan (.fork 59 deck) 1 7 6 f6341 3 1517 1814 = true := by decide +kernel
theorem part120498 : scan (.fork 59 deck) 1 7 5 f120498 4 1617 18150 = true := by decide +kernel
theorem part120500 : scan (.fork 59 deck) 1 7 5 f120500 4 3617 18152 = true := by decide +kernel
theorem part120506 : scan (.fork 59 deck) 1 7 5 f120506 4 9617 18158 = true := by decide +kernel
theorem part120507 : scan (.fork 59 deck) 1 7 5 f120507 4 10617 18159 = true := by decide +kernel
theorem part120509 : scan (.fork 59 deck) 1 7 5 f120509 4 12617 18161 = true := by decide +kernel
theorem part120511 : scan (.fork 59 deck) 1 7 5 f120511 4 14617 18163 = true := by decide +kernel
theorem part6342 : scan (.fork 59 deck) 1 7 6 f6342 3 1617 1815 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part120498
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120500
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120506
  · apply takeCell
    · decide +kernel
    · exact part120507
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120509
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120511
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6343 : scan (.fork 59 deck) 1 7 6 f6343 3 1717 1816 = true := by decide +kernel
theorem part6344 : scan (.fork 59 deck) 1 7 6 f6344 3 1817 1817 = true := by decide +kernel
theorem part6345 : scan (.fork 59 deck) 1 7 6 f6345 3 1917 1818 = true := by decide +kernel
theorem part333 : scan (.fork 59 deck) 1 7 7 f333 2 117 180 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6331
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6336
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6341
  · apply takeCell
    · decide +kernel
    · exact part6342
  · apply takeCell
    · decide +kernel
    · exact part6343
  · apply takeCell
    · decide +kernel
    · exact part6344
  · apply takeCell
    · decide +kernel
    · exact part6345

theorem part6346 : scan (.fork 59 deck) 1 7 6 f6346 3 127 1810 = true := by decide +kernel
theorem part6347 : scan (.fork 59 deck) 1 7 6 f6347 3 227 1811 = true := by decide +kernel
theorem part6348 : scan (.fork 59 deck) 1 7 6 f6348 3 327 1812 = true := by decide +kernel
theorem part120642 : scan (.fork 59 deck) 1 7 5 f120642 4 11427 18141 = true := by decide +kernel
theorem part120647 : scan (.fork 59 deck) 1 7 5 f120647 4 16427 18146 = true := by decide +kernel
theorem part120648 : scan (.fork 59 deck) 1 7 5 f120648 4 17427 18147 = true := by decide +kernel
theorem part120649 : scan (.fork 59 deck) 1 7 5 f120649 4 18427 18148 = true := by decide +kernel
theorem part6349 : scan (.fork 59 deck) 1 7 6 f6349 3 427 1813 = true := by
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
    · exact part120642
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120647
  · apply takeCell
    · decide +kernel
    · exact part120648
  · apply takeCell
    · decide +kernel
    · exact part120649

theorem part120651 : scan (.fork 59 deck) 1 7 5 f120651 4 1527 18141 = true := by decide +kernel
theorem part120652 : scan (.fork 59 deck) 1 7 5 f120652 4 2527 18142 = true := by decide +kernel
theorem part120656 : scan (.fork 59 deck) 1 7 5 f120656 4 6527 18146 = true := by decide +kernel
theorem part6350 : scan (.fork 59 deck) 1 7 6 f6350 3 527 1814 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120651
  · apply takeCell
    · decide +kernel
    · exact part120652
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120656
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

theorem part6351 : scan (.fork 59 deck) 1 7 6 f6351 3 627 1815 = true := by decide +kernel
theorem part120688 : scan (.fork 59 deck) 1 7 5 f120688 4 727 18160 = true := by decide +kernel
theorem part120689 : scan (.fork 59 deck) 1 7 5 f120689 4 1727 18161 = true := by decide +kernel
theorem part120690 : scan (.fork 59 deck) 1 7 5 f120690 4 2727 18162 = true := by decide +kernel
theorem part120696 : scan (.fork 59 deck) 1 7 5 f120696 4 8727 18168 = true := by decide +kernel
theorem part120698 : scan (.fork 59 deck) 1 7 5 f120698 4 10727 18170 = true := by decide +kernel
theorem part6352 : scan (.fork 59 deck) 1 7 6 f6352 3 727 1816 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part120688
  · apply takeCell
    · decide +kernel
    · exact part120689
  · apply takeCell
    · decide +kernel
    · exact part120690
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120696
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120698
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6353 : scan (.fork 59 deck) 1 7 6 f6353 3 827 1817 = true := by decide +kernel
theorem part120727 : scan (.fork 59 deck) 1 7 5 f120727 4 1927 18181 = true := by decide +kernel
theorem part120728 : scan (.fork 59 deck) 1 7 5 f120728 4 2927 18182 = true := by decide +kernel
theorem part120729 : scan (.fork 59 deck) 1 7 5 f120729 4 3927 18183 = true := by decide +kernel
theorem part120730 : scan (.fork 59 deck) 1 7 5 f120730 4 4927 18184 = true := by decide +kernel
theorem part120732 : scan (.fork 59 deck) 1 7 5 f120732 4 6927 18186 = true := by decide +kernel
theorem part120734 : scan (.fork 59 deck) 1 7 5 f120734 4 8927 18188 = true := by decide +kernel
theorem part120736 : scan (.fork 59 deck) 1 7 5 f120736 4 10927 18190 = true := by decide +kernel
theorem part6354 : scan (.fork 59 deck) 1 7 6 f6354 3 927 1818 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120727
  · apply takeCell
    · decide +kernel
    · exact part120728
  · apply takeCell
    · decide +kernel
    · exact part120729
  · apply takeCell
    · decide +kernel
    · exact part120730
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120732
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120734
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120736
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6355 : scan (.fork 59 deck) 1 7 6 f6355 3 1027 1819 = true := by decide +kernel
theorem part6356 : scan (.fork 59 deck) 1 7 6 f6356 3 1127 1820 = true := by decide +kernel
theorem part6357 : scan (.fork 59 deck) 1 7 6 f6357 3 1227 1821 = true := by decide +kernel
theorem part120805 : scan (.fork 59 deck) 1 7 5 f120805 4 4327 18223 = true := by decide +kernel
theorem part120809 : scan (.fork 59 deck) 1 7 5 f120809 4 8327 18227 = true := by decide +kernel
theorem part120810 : scan (.fork 59 deck) 1 7 5 f120810 4 9327 18228 = true := by decide +kernel
theorem part120812 : scan (.fork 59 deck) 1 7 5 f120812 4 11327 18230 = true := by decide +kernel
theorem part120813 : scan (.fork 59 deck) 1 7 5 f120813 4 12327 18231 = true := by decide +kernel
theorem part120814 : scan (.fork 59 deck) 1 7 5 f120814 4 13327 18232 = true := by decide +kernel
theorem part120816 : scan (.fork 59 deck) 1 7 5 f120816 4 15327 18234 = true := by decide +kernel
theorem part120819 : scan (.fork 59 deck) 1 7 5 f120819 4 18327 18237 = true := by decide +kernel
theorem part6358 : scan (.fork 59 deck) 1 7 6 f6358 3 1327 1822 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120805
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120809
  · apply takeCell
    · decide +kernel
    · exact part120810
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120812
  · apply takeCell
    · decide +kernel
    · exact part120813
  · apply takeCell
    · decide +kernel
    · exact part120814
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120816
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part120819
  · decide +kernel

theorem part6360 : scan (.fork 59 deck) 1 7 6 f6360 3 1527 1824 = true := by decide +kernel
theorem part334 : scan (.fork 59 deck) 1 7 7 f334 2 127 181 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6346
  · apply takeCell
    · decide +kernel
    · exact part6347
  · apply takeCell
    · decide +kernel
    · exact part6348
  · apply takeCell
    · decide +kernel
    · exact part6349
  · apply takeCell
    · decide +kernel
    · exact part6350
  · apply takeCell
    · decide +kernel
    · exact part6351
  · apply takeCell
    · decide +kernel
    · exact part6352
  · apply takeCell
    · decide +kernel
    · exact part6353
  · apply takeCell
    · decide +kernel
    · exact part6354
  · apply takeCell
    · decide +kernel
    · exact part6355
  · apply takeCell
    · decide +kernel
    · exact part6356
  · apply takeCell
    · decide +kernel
    · exact part6357
  · apply takeCell
    · decide +kernel
    · exact part6358
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6360
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part121111 : scan (.fork 59 deck) 1 7 5 f121111 4 6037 18295 = true := by decide +kernel
theorem part121112 : scan (.fork 59 deck) 1 7 5 f121112 4 7037 18296 = true := by decide +kernel
theorem part121113 : scan (.fork 59 deck) 1 7 5 f121113 4 8037 18297 = true := by decide +kernel
theorem part121115 : scan (.fork 59 deck) 1 7 5 f121115 4 10037 18299 = true := by decide +kernel
theorem part121116 : scan (.fork 59 deck) 1 7 5 f121116 4 11037 18300 = true := by decide +kernel
theorem part121118 : scan (.fork 59 deck) 1 7 5 f121118 4 13037 18302 = true := by decide +kernel
theorem part121119 : scan (.fork 59 deck) 1 7 5 f121119 4 14037 18303 = true := by decide +kernel
theorem part121120 : scan (.fork 59 deck) 1 7 5 f121120 4 15037 18304 = true := by decide +kernel
theorem part121121 : scan (.fork 59 deck) 1 7 5 f121121 4 16037 18305 = true := by decide +kernel
theorem part121122 : scan (.fork 59 deck) 1 7 5 f121122 4 17037 18306 = true := by decide +kernel
theorem part6374 : scan (.fork 59 deck) 1 7 6 f6374 3 1037 1829 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121111
  · apply takeCell
    · decide +kernel
    · exact part121112
  · apply takeCell
    · decide +kernel
    · exact part121113
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121115
  · apply takeCell
    · decide +kernel
    · exact part121116
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121118
  · apply takeCell
    · decide +kernel
    · exact part121119
  · apply takeCell
    · decide +kernel
    · exact part121120
  · apply takeCell
    · decide +kernel
    · exact part121121
  · apply takeCell
    · decide +kernel
    · exact part121122
  · decide +kernel
  · decide +kernel

theorem part6381 : scan (.fork 59 deck) 1 7 6 f6381 3 1737 1836 = true := by decide +kernel
theorem part121258 : scan (.fork 59 deck) 1 7 5 f121258 4 1837 18370 = true := by decide +kernel
theorem part121259 : scan (.fork 59 deck) 1 7 5 f121259 4 2837 18371 = true := by decide +kernel
theorem part121263 : scan (.fork 59 deck) 1 7 5 f121263 4 6837 18375 = true := by decide +kernel
theorem part121267 : scan (.fork 59 deck) 1 7 5 f121267 4 10837 18379 = true := by decide +kernel
theorem part121268 : scan (.fork 59 deck) 1 7 5 f121268 4 11837 18380 = true := by decide +kernel
theorem part121269 : scan (.fork 59 deck) 1 7 5 f121269 4 12837 18381 = true := by decide +kernel
theorem part121270 : scan (.fork 59 deck) 1 7 5 f121270 4 13837 18382 = true := by decide +kernel
theorem part121274 : scan (.fork 59 deck) 1 7 5 f121274 4 17837 18386 = true := by decide +kernel
theorem part121275 : scan (.fork 59 deck) 1 7 5 f121275 4 18837 18387 = true := by decide +kernel
theorem part121276 : scan (.fork 59 deck) 1 7 5 f121276 4 19837 18388 = true := by decide +kernel
theorem part6382 : scan (.fork 59 deck) 1 7 6 f6382 3 1837 1837 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part121258
  · apply takeCell
    · decide +kernel
    · exact part121259
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121263
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121267
  · apply takeCell
    · decide +kernel
    · exact part121268
  · apply takeCell
    · decide +kernel
    · exact part121269
  · apply takeCell
    · decide +kernel
    · exact part121270
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121274
  · apply takeCell
    · decide +kernel
    · exact part121275
  · apply takeCell
    · decide +kernel
    · exact part121276

theorem part6383 : scan (.fork 59 deck) 1 7 6 f6383 3 1937 1838 = true := by decide +kernel
theorem part335 : scan (.fork 59 deck) 1 7 7 f335 2 137 182 = true := by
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
    · exact part6374
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6381
  · apply takeCell
    · decide +kernel
    · exact part6382
  · apply takeCell
    · decide +kernel
    · exact part6383

theorem part6384 : scan (.fork 59 deck) 1 7 6 f6384 3 147 1830 = true := by decide +kernel
theorem part6385 : scan (.fork 59 deck) 1 7 6 f6385 3 247 1831 = true := by decide +kernel
theorem part6386 : scan (.fork 59 deck) 1 7 6 f6386 3 347 1832 = true := by decide +kernel
theorem part6387 : scan (.fork 59 deck) 1 7 6 f6387 3 447 1833 = true := by decide +kernel
theorem part6388 : scan (.fork 59 deck) 1 7 6 f6388 3 547 1834 = true := by decide +kernel
theorem part6389 : scan (.fork 59 deck) 1 7 6 f6389 3 647 1835 = true := by decide +kernel
theorem part6390 : scan (.fork 59 deck) 1 7 6 f6390 3 747 1836 = true := by decide +kernel
theorem part6391 : scan (.fork 59 deck) 1 7 6 f6391 3 847 1837 = true := by decide +kernel
theorem part121448 : scan (.fork 59 deck) 1 7 5 f121448 4 947 18380 = true := by decide +kernel
theorem part121449 : scan (.fork 59 deck) 1 7 5 f121449 4 1947 18381 = true := by decide +kernel
theorem part121450 : scan (.fork 59 deck) 1 7 5 f121450 4 2947 18382 = true := by decide +kernel
theorem part121452 : scan (.fork 59 deck) 1 7 5 f121452 4 4947 18384 = true := by decide +kernel
theorem part121457 : scan (.fork 59 deck) 1 7 5 f121457 4 9947 18389 = true := by decide +kernel
theorem part121458 : scan (.fork 59 deck) 1 7 5 f121458 4 10947 18390 = true := by decide +kernel
theorem part121459 : scan (.fork 59 deck) 1 7 5 f121459 4 11947 18391 = true := by decide +kernel
theorem part6392 : scan (.fork 59 deck) 1 7 6 f6392 3 947 1838 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part121448
  · apply takeCell
    · decide +kernel
    · exact part121449
  · apply takeCell
    · decide +kernel
    · exact part121450
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121452
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121457
  · apply takeCell
    · decide +kernel
    · exact part121458
  · apply takeCell
    · decide +kernel
    · exact part121459
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6393 : scan (.fork 59 deck) 1 7 6 f6393 3 1047 1839 = true := by decide +kernel
theorem part6394 : scan (.fork 59 deck) 1 7 6 f6394 3 1147 1840 = true := by decide +kernel
theorem part6396 : scan (.fork 59 deck) 1 7 6 f6396 3 1347 1842 = true := by decide +kernel
theorem part6397 : scan (.fork 59 deck) 1 7 6 f6397 3 1447 1843 = true := by decide +kernel
theorem part6398 : scan (.fork 59 deck) 1 7 6 f6398 3 1547 1844 = true := by decide +kernel
theorem part6399 : scan (.fork 59 deck) 1 7 6 f6399 3 1647 1845 = true := by decide +kernel
theorem part121606 : scan (.fork 59 deck) 1 7 5 f121606 4 7747 18466 = true := by decide +kernel
theorem part121608 : scan (.fork 59 deck) 1 7 5 f121608 4 9747 18468 = true := by decide +kernel
theorem part121609 : scan (.fork 59 deck) 1 7 5 f121609 4 10747 18469 = true := by decide +kernel
theorem part121611 : scan (.fork 59 deck) 1 7 5 f121611 4 12747 18471 = true := by decide +kernel
theorem part121618 : scan (.fork 59 deck) 1 7 5 f121618 4 19747 18478 = true := by decide +kernel
theorem part6400 : scan (.fork 59 deck) 1 7 6 f6400 3 1747 1846 = true := by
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
    · exact part121606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121608
  · apply takeCell
    · decide +kernel
    · exact part121609
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121611
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121618

theorem part6401 : scan (.fork 59 deck) 1 7 6 f6401 3 1847 1847 = true := by decide +kernel
theorem part6402 : scan (.fork 59 deck) 1 7 6 f6402 3 1947 1848 = true := by decide +kernel
theorem part336 : scan (.fork 59 deck) 1 7 7 f336 2 147 183 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6384
  · apply takeCell
    · decide +kernel
    · exact part6385
  · apply takeCell
    · decide +kernel
    · exact part6386
  · apply takeCell
    · decide +kernel
    · exact part6387
  · apply takeCell
    · decide +kernel
    · exact part6388
  · apply takeCell
    · decide +kernel
    · exact part6389
  · apply takeCell
    · decide +kernel
    · exact part6390
  · apply takeCell
    · decide +kernel
    · exact part6391
  · apply takeCell
    · decide +kernel
    · exact part6392
  · apply takeCell
    · decide +kernel
    · exact part6393
  · apply takeCell
    · decide +kernel
    · exact part6394
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6396
  · apply takeCell
    · decide +kernel
    · exact part6397
  · apply takeCell
    · decide +kernel
    · exact part6398
  · apply takeCell
    · decide +kernel
    · exact part6399
  · apply takeCell
    · decide +kernel
    · exact part6400
  · apply takeCell
    · decide +kernel
    · exact part6401
  · apply takeCell
    · decide +kernel
    · exact part6402

theorem part6404 : scan (.fork 59 deck) 1 7 6 f6404 3 257 1841 = true := by decide +kernel
theorem part6405 : scan (.fork 59 deck) 1 7 6 f6405 3 357 1842 = true := by decide +kernel
theorem part6406 : scan (.fork 59 deck) 1 7 6 f6406 3 457 1843 = true := by decide +kernel
theorem part6407 : scan (.fork 59 deck) 1 7 6 f6407 3 557 1844 = true := by decide +kernel
theorem part6410 : scan (.fork 59 deck) 1 7 6 f6410 3 857 1847 = true := by decide +kernel
theorem part121856 : scan (.fork 59 deck) 1 7 5 f121856 4 10157 18509 = true := by decide +kernel
theorem part121859 : scan (.fork 59 deck) 1 7 5 f121859 4 13157 18512 = true := by decide +kernel
theorem part121862 : scan (.fork 59 deck) 1 7 5 f121862 4 16157 18515 = true := by decide +kernel
theorem part121863 : scan (.fork 59 deck) 1 7 5 f121863 4 17157 18516 = true := by decide +kernel
theorem part121864 : scan (.fork 59 deck) 1 7 5 f121864 4 18157 18517 = true := by decide +kernel
theorem part6413 : scan (.fork 59 deck) 1 7 6 f6413 3 1157 1850 = true := by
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
    · exact part121856
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121859
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121862
  · apply takeCell
    · decide +kernel
    · exact part121863
  · apply takeCell
    · decide +kernel
    · exact part121864
  · decide +kernel

theorem part6414 : scan (.fork 59 deck) 1 7 6 f6414 3 1257 1851 = true := by decide +kernel
theorem part121890 : scan (.fork 59 deck) 1 7 5 f121890 4 6357 18525 = true := by decide +kernel
theorem part121891 : scan (.fork 59 deck) 1 7 5 f121891 4 7357 18526 = true := by decide +kernel
theorem part121892 : scan (.fork 59 deck) 1 7 5 f121892 4 8357 18527 = true := by decide +kernel
theorem part121893 : scan (.fork 59 deck) 1 7 5 f121893 4 9357 18528 = true := by decide +kernel
theorem part121894 : scan (.fork 59 deck) 1 7 5 f121894 4 10357 18529 = true := by decide +kernel
theorem part121895 : scan (.fork 59 deck) 1 7 5 f121895 4 11357 18530 = true := by decide +kernel
theorem part121897 : scan (.fork 59 deck) 1 7 5 f121897 4 13357 18532 = true := by decide +kernel
theorem part121898 : scan (.fork 59 deck) 1 7 5 f121898 4 14357 18533 = true := by decide +kernel
theorem part121899 : scan (.fork 59 deck) 1 7 5 f121899 4 15357 18534 = true := by decide +kernel
theorem part121900 : scan (.fork 59 deck) 1 7 5 f121900 4 16357 18535 = true := by decide +kernel
theorem part6415 : scan (.fork 59 deck) 1 7 6 f6415 3 1357 1852 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121890
  · apply takeCell
    · decide +kernel
    · exact part121891
  · apply takeCell
    · decide +kernel
    · exact part121892
  · apply takeCell
    · decide +kernel
    · exact part121893
  · apply takeCell
    · decide +kernel
    · exact part121894
  · apply takeCell
    · decide +kernel
    · exact part121895
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part121897
  · apply takeCell
    · decide +kernel
    · exact part121898
  · apply takeCell
    · decide +kernel
    · exact part121899
  · apply takeCell
    · decide +kernel
    · exact part121900
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6416 : scan (.fork 59 deck) 1 7 6 f6416 3 1457 1853 = true := by decide +kernel
theorem part6417 : scan (.fork 59 deck) 1 7 6 f6417 3 1557 1854 = true := by decide +kernel
theorem part6418 : scan (.fork 59 deck) 1 7 6 f6418 3 1657 1855 = true := by decide +kernel
theorem part6419 : scan (.fork 59 deck) 1 7 6 f6419 3 1757 1856 = true := by decide +kernel
theorem part6420 : scan (.fork 59 deck) 1 7 6 f6420 3 1857 1857 = true := by decide +kernel
theorem part6421 : scan (.fork 59 deck) 1 7 6 f6421 3 1957 1858 = true := by decide +kernel
theorem part337 : scan (.fork 59 deck) 1 7 7 f337 2 157 184 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6404
  · apply takeCell
    · decide +kernel
    · exact part6405
  · apply takeCell
    · decide +kernel
    · exact part6406
  · apply takeCell
    · decide +kernel
    · exact part6407
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6410
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6413
  · apply takeCell
    · decide +kernel
    · exact part6414
  · apply takeCell
    · decide +kernel
    · exact part6415
  · apply takeCell
    · decide +kernel
    · exact part6416
  · apply takeCell
    · decide +kernel
    · exact part6417
  · apply takeCell
    · decide +kernel
    · exact part6418
  · apply takeCell
    · decide +kernel
    · exact part6419
  · apply takeCell
    · decide +kernel
    · exact part6420
  · apply takeCell
    · decide +kernel
    · exact part6421

theorem part6422 : scan (.fork 59 deck) 1 7 6 f6422 3 167 1850 = true := by decide +kernel
theorem part6429 : scan (.fork 59 deck) 1 7 6 f6429 3 867 1857 = true := by decide +kernel
theorem part122177 : scan (.fork 59 deck) 1 7 5 f122177 4 7967 18587 = true := by decide +kernel
theorem part122178 : scan (.fork 59 deck) 1 7 5 f122178 4 8967 18588 = true := by decide +kernel
theorem part122179 : scan (.fork 59 deck) 1 7 5 f122179 4 9967 18589 = true := by decide +kernel
theorem part122180 : scan (.fork 59 deck) 1 7 5 f122180 4 10967 18590 = true := by decide +kernel
theorem part122181 : scan (.fork 59 deck) 1 7 5 f122181 4 11967 18591 = true := by decide +kernel
theorem part122182 : scan (.fork 59 deck) 1 7 5 f122182 4 12967 18592 = true := by decide +kernel
theorem part122185 : scan (.fork 59 deck) 1 7 5 f122185 4 15967 18595 = true := by decide +kernel
theorem part122188 : scan (.fork 59 deck) 1 7 5 f122188 4 18967 18598 = true := by decide +kernel
theorem part6430 : scan (.fork 59 deck) 1 7 6 f6430 3 967 1858 = true := by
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
    · exact part122177
  · apply takeCell
    · decide +kernel
    · exact part122178
  · apply takeCell
    · decide +kernel
    · exact part122179
  · apply takeCell
    · decide +kernel
    · exact part122180
  · apply takeCell
    · decide +kernel
    · exact part122181
  · apply takeCell
    · decide +kernel
    · exact part122182
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122185
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122188

theorem part6431 : scan (.fork 59 deck) 1 7 6 f6431 3 1067 1859 = true := by decide +kernel
theorem part6432 : scan (.fork 59 deck) 1 7 6 f6432 3 1167 1860 = true := by decide +kernel
theorem part6433 : scan (.fork 59 deck) 1 7 6 f6433 3 1267 1861 = true := by decide +kernel
theorem part6434 : scan (.fork 59 deck) 1 7 6 f6434 3 1367 1862 = true := by decide +kernel
theorem part6435 : scan (.fork 59 deck) 1 7 6 f6435 3 1467 1863 = true := by decide +kernel
theorem part6436 : scan (.fork 59 deck) 1 7 6 f6436 3 1567 1864 = true := by decide +kernel
theorem part6437 : scan (.fork 59 deck) 1 7 6 f6437 3 1667 1865 = true := by decide +kernel
theorem part6438 : scan (.fork 59 deck) 1 7 6 f6438 3 1767 1866 = true := by decide +kernel
theorem part338 : scan (.fork 59 deck) 1 7 7 f338 2 167 185 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6422
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6429
  · apply takeCell
    · decide +kernel
    · exact part6430
  · apply takeCell
    · decide +kernel
    · exact part6431
  · apply takeCell
    · decide +kernel
    · exact part6432
  · apply takeCell
    · decide +kernel
    · exact part6433
  · apply takeCell
    · decide +kernel
    · exact part6434
  · apply takeCell
    · decide +kernel
    · exact part6435
  · apply takeCell
    · decide +kernel
    · exact part6436
  · apply takeCell
    · decide +kernel
    · exact part6437
  · apply takeCell
    · decide +kernel
    · exact part6438
  · decide +kernel
  · decide +kernel

theorem part6443 : scan (.fork 59 deck) 1 7 6 f6443 3 377 1862 = true := by decide +kernel
theorem part6445 : scan (.fork 59 deck) 1 7 6 f6445 3 577 1864 = true := by decide +kernel
theorem part6446 : scan (.fork 59 deck) 1 7 6 f6446 3 677 1865 = true := by decide +kernel
theorem part6447 : scan (.fork 59 deck) 1 7 6 f6447 3 777 1866 = true := by decide +kernel
theorem part6448 : scan (.fork 59 deck) 1 7 6 f6448 3 877 1867 = true := by decide +kernel
theorem part6449 : scan (.fork 59 deck) 1 7 6 f6449 3 977 1868 = true := by decide +kernel
theorem part6450 : scan (.fork 59 deck) 1 7 6 f6450 3 1077 1869 = true := by decide +kernel
theorem part6451 : scan (.fork 59 deck) 1 7 6 f6451 3 1177 1870 = true := by decide +kernel
theorem part6452 : scan (.fork 59 deck) 1 7 6 f6452 3 1277 1871 = true := by decide +kernel
theorem part6458 : scan (.fork 59 deck) 1 7 6 f6458 3 1877 1877 = true := by decide +kernel
theorem part6459 : scan (.fork 59 deck) 1 7 6 f6459 3 1977 1878 = true := by decide +kernel
theorem part339 : scan (.fork 59 deck) 1 7 7 f339 2 177 186 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6443
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6445
  · apply takeCell
    · decide +kernel
    · exact part6446
  · apply takeCell
    · decide +kernel
    · exact part6447
  · apply takeCell
    · decide +kernel
    · exact part6448
  · apply takeCell
    · decide +kernel
    · exact part6449
  · apply takeCell
    · decide +kernel
    · exact part6450
  · apply takeCell
    · decide +kernel
    · exact part6451
  · apply takeCell
    · decide +kernel
    · exact part6452
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6458
  · apply takeCell
    · decide +kernel
    · exact part6459

theorem part6461 : scan (.fork 59 deck) 1 7 6 f6461 3 287 1871 = true := by decide +kernel
theorem part6462 : scan (.fork 59 deck) 1 7 6 f6462 3 387 1872 = true := by decide +kernel
theorem part6463 : scan (.fork 59 deck) 1 7 6 f6463 3 487 1873 = true := by decide +kernel
theorem part122844 : scan (.fork 59 deck) 1 7 5 f122844 4 9687 18759 = true := by decide +kernel
theorem part122845 : scan (.fork 59 deck) 1 7 5 f122845 4 10687 18760 = true := by decide +kernel
theorem part122848 : scan (.fork 59 deck) 1 7 5 f122848 4 13687 18763 = true := by decide +kernel
theorem part122849 : scan (.fork 59 deck) 1 7 5 f122849 4 14687 18764 = true := by decide +kernel
theorem part122853 : scan (.fork 59 deck) 1 7 5 f122853 4 18687 18768 = true := by decide +kernel
theorem part6465 : scan (.fork 59 deck) 1 7 6 f6465 3 687 1875 = true := by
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
    · exact part122844
  · apply takeCell
    · decide +kernel
    · exact part122845
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122848
  · apply takeCell
    · decide +kernel
    · exact part122849
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122853

theorem part6466 : scan (.fork 59 deck) 1 7 6 f6466 3 787 1876 = true := by decide +kernel
theorem part6467 : scan (.fork 59 deck) 1 7 6 f6467 3 887 1877 = true := by decide +kernel
theorem part122920 : scan (.fork 59 deck) 1 7 5 f122920 4 10087 18799 = true := by decide +kernel
theorem part122924 : scan (.fork 59 deck) 1 7 5 f122924 4 14087 18803 = true := by decide +kernel
theorem part122925 : scan (.fork 59 deck) 1 7 5 f122925 4 15087 18804 = true := by decide +kernel
theorem part122926 : scan (.fork 59 deck) 1 7 5 f122926 4 16087 18805 = true := by decide +kernel
theorem part122928 : scan (.fork 59 deck) 1 7 5 f122928 4 18087 18807 = true := by decide +kernel
theorem part122929 : scan (.fork 59 deck) 1 7 5 f122929 4 19087 18808 = true := by decide +kernel
theorem part6469 : scan (.fork 59 deck) 1 7 6 f6469 3 1087 1879 = true := by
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
    · exact part122920
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122924
  · apply takeCell
    · decide +kernel
    · exact part122925
  · apply takeCell
    · decide +kernel
    · exact part122926
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122928
  · apply takeCell
    · decide +kernel
    · exact part122929

theorem part122931 : scan (.fork 59 deck) 1 7 5 f122931 4 2187 18801 = true := by decide +kernel
theorem part122932 : scan (.fork 59 deck) 1 7 5 f122932 4 3187 18802 = true := by decide +kernel
theorem part122933 : scan (.fork 59 deck) 1 7 5 f122933 4 4187 18803 = true := by decide +kernel
theorem part122940 : scan (.fork 59 deck) 1 7 5 f122940 4 11187 18810 = true := by decide +kernel
theorem part122944 : scan (.fork 59 deck) 1 7 5 f122944 4 15187 18814 = true := by decide +kernel
theorem part122945 : scan (.fork 59 deck) 1 7 5 f122945 4 16187 18815 = true := by decide +kernel
theorem part122948 : scan (.fork 59 deck) 1 7 5 f122948 4 19187 18818 = true := by decide +kernel
theorem part6470 : scan (.fork 59 deck) 1 7 6 f6470 3 1187 1880 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122931
  · apply takeCell
    · decide +kernel
    · exact part122932
  · apply takeCell
    · decide +kernel
    · exact part122933
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122940
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122944
  · apply takeCell
    · decide +kernel
    · exact part122945
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part122948

theorem part6473 : scan (.fork 59 deck) 1 7 6 f6473 3 1487 1883 = true := by decide +kernel
theorem part6474 : scan (.fork 59 deck) 1 7 6 f6474 3 1587 1884 = true := by decide +kernel
theorem part6478 : scan (.fork 59 deck) 1 7 6 f6478 3 1987 1888 = true := by decide +kernel
theorem part340 : scan (.fork 59 deck) 1 7 7 f340 2 187 187 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6461
  · apply takeCell
    · decide +kernel
    · exact part6462
  · apply takeCell
    · decide +kernel
    · exact part6463
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6465
  · apply takeCell
    · decide +kernel
    · exact part6466
  · apply takeCell
    · decide +kernel
    · exact part6467
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6469
  · apply takeCell
    · decide +kernel
    · exact part6470
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6473
  · apply takeCell
    · decide +kernel
    · exact part6474
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6478

theorem part17 : scan (.fork 59 deck) 1 7 8 f17 1 17 17 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part323
  · apply takeCell
    · decide +kernel
    · exact part324
  · apply takeCell
    · decide +kernel
    · exact part325
  · apply takeCell
    · decide +kernel
    · exact part326
  · apply takeCell
    · decide +kernel
    · exact part327
  · apply takeCell
    · decide +kernel
    · exact part328
  · apply takeCell
    · decide +kernel
    · exact part329
  · apply takeCell
    · decide +kernel
    · exact part330
  · apply takeCell
    · decide +kernel
    · exact part331
  · apply takeCell
    · decide +kernel
    · exact part332
  · apply takeCell
    · decide +kernel
    · exact part333
  · apply takeCell
    · decide +kernel
    · exact part334
  · apply takeCell
    · decide +kernel
    · exact part335
  · apply takeCell
    · decide +kernel
    · exact part336
  · apply takeCell
    · decide +kernel
    · exact part337
  · apply takeCell
    · decide +kernel
    · exact part338
  · apply takeCell
    · decide +kernel
    · exact part339
  · apply takeCell
    · decide +kernel
    · exact part340
  · decide +kernel

end FourPhase.Prefix.Numeric.CardsSeven
