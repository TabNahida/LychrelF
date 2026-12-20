import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part68599 : scan (.fork 59 deck) 1 7 5 f68599 4 9010 10009 = true := by decide +kernel
theorem part68601 : scan (.fork 59 deck) 1 7 5 f68601 4 11010 10011 = true := by decide +kernel
theorem part68604 : scan (.fork 59 deck) 1 7 5 f68604 4 14010 10014 = true := by decide +kernel
theorem part68605 : scan (.fork 59 deck) 1 7 5 f68605 4 15010 10015 = true := by decide +kernel
theorem part68606 : scan (.fork 59 deck) 1 7 5 f68606 4 16010 10016 = true := by decide +kernel
theorem part68608 : scan (.fork 59 deck) 1 7 5 f68608 4 18010 10018 = true := by decide +kernel
theorem part3610 : scan (.fork 59 deck) 1 7 6 f3610 3 10 1000 = true := by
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
    · exact part68599
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68601
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68604
  · apply takeCell
    · decide +kernel
    · exact part68605
  · apply takeCell
    · decide +kernel
    · exact part68606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68608

theorem part68609 : scan (.fork 59 deck) 1 7 5 f68609 4 110 10010 = true := by decide +kernel
theorem part1303590 : scan (.fork 59 deck) 1 7 4 f1303590 5 1110 100110 = true := by decide +kernel
theorem part1303591 : scan (.fork 59 deck) 1 7 4 f1303591 5 11110 100111 = true := by decide +kernel
theorem part1303593 : scan (.fork 59 deck) 1 7 4 f1303593 5 31110 100113 = true := by decide +kernel
theorem part1303594 : scan (.fork 59 deck) 1 7 4 f1303594 5 41110 100114 = true := by decide +kernel
theorem part1303595 : scan (.fork 59 deck) 1 7 4 f1303595 5 51110 100115 = true := by decide +kernel
theorem part68610 : scan (.fork 59 deck) 1 7 5 f68610 4 1110 10011 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1303590
  · apply takeCell
    · decide +kernel
    · exact part1303591
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303593
  · apply takeCell
    · decide +kernel
    · exact part1303594
  · apply takeCell
    · decide +kernel
    · exact part1303595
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

theorem part1303610 : scan (.fork 59 deck) 1 7 4 f1303610 5 12110 100121 = true := by decide +kernel
theorem part1303611 : scan (.fork 59 deck) 1 7 4 f1303611 5 22110 100122 = true := by decide +kernel
theorem part1303613 : scan (.fork 59 deck) 1 7 4 f1303613 5 42110 100124 = true := by decide +kernel
theorem part1303614 : scan (.fork 59 deck) 1 7 4 f1303614 5 52110 100125 = true := by decide +kernel
theorem part1303616 : scan (.fork 59 deck) 1 7 4 f1303616 5 72110 100127 = true := by decide +kernel
theorem part1303619 : scan (.fork 59 deck) 1 7 4 f1303619 5 102110 100130 = true := by decide +kernel
theorem part68611 : scan (.fork 59 deck) 1 7 5 f68611 4 2110 10012 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303610
  · apply takeCell
    · decide +kernel
    · exact part1303611
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303613
  · apply takeCell
    · decide +kernel
    · exact part1303614
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303616
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303619
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68612 : scan (.fork 59 deck) 1 7 5 f68612 4 3110 10013 = true := by decide +kernel
theorem part68613 : scan (.fork 59 deck) 1 7 5 f68613 4 4110 10014 = true := by decide +kernel
theorem part68614 : scan (.fork 59 deck) 1 7 5 f68614 4 5110 10015 = true := by decide +kernel
theorem part68615 : scan (.fork 59 deck) 1 7 5 f68615 4 6110 10016 = true := by decide +kernel
theorem part68617 : scan (.fork 59 deck) 1 7 5 f68617 4 8110 10018 = true := by decide +kernel
theorem part68618 : scan (.fork 59 deck) 1 7 5 f68618 4 9110 10019 = true := by decide +kernel
theorem part3611 : scan (.fork 59 deck) 1 7 6 f3611 3 110 1001 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part68609
  · apply takeCell
    · decide +kernel
    · exact part68610
  · apply takeCell
    · decide +kernel
    · exact part68611
  · apply takeCell
    · decide +kernel
    · exact part68612
  · apply takeCell
    · decide +kernel
    · exact part68613
  · apply takeCell
    · decide +kernel
    · exact part68614
  · apply takeCell
    · decide +kernel
    · exact part68615
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68617
  · apply takeCell
    · decide +kernel
    · exact part68618
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68628 : scan (.fork 59 deck) 1 7 5 f68628 4 210 10020 = true := by decide +kernel
theorem part68629 : scan (.fork 59 deck) 1 7 5 f68629 4 1210 10021 = true := by decide +kernel
theorem part1303972 : scan (.fork 59 deck) 1 7 4 f1303972 5 22210 100222 = true := by decide +kernel
theorem part1303973 : scan (.fork 59 deck) 1 7 4 f1303973 5 32210 100223 = true := by decide +kernel
theorem part1303977 : scan (.fork 59 deck) 1 7 4 f1303977 5 72210 100227 = true := by decide +kernel
theorem part1303979 : scan (.fork 59 deck) 1 7 4 f1303979 5 92210 100229 = true := by decide +kernel
theorem part1303981 : scan (.fork 59 deck) 1 7 4 f1303981 5 112210 100231 = true := by decide +kernel
theorem part68630 : scan (.fork 59 deck) 1 7 5 f68630 4 2210 10022 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303972
  · apply takeCell
    · decide +kernel
    · exact part1303973
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303977
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303979
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1303981
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68631 : scan (.fork 59 deck) 1 7 5 f68631 4 3210 10023 = true := by decide +kernel
theorem part68632 : scan (.fork 59 deck) 1 7 5 f68632 4 4210 10024 = true := by decide +kernel
theorem part68633 : scan (.fork 59 deck) 1 7 5 f68633 4 5210 10025 = true := by decide +kernel
theorem part68634 : scan (.fork 59 deck) 1 7 5 f68634 4 6210 10026 = true := by decide +kernel
theorem part68635 : scan (.fork 59 deck) 1 7 5 f68635 4 7210 10027 = true := by decide +kernel
theorem part1304090 : scan (.fork 59 deck) 1 7 4 f1304090 5 68210 100286 = true := by decide +kernel
theorem part1304092 : scan (.fork 59 deck) 1 7 4 f1304092 5 88210 100288 = true := by decide +kernel
theorem part1304094 : scan (.fork 59 deck) 1 7 4 f1304094 5 108210 100290 = true := by decide +kernel
theorem part1304096 : scan (.fork 59 deck) 1 7 4 f1304096 5 128210 100292 = true := by decide +kernel
theorem part1304098 : scan (.fork 59 deck) 1 7 4 f1304098 5 148210 100294 = true := by decide +kernel
theorem part1304099 : scan (.fork 59 deck) 1 7 4 f1304099 5 158210 100295 = true := by decide +kernel
theorem part68636 : scan (.fork 59 deck) 1 7 5 f68636 4 8210 10028 = true := by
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
    · exact part1304090
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1304092
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1304094
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1304096
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1304098
  · apply takeCell
    · decide +kernel
    · exact part1304099
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68637 : scan (.fork 59 deck) 1 7 5 f68637 4 9210 10029 = true := by decide +kernel
theorem part68638 : scan (.fork 59 deck) 1 7 5 f68638 4 10210 10030 = true := by decide +kernel
theorem part68639 : scan (.fork 59 deck) 1 7 5 f68639 4 11210 10031 = true := by decide +kernel
theorem part3612 : scan (.fork 59 deck) 1 7 6 f3612 3 210 1002 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part68628
  · apply takeCell
    · decide +kernel
    · exact part68629
  · apply takeCell
    · decide +kernel
    · exact part68630
  · apply takeCell
    · decide +kernel
    · exact part68631
  · apply takeCell
    · decide +kernel
    · exact part68632
  · apply takeCell
    · decide +kernel
    · exact part68633
  · apply takeCell
    · decide +kernel
    · exact part68634
  · apply takeCell
    · decide +kernel
    · exact part68635
  · apply takeCell
    · decide +kernel
    · exact part68636
  · apply takeCell
    · decide +kernel
    · exact part68637
  · apply takeCell
    · decide +kernel
    · exact part68638
  · apply takeCell
    · decide +kernel
    · exact part68639
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68650 : scan (.fork 59 deck) 1 7 5 f68650 4 3310 10033 = true := by decide +kernel
theorem part68651 : scan (.fork 59 deck) 1 7 5 f68651 4 4310 10034 = true := by decide +kernel
theorem part68652 : scan (.fork 59 deck) 1 7 5 f68652 4 5310 10035 = true := by decide +kernel
theorem part68653 : scan (.fork 59 deck) 1 7 5 f68653 4 6310 10036 = true := by decide +kernel
theorem part68654 : scan (.fork 59 deck) 1 7 5 f68654 4 7310 10037 = true := by decide +kernel
theorem part68655 : scan (.fork 59 deck) 1 7 5 f68655 4 8310 10038 = true := by decide +kernel
theorem part68657 : scan (.fork 59 deck) 1 7 5 f68657 4 10310 10040 = true := by decide +kernel
theorem part3613 : scan (.fork 59 deck) 1 7 6 f3613 3 310 1003 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68650
  · apply takeCell
    · decide +kernel
    · exact part68651
  · apply takeCell
    · decide +kernel
    · exact part68652
  · apply takeCell
    · decide +kernel
    · exact part68653
  · apply takeCell
    · decide +kernel
    · exact part68654
  · apply takeCell
    · decide +kernel
    · exact part68655
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68657
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68670 : scan (.fork 59 deck) 1 7 5 f68670 4 4410 10044 = true := by decide +kernel
theorem part68671 : scan (.fork 59 deck) 1 7 5 f68671 4 5410 10045 = true := by decide +kernel
theorem part68672 : scan (.fork 59 deck) 1 7 5 f68672 4 6410 10046 = true := by decide +kernel
theorem part68673 : scan (.fork 59 deck) 1 7 5 f68673 4 7410 10047 = true := by decide +kernel
theorem part68675 : scan (.fork 59 deck) 1 7 5 f68675 4 9410 10049 = true := by decide +kernel
theorem part68676 : scan (.fork 59 deck) 1 7 5 f68676 4 10410 10050 = true := by decide +kernel
theorem part68677 : scan (.fork 59 deck) 1 7 5 f68677 4 11410 10051 = true := by decide +kernel
theorem part68678 : scan (.fork 59 deck) 1 7 5 f68678 4 12410 10052 = true := by decide +kernel
theorem part68679 : scan (.fork 59 deck) 1 7 5 f68679 4 13410 10053 = true := by decide +kernel
theorem part3614 : scan (.fork 59 deck) 1 7 6 f3614 3 410 1004 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68670
  · apply takeCell
    · decide +kernel
    · exact part68671
  · apply takeCell
    · decide +kernel
    · exact part68672
  · apply takeCell
    · decide +kernel
    · exact part68673
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68675
  · apply takeCell
    · decide +kernel
    · exact part68676
  · apply takeCell
    · decide +kernel
    · exact part68677
  · apply takeCell
    · decide +kernel
    · exact part68678
  · apply takeCell
    · decide +kernel
    · exact part68679
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68690 : scan (.fork 59 deck) 1 7 5 f68690 4 5510 10055 = true := by decide +kernel
theorem part68691 : scan (.fork 59 deck) 1 7 5 f68691 4 6510 10056 = true := by decide +kernel
theorem part68692 : scan (.fork 59 deck) 1 7 5 f68692 4 7510 10057 = true := by decide +kernel
theorem part68694 : scan (.fork 59 deck) 1 7 5 f68694 4 9510 10059 = true := by decide +kernel
theorem part1305214 : scan (.fork 59 deck) 1 7 4 f1305214 5 100510 100609 = true := by decide +kernel
theorem part1305215 : scan (.fork 59 deck) 1 7 4 f1305215 5 110510 100610 = true := by decide +kernel
theorem part1305216 : scan (.fork 59 deck) 1 7 4 f1305216 5 120510 100611 = true := by decide +kernel
theorem part1305217 : scan (.fork 59 deck) 1 7 4 f1305217 5 130510 100612 = true := by decide +kernel
theorem part1305219 : scan (.fork 59 deck) 1 7 4 f1305219 5 150510 100614 = true := by decide +kernel
theorem part68695 : scan (.fork 59 deck) 1 7 5 f68695 4 10510 10060 = true := by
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
    · exact part1305214
  · apply takeCell
    · decide +kernel
    · exact part1305215
  · apply takeCell
    · decide +kernel
    · exact part1305216
  · apply takeCell
    · decide +kernel
    · exact part1305217
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1305219
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68696 : scan (.fork 59 deck) 1 7 5 f68696 4 11510 10061 = true := by decide +kernel
theorem part68697 : scan (.fork 59 deck) 1 7 5 f68697 4 12510 10062 = true := by decide +kernel
theorem part68698 : scan (.fork 59 deck) 1 7 5 f68698 4 13510 10063 = true := by decide +kernel
theorem part68699 : scan (.fork 59 deck) 1 7 5 f68699 4 14510 10064 = true := by decide +kernel
theorem part3615 : scan (.fork 59 deck) 1 7 6 f3615 3 510 1005 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68690
  · apply takeCell
    · decide +kernel
    · exact part68691
  · apply takeCell
    · decide +kernel
    · exact part68692
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68694
  · apply takeCell
    · decide +kernel
    · exact part68695
  · apply takeCell
    · decide +kernel
    · exact part68696
  · apply takeCell
    · decide +kernel
    · exact part68697
  · apply takeCell
    · decide +kernel
    · exact part68698
  · apply takeCell
    · decide +kernel
    · exact part68699
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68712 : scan (.fork 59 deck) 1 7 5 f68712 4 8610 10068 = true := by decide +kernel
theorem part68713 : scan (.fork 59 deck) 1 7 5 f68713 4 9610 10069 = true := by decide +kernel
theorem part68714 : scan (.fork 59 deck) 1 7 5 f68714 4 10610 10070 = true := by decide +kernel
theorem part68715 : scan (.fork 59 deck) 1 7 5 f68715 4 11610 10071 = true := by decide +kernel
theorem part68716 : scan (.fork 59 deck) 1 7 5 f68716 4 12610 10072 = true := by decide +kernel
theorem part68717 : scan (.fork 59 deck) 1 7 5 f68717 4 13610 10073 = true := by decide +kernel
theorem part3616 : scan (.fork 59 deck) 1 7 6 f3616 3 610 1006 = true := by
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
    · exact part68712
  · apply takeCell
    · decide +kernel
    · exact part68713
  · apply takeCell
    · decide +kernel
    · exact part68714
  · apply takeCell
    · decide +kernel
    · exact part68715
  · apply takeCell
    · decide +kernel
    · exact part68716
  · apply takeCell
    · decide +kernel
    · exact part68717
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3617 : scan (.fork 59 deck) 1 7 6 f3617 3 710 1007 = true := by decide +kernel
theorem part3618 : scan (.fork 59 deck) 1 7 6 f3618 3 810 1008 = true := by decide +kernel
theorem part3619 : scan (.fork 59 deck) 1 7 6 f3619 3 910 1009 = true := by decide +kernel
theorem part190 : scan (.fork 59 deck) 1 7 7 f190 2 10 100 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3610
  · apply takeCell
    · decide +kernel
    · exact part3611
  · apply takeCell
    · decide +kernel
    · exact part3612
  · apply takeCell
    · decide +kernel
    · exact part3613
  · apply takeCell
    · decide +kernel
    · exact part3614
  · apply takeCell
    · decide +kernel
    · exact part3615
  · apply takeCell
    · decide +kernel
    · exact part3616
  · apply takeCell
    · decide +kernel
    · exact part3617
  · apply takeCell
    · decide +kernel
    · exact part3618
  · apply takeCell
    · decide +kernel
    · exact part3619
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3630 : scan (.fork 59 deck) 1 7 6 f3630 3 120 1011 = true := by decide +kernel
theorem part3631 : scan (.fork 59 deck) 1 7 6 f3631 3 220 1012 = true := by decide +kernel
theorem part69008 : scan (.fork 59 deck) 1 7 5 f69008 4 320 10130 = true := by decide +kernel
theorem part69009 : scan (.fork 59 deck) 1 7 5 f69009 4 1320 10131 = true := by decide +kernel
theorem part69011 : scan (.fork 59 deck) 1 7 5 f69011 4 3320 10133 = true := by decide +kernel
theorem part69014 : scan (.fork 59 deck) 1 7 5 f69014 4 6320 10136 = true := by decide +kernel
theorem part69017 : scan (.fork 59 deck) 1 7 5 f69017 4 9320 10139 = true := by decide +kernel
theorem part69018 : scan (.fork 59 deck) 1 7 5 f69018 4 10320 10140 = true := by decide +kernel
theorem part3632 : scan (.fork 59 deck) 1 7 6 f3632 3 320 1013 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69008
  · apply takeCell
    · decide +kernel
    · exact part69009
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69011
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69014
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69017
  · apply takeCell
    · decide +kernel
    · exact part69018
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3633 : scan (.fork 59 deck) 1 7 6 f3633 3 420 1014 = true := by decide +kernel
theorem part3634 : scan (.fork 59 deck) 1 7 6 f3634 3 520 1015 = true := by decide +kernel
theorem part69071 : scan (.fork 59 deck) 1 7 5 f69071 4 6620 10166 = true := by decide +kernel
theorem part69073 : scan (.fork 59 deck) 1 7 5 f69073 4 8620 10168 = true := by decide +kernel
theorem part69074 : scan (.fork 59 deck) 1 7 5 f69074 4 9620 10169 = true := by decide +kernel
theorem part69075 : scan (.fork 59 deck) 1 7 5 f69075 4 10620 10170 = true := by decide +kernel
theorem part69076 : scan (.fork 59 deck) 1 7 5 f69076 4 11620 10171 = true := by decide +kernel
theorem part69077 : scan (.fork 59 deck) 1 7 5 f69077 4 12620 10172 = true := by decide +kernel
theorem part3635 : scan (.fork 59 deck) 1 7 6 f3635 3 620 1016 = true := by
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
    · exact part69071
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69073
  · apply takeCell
    · decide +kernel
    · exact part69074
  · apply takeCell
    · decide +kernel
    · exact part69075
  · apply takeCell
    · decide +kernel
    · exact part69076
  · apply takeCell
    · decide +kernel
    · exact part69077
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69090 : scan (.fork 59 deck) 1 7 5 f69090 4 6720 10176 = true := by decide +kernel
theorem part69091 : scan (.fork 59 deck) 1 7 5 f69091 4 7720 10177 = true := by decide +kernel
theorem part69092 : scan (.fork 59 deck) 1 7 5 f69092 4 8720 10178 = true := by decide +kernel
theorem part69093 : scan (.fork 59 deck) 1 7 5 f69093 4 9720 10179 = true := by decide +kernel
theorem part69094 : scan (.fork 59 deck) 1 7 5 f69094 4 10720 10180 = true := by decide +kernel
theorem part69096 : scan (.fork 59 deck) 1 7 5 f69096 4 12720 10182 = true := by decide +kernel
theorem part69099 : scan (.fork 59 deck) 1 7 5 f69099 4 15720 10185 = true := by decide +kernel
theorem part3636 : scan (.fork 59 deck) 1 7 6 f3636 3 720 1017 = true := by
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
    · exact part69090
  · apply takeCell
    · decide +kernel
    · exact part69091
  · apply takeCell
    · decide +kernel
    · exact part69092
  · apply takeCell
    · decide +kernel
    · exact part69093
  · apply takeCell
    · decide +kernel
    · exact part69094
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69096
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69099
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69111 : scan (.fork 59 deck) 1 7 5 f69111 4 8820 10188 = true := by decide +kernel
theorem part69112 : scan (.fork 59 deck) 1 7 5 f69112 4 9820 10189 = true := by decide +kernel
theorem part69113 : scan (.fork 59 deck) 1 7 5 f69113 4 10820 10190 = true := by decide +kernel
theorem part69114 : scan (.fork 59 deck) 1 7 5 f69114 4 11820 10191 = true := by decide +kernel
theorem part69115 : scan (.fork 59 deck) 1 7 5 f69115 4 12820 10192 = true := by decide +kernel
theorem part69116 : scan (.fork 59 deck) 1 7 5 f69116 4 13820 10193 = true := by decide +kernel
theorem part69117 : scan (.fork 59 deck) 1 7 5 f69117 4 14820 10194 = true := by decide +kernel
theorem part69118 : scan (.fork 59 deck) 1 7 5 f69118 4 15820 10195 = true := by decide +kernel
theorem part69119 : scan (.fork 59 deck) 1 7 5 f69119 4 16820 10196 = true := by decide +kernel
theorem part3637 : scan (.fork 59 deck) 1 7 6 f3637 3 820 1018 = true := by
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
    · exact part69111
  · apply takeCell
    · decide +kernel
    · exact part69112
  · apply takeCell
    · decide +kernel
    · exact part69113
  · apply takeCell
    · decide +kernel
    · exact part69114
  · apply takeCell
    · decide +kernel
    · exact part69115
  · apply takeCell
    · decide +kernel
    · exact part69116
  · apply takeCell
    · decide +kernel
    · exact part69117
  · apply takeCell
    · decide +kernel
    · exact part69118
  · apply takeCell
    · decide +kernel
    · exact part69119
  · decide +kernel
  · decide +kernel

theorem part69130 : scan (.fork 59 deck) 1 7 5 f69130 4 8920 10198 = true := by decide +kernel
theorem part69131 : scan (.fork 59 deck) 1 7 5 f69131 4 9920 10199 = true := by decide +kernel
theorem part69132 : scan (.fork 59 deck) 1 7 5 f69132 4 10920 10200 = true := by decide +kernel
theorem part69133 : scan (.fork 59 deck) 1 7 5 f69133 4 11920 10201 = true := by decide +kernel
theorem part69134 : scan (.fork 59 deck) 1 7 5 f69134 4 12920 10202 = true := by decide +kernel
theorem part69135 : scan (.fork 59 deck) 1 7 5 f69135 4 13920 10203 = true := by decide +kernel
theorem part69136 : scan (.fork 59 deck) 1 7 5 f69136 4 14920 10204 = true := by decide +kernel
theorem part3638 : scan (.fork 59 deck) 1 7 6 f3638 3 920 1019 = true := by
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
    · exact part69130
  · apply takeCell
    · decide +kernel
    · exact part69131
  · apply takeCell
    · decide +kernel
    · exact part69132
  · apply takeCell
    · decide +kernel
    · exact part69133
  · apply takeCell
    · decide +kernel
    · exact part69134
  · apply takeCell
    · decide +kernel
    · exact part69135
  · apply takeCell
    · decide +kernel
    · exact part69136
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69150 : scan (.fork 59 deck) 1 7 5 f69150 4 10020 10209 = true := by decide +kernel
theorem part69153 : scan (.fork 59 deck) 1 7 5 f69153 4 13020 10212 = true := by decide +kernel
theorem part69154 : scan (.fork 59 deck) 1 7 5 f69154 4 14020 10213 = true := by decide +kernel
theorem part3639 : scan (.fork 59 deck) 1 7 6 f3639 3 1020 1020 = true := by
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
    · exact part69150
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69153
  · apply takeCell
    · decide +kernel
    · exact part69154
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3640 : scan (.fork 59 deck) 1 7 6 f3640 3 1120 1021 = true := by decide +kernel
theorem part3641 : scan (.fork 59 deck) 1 7 6 f3641 3 1220 1022 = true := by decide +kernel
theorem part3642 : scan (.fork 59 deck) 1 7 6 f3642 3 1320 1023 = true := by decide +kernel
theorem part3643 : scan (.fork 59 deck) 1 7 6 f3643 3 1420 1024 = true := by decide +kernel
theorem part69236 : scan (.fork 59 deck) 1 7 5 f69236 4 1520 10250 = true := by decide +kernel
theorem part69242 : scan (.fork 59 deck) 1 7 5 f69242 4 7520 10256 = true := by decide +kernel
theorem part69243 : scan (.fork 59 deck) 1 7 5 f69243 4 8520 10257 = true := by decide +kernel
theorem part69244 : scan (.fork 59 deck) 1 7 5 f69244 4 9520 10258 = true := by decide +kernel
theorem part69246 : scan (.fork 59 deck) 1 7 5 f69246 4 11520 10260 = true := by decide +kernel
theorem part69250 : scan (.fork 59 deck) 1 7 5 f69250 4 15520 10264 = true := by decide +kernel
theorem part69251 : scan (.fork 59 deck) 1 7 5 f69251 4 16520 10265 = true := by decide +kernel
theorem part69252 : scan (.fork 59 deck) 1 7 5 f69252 4 17520 10266 = true := by decide +kernel
theorem part3644 : scan (.fork 59 deck) 1 7 6 f3644 3 1520 1025 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69236
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69242
  · apply takeCell
    · decide +kernel
    · exact part69243
  · apply takeCell
    · decide +kernel
    · exact part69244
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69246
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69250
  · apply takeCell
    · decide +kernel
    · exact part69251
  · apply takeCell
    · decide +kernel
    · exact part69252
  · decide +kernel
  · decide +kernel

theorem part3645 : scan (.fork 59 deck) 1 7 6 f3645 3 1620 1026 = true := by decide +kernel
theorem part3646 : scan (.fork 59 deck) 1 7 6 f3646 3 1720 1027 = true := by decide +kernel
theorem part191 : scan (.fork 59 deck) 1 7 7 f191 2 20 101 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3630
  · apply takeCell
    · decide +kernel
    · exact part3631
  · apply takeCell
    · decide +kernel
    · exact part3632
  · apply takeCell
    · decide +kernel
    · exact part3633
  · apply takeCell
    · decide +kernel
    · exact part3634
  · apply takeCell
    · decide +kernel
    · exact part3635
  · apply takeCell
    · decide +kernel
    · exact part3636
  · apply takeCell
    · decide +kernel
    · exact part3637
  · apply takeCell
    · decide +kernel
    · exact part3638
  · apply takeCell
    · decide +kernel
    · exact part3639
  · apply takeCell
    · decide +kernel
    · exact part3640
  · apply takeCell
    · decide +kernel
    · exact part3641
  · apply takeCell
    · decide +kernel
    · exact part3642
  · apply takeCell
    · decide +kernel
    · exact part3643
  · apply takeCell
    · decide +kernel
    · exact part3644
  · apply takeCell
    · decide +kernel
    · exact part3645
  · apply takeCell
    · decide +kernel
    · exact part3646
  · decide +kernel

theorem part3648 : scan (.fork 59 deck) 1 7 6 f3648 3 30 1020 = true := by decide +kernel
theorem part69356 : scan (.fork 59 deck) 1 7 5 f69356 4 6230 10226 = true := by decide +kernel
theorem part69357 : scan (.fork 59 deck) 1 7 5 f69357 4 7230 10227 = true := by decide +kernel
theorem part69358 : scan (.fork 59 deck) 1 7 5 f69358 4 8230 10228 = true := by decide +kernel
theorem part69359 : scan (.fork 59 deck) 1 7 5 f69359 4 9230 10229 = true := by decide +kernel
theorem part69360 : scan (.fork 59 deck) 1 7 5 f69360 4 10230 10230 = true := by decide +kernel
theorem part69361 : scan (.fork 59 deck) 1 7 5 f69361 4 11230 10231 = true := by decide +kernel
theorem part69362 : scan (.fork 59 deck) 1 7 5 f69362 4 12230 10232 = true := by decide +kernel
theorem part69366 : scan (.fork 59 deck) 1 7 5 f69366 4 16230 10236 = true := by decide +kernel
theorem part69367 : scan (.fork 59 deck) 1 7 5 f69367 4 17230 10237 = true := by decide +kernel
theorem part69368 : scan (.fork 59 deck) 1 7 5 f69368 4 18230 10238 = true := by decide +kernel
theorem part3650 : scan (.fork 59 deck) 1 7 6 f3650 3 230 1022 = true := by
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
    · exact part69356
  · apply takeCell
    · decide +kernel
    · exact part69357
  · apply takeCell
    · decide +kernel
    · exact part69358
  · apply takeCell
    · decide +kernel
    · exact part69359
  · apply takeCell
    · decide +kernel
    · exact part69360
  · apply takeCell
    · decide +kernel
    · exact part69361
  · apply takeCell
    · decide +kernel
    · exact part69362
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69366
  · apply takeCell
    · decide +kernel
    · exact part69367
  · apply takeCell
    · decide +kernel
    · exact part69368

theorem part69369 : scan (.fork 59 deck) 1 7 5 f69369 4 330 10230 = true := by decide +kernel
theorem part69370 : scan (.fork 59 deck) 1 7 5 f69370 4 1330 10231 = true := by decide +kernel
theorem part69371 : scan (.fork 59 deck) 1 7 5 f69371 4 2330 10232 = true := by decide +kernel
theorem part69372 : scan (.fork 59 deck) 1 7 5 f69372 4 3330 10233 = true := by decide +kernel
theorem part69373 : scan (.fork 59 deck) 1 7 5 f69373 4 4330 10234 = true := by decide +kernel
theorem part69374 : scan (.fork 59 deck) 1 7 5 f69374 4 5330 10235 = true := by decide +kernel
theorem part69375 : scan (.fork 59 deck) 1 7 5 f69375 4 6330 10236 = true := by decide +kernel
theorem part69376 : scan (.fork 59 deck) 1 7 5 f69376 4 7330 10237 = true := by decide +kernel
theorem part69378 : scan (.fork 59 deck) 1 7 5 f69378 4 9330 10239 = true := by decide +kernel
theorem part69384 : scan (.fork 59 deck) 1 7 5 f69384 4 15330 10245 = true := by decide +kernel
theorem part69385 : scan (.fork 59 deck) 1 7 5 f69385 4 16330 10246 = true := by decide +kernel
theorem part3651 : scan (.fork 59 deck) 1 7 6 f3651 3 330 1023 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69369
  · apply takeCell
    · decide +kernel
    · exact part69370
  · apply takeCell
    · decide +kernel
    · exact part69371
  · apply takeCell
    · decide +kernel
    · exact part69372
  · apply takeCell
    · decide +kernel
    · exact part69373
  · apply takeCell
    · decide +kernel
    · exact part69374
  · apply takeCell
    · decide +kernel
    · exact part69375
  · apply takeCell
    · decide +kernel
    · exact part69376
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69378
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69384
  · apply takeCell
    · decide +kernel
    · exact part69385
  · decide +kernel
  · decide +kernel

theorem part69388 : scan (.fork 59 deck) 1 7 5 f69388 4 430 10240 = true := by decide +kernel
theorem part69389 : scan (.fork 59 deck) 1 7 5 f69389 4 1430 10241 = true := by decide +kernel
theorem part69390 : scan (.fork 59 deck) 1 7 5 f69390 4 2430 10242 = true := by decide +kernel
theorem part69391 : scan (.fork 59 deck) 1 7 5 f69391 4 3430 10243 = true := by decide +kernel
theorem part1318450 : scan (.fork 59 deck) 1 7 4 f1318450 5 24430 102442 = true := by decide +kernel
theorem part1318451 : scan (.fork 59 deck) 1 7 4 f1318451 5 34430 102443 = true := by decide +kernel
theorem part1318452 : scan (.fork 59 deck) 1 7 4 f1318452 5 44430 102444 = true := by decide +kernel
theorem part1318453 : scan (.fork 59 deck) 1 7 4 f1318453 5 54430 102445 = true := by decide +kernel
theorem part1318456 : scan (.fork 59 deck) 1 7 4 f1318456 5 84430 102448 = true := by decide +kernel
theorem part1318458 : scan (.fork 59 deck) 1 7 4 f1318458 5 104430 102450 = true := by decide +kernel
theorem part1318459 : scan (.fork 59 deck) 1 7 4 f1318459 5 114430 102451 = true := by decide +kernel
theorem part1318460 : scan (.fork 59 deck) 1 7 4 f1318460 5 124430 102452 = true := by decide +kernel
theorem part69392 : scan (.fork 59 deck) 1 7 5 f69392 4 4430 10244 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318450
  · apply takeCell
    · decide +kernel
    · exact part1318451
  · apply takeCell
    · decide +kernel
    · exact part1318452
  · apply takeCell
    · decide +kernel
    · exact part1318453
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318456
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318458
  · apply takeCell
    · decide +kernel
    · exact part1318459
  · apply takeCell
    · decide +kernel
    · exact part1318460
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69393 : scan (.fork 59 deck) 1 7 5 f69393 4 5430 10245 = true := by decide +kernel
theorem part69394 : scan (.fork 59 deck) 1 7 5 f69394 4 6430 10246 = true := by decide +kernel
theorem part69395 : scan (.fork 59 deck) 1 7 5 f69395 4 7430 10247 = true := by decide +kernel
theorem part1318602 : scan (.fork 59 deck) 1 7 4 f1318602 5 32430 102522 = true := by decide +kernel
theorem part1318604 : scan (.fork 59 deck) 1 7 4 f1318604 5 52430 102524 = true := by decide +kernel
theorem part1318610 : scan (.fork 59 deck) 1 7 4 f1318610 5 112430 102530 = true := by decide +kernel
theorem part1318611 : scan (.fork 59 deck) 1 7 4 f1318611 5 122430 102531 = true := by decide +kernel
theorem part69400 : scan (.fork 59 deck) 1 7 5 f69400 4 12430 10252 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318602
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318604
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318610
  · apply takeCell
    · decide +kernel
    · exact part1318611
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69401 : scan (.fork 59 deck) 1 7 5 f69401 4 13430 10253 = true := by decide +kernel
theorem part69402 : scan (.fork 59 deck) 1 7 5 f69402 4 14430 10254 = true := by decide +kernel
theorem part3652 : scan (.fork 59 deck) 1 7 6 f3652 3 430 1024 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69388
  · apply takeCell
    · decide +kernel
    · exact part69389
  · apply takeCell
    · decide +kernel
    · exact part69390
  · apply takeCell
    · decide +kernel
    · exact part69391
  · apply takeCell
    · decide +kernel
    · exact part69392
  · apply takeCell
    · decide +kernel
    · exact part69393
  · apply takeCell
    · decide +kernel
    · exact part69394
  · apply takeCell
    · decide +kernel
    · exact part69395
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69400
  · apply takeCell
    · decide +kernel
    · exact part69401
  · apply takeCell
    · decide +kernel
    · exact part69402
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1318744 : scan (.fork 59 deck) 1 7 4 f1318744 5 110530 102511 = true := by decide +kernel
theorem part1318745 : scan (.fork 59 deck) 1 7 4 f1318745 5 120530 102512 = true := by decide +kernel
theorem part1318746 : scan (.fork 59 deck) 1 7 4 f1318746 5 130530 102513 = true := by decide +kernel
theorem part1318747 : scan (.fork 59 deck) 1 7 4 f1318747 5 140530 102514 = true := by decide +kernel
theorem part69407 : scan (.fork 59 deck) 1 7 5 f69407 4 530 10250 = true := by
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
    · exact part1318744
  · apply takeCell
    · decide +kernel
    · exact part1318745
  · apply takeCell
    · decide +kernel
    · exact part1318746
  · apply takeCell
    · decide +kernel
    · exact part1318747
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69408 : scan (.fork 59 deck) 1 7 5 f69408 4 1530 10251 = true := by decide +kernel
theorem part69409 : scan (.fork 59 deck) 1 7 5 f69409 4 2530 10252 = true := by decide +kernel
theorem part1318792 : scan (.fork 59 deck) 1 7 4 f1318792 5 23530 102532 = true := by decide +kernel
theorem part1318793 : scan (.fork 59 deck) 1 7 4 f1318793 5 33530 102533 = true := by decide +kernel
theorem part1318794 : scan (.fork 59 deck) 1 7 4 f1318794 5 43530 102534 = true := by decide +kernel
theorem part1318795 : scan (.fork 59 deck) 1 7 4 f1318795 5 53530 102535 = true := by decide +kernel
theorem part1318796 : scan (.fork 59 deck) 1 7 4 f1318796 5 63530 102536 = true := by decide +kernel
theorem part1318797 : scan (.fork 59 deck) 1 7 4 f1318797 5 73530 102537 = true := by decide +kernel
theorem part1318800 : scan (.fork 59 deck) 1 7 4 f1318800 5 103530 102540 = true := by decide +kernel
theorem part1318801 : scan (.fork 59 deck) 1 7 4 f1318801 5 113530 102541 = true := by decide +kernel
theorem part1318803 : scan (.fork 59 deck) 1 7 4 f1318803 5 133530 102543 = true := by decide +kernel
theorem part69410 : scan (.fork 59 deck) 1 7 5 f69410 4 3530 10253 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318792
  · apply takeCell
    · decide +kernel
    · exact part1318793
  · apply takeCell
    · decide +kernel
    · exact part1318794
  · apply takeCell
    · decide +kernel
    · exact part1318795
  · apply takeCell
    · decide +kernel
    · exact part1318796
  · apply takeCell
    · decide +kernel
    · exact part1318797
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318800
  · apply takeCell
    · decide +kernel
    · exact part1318801
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1318803
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69411 : scan (.fork 59 deck) 1 7 5 f69411 4 4530 10254 = true := by decide +kernel
theorem part69412 : scan (.fork 59 deck) 1 7 5 f69412 4 5530 10255 = true := by decide +kernel
theorem part69414 : scan (.fork 59 deck) 1 7 5 f69414 4 7530 10257 = true := by decide +kernel
theorem part69415 : scan (.fork 59 deck) 1 7 5 f69415 4 8530 10258 = true := by decide +kernel
theorem part69416 : scan (.fork 59 deck) 1 7 5 f69416 4 9530 10259 = true := by decide +kernel
theorem part69417 : scan (.fork 59 deck) 1 7 5 f69417 4 10530 10260 = true := by decide +kernel
theorem part69418 : scan (.fork 59 deck) 1 7 5 f69418 4 11530 10261 = true := by decide +kernel
theorem part69419 : scan (.fork 59 deck) 1 7 5 f69419 4 12530 10262 = true := by decide +kernel
theorem part69420 : scan (.fork 59 deck) 1 7 5 f69420 4 13530 10263 = true := by decide +kernel
theorem part3653 : scan (.fork 59 deck) 1 7 6 f3653 3 530 1025 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69407
  · apply takeCell
    · decide +kernel
    · exact part69408
  · apply takeCell
    · decide +kernel
    · exact part69409
  · apply takeCell
    · decide +kernel
    · exact part69410
  · apply takeCell
    · decide +kernel
    · exact part69411
  · apply takeCell
    · decide +kernel
    · exact part69412
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69414
  · apply takeCell
    · decide +kernel
    · exact part69415
  · apply takeCell
    · decide +kernel
    · exact part69416
  · apply takeCell
    · decide +kernel
    · exact part69417
  · apply takeCell
    · decide +kernel
    · exact part69418
  · apply takeCell
    · decide +kernel
    · exact part69419
  · apply takeCell
    · decide +kernel
    · exact part69420
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69428 : scan (.fork 59 deck) 1 7 5 f69428 4 2630 10262 = true := by decide +kernel
theorem part69429 : scan (.fork 59 deck) 1 7 5 f69429 4 3630 10263 = true := by decide +kernel
theorem part69430 : scan (.fork 59 deck) 1 7 5 f69430 4 4630 10264 = true := by decide +kernel
theorem part69432 : scan (.fork 59 deck) 1 7 5 f69432 4 6630 10266 = true := by decide +kernel
theorem part69434 : scan (.fork 59 deck) 1 7 5 f69434 4 8630 10268 = true := by decide +kernel
theorem part69435 : scan (.fork 59 deck) 1 7 5 f69435 4 9630 10269 = true := by decide +kernel
theorem part69436 : scan (.fork 59 deck) 1 7 5 f69436 4 10630 10270 = true := by decide +kernel
theorem part1319312 : scan (.fork 59 deck) 1 7 4 f1319312 5 101630 102719 = true := by decide +kernel
theorem part1319313 : scan (.fork 59 deck) 1 7 4 f1319313 5 111630 102720 = true := by decide +kernel
theorem part1319315 : scan (.fork 59 deck) 1 7 4 f1319315 5 131630 102722 = true := by decide +kernel
theorem part1319316 : scan (.fork 59 deck) 1 7 4 f1319316 5 141630 102723 = true := by decide +kernel
theorem part1319317 : scan (.fork 59 deck) 1 7 4 f1319317 5 151630 102724 = true := by decide +kernel
theorem part1319319 : scan (.fork 59 deck) 1 7 4 f1319319 5 171630 102726 = true := by decide +kernel
theorem part69437 : scan (.fork 59 deck) 1 7 5 f69437 4 11630 10271 = true := by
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
    · exact part1319312
  · apply takeCell
    · decide +kernel
    · exact part1319313
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1319315
  · apply takeCell
    · decide +kernel
    · exact part1319316
  · apply takeCell
    · decide +kernel
    · exact part1319317
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1319319
  · decide +kernel
  · decide +kernel

theorem part69438 : scan (.fork 59 deck) 1 7 5 f69438 4 12630 10272 = true := by decide +kernel
theorem part69439 : scan (.fork 59 deck) 1 7 5 f69439 4 13630 10273 = true := by decide +kernel
theorem part69444 : scan (.fork 59 deck) 1 7 5 f69444 4 18630 10278 = true := by decide +kernel
theorem part3654 : scan (.fork 59 deck) 1 7 6 f3654 3 630 1026 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69428
  · apply takeCell
    · decide +kernel
    · exact part69429
  · apply takeCell
    · decide +kernel
    · exact part69430
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69432
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69434
  · apply takeCell
    · decide +kernel
    · exact part69435
  · apply takeCell
    · decide +kernel
    · exact part69436
  · apply takeCell
    · decide +kernel
    · exact part69437
  · apply takeCell
    · decide +kernel
    · exact part69438
  · apply takeCell
    · decide +kernel
    · exact part69439
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69444

theorem part69450 : scan (.fork 59 deck) 1 7 5 f69450 4 5730 10275 = true := by decide +kernel
theorem part69452 : scan (.fork 59 deck) 1 7 5 f69452 4 7730 10277 = true := by decide +kernel
theorem part69453 : scan (.fork 59 deck) 1 7 5 f69453 4 8730 10278 = true := by decide +kernel
theorem part69454 : scan (.fork 59 deck) 1 7 5 f69454 4 9730 10279 = true := by decide +kernel
theorem part69455 : scan (.fork 59 deck) 1 7 5 f69455 4 10730 10280 = true := by decide +kernel
theorem part69456 : scan (.fork 59 deck) 1 7 5 f69456 4 11730 10281 = true := by decide +kernel
theorem part69457 : scan (.fork 59 deck) 1 7 5 f69457 4 12730 10282 = true := by decide +kernel
theorem part3655 : scan (.fork 59 deck) 1 7 6 f3655 3 730 1027 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69450
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69452
  · apply takeCell
    · decide +kernel
    · exact part69453
  · apply takeCell
    · decide +kernel
    · exact part69454
  · apply takeCell
    · decide +kernel
    · exact part69455
  · apply takeCell
    · decide +kernel
    · exact part69456
  · apply takeCell
    · decide +kernel
    · exact part69457
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3656 : scan (.fork 59 deck) 1 7 6 f3656 3 830 1028 = true := by decide +kernel
theorem part3657 : scan (.fork 59 deck) 1 7 6 f3657 3 930 1029 = true := by decide +kernel
theorem part69510 : scan (.fork 59 deck) 1 7 5 f69510 4 9030 10308 = true := by decide +kernel
theorem part69511 : scan (.fork 59 deck) 1 7 5 f69511 4 10030 10309 = true := by decide +kernel
theorem part69512 : scan (.fork 59 deck) 1 7 5 f69512 4 11030 10310 = true := by decide +kernel
theorem part69513 : scan (.fork 59 deck) 1 7 5 f69513 4 12030 10311 = true := by decide +kernel
theorem part69514 : scan (.fork 59 deck) 1 7 5 f69514 4 13030 10312 = true := by decide +kernel
theorem part69516 : scan (.fork 59 deck) 1 7 5 f69516 4 15030 10314 = true := by decide +kernel
theorem part69517 : scan (.fork 59 deck) 1 7 5 f69517 4 16030 10315 = true := by decide +kernel
theorem part69518 : scan (.fork 59 deck) 1 7 5 f69518 4 17030 10316 = true := by decide +kernel
theorem part69519 : scan (.fork 59 deck) 1 7 5 f69519 4 18030 10317 = true := by decide +kernel
theorem part1320880 : scan (.fork 59 deck) 1 7 4 f1320880 5 19030 103180 = true := by decide +kernel
theorem part1320882 : scan (.fork 59 deck) 1 7 4 f1320882 5 39030 103182 = true := by decide +kernel
theorem part1320883 : scan (.fork 59 deck) 1 7 4 f1320883 5 49030 103183 = true := by decide +kernel
theorem part1320888 : scan (.fork 59 deck) 1 7 4 f1320888 5 99030 103188 = true := by decide +kernel
theorem part1320890 : scan (.fork 59 deck) 1 7 4 f1320890 5 119030 103190 = true := by decide +kernel
theorem part1320892 : scan (.fork 59 deck) 1 7 4 f1320892 5 139030 103192 = true := by decide +kernel
theorem part1320897 : scan (.fork 59 deck) 1 7 4 f1320897 5 189030 103197 = true := by decide +kernel
theorem part1320898 : scan (.fork 59 deck) 1 7 4 f1320898 5 199030 103198 = true := by decide +kernel
theorem part69520 : scan (.fork 59 deck) 1 7 5 f69520 4 19030 10318 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1320880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1320882
  · apply takeCell
    · decide +kernel
    · exact part1320883
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1320888
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1320890
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1320892
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1320897
  · apply takeCell
    · decide +kernel
    · exact part1320898

theorem part3658 : scan (.fork 59 deck) 1 7 6 f3658 3 1030 1030 = true := by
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
    · exact part69510
  · apply takeCell
    · decide +kernel
    · exact part69511
  · apply takeCell
    · decide +kernel
    · exact part69512
  · apply takeCell
    · decide +kernel
    · exact part69513
  · apply takeCell
    · decide +kernel
    · exact part69514
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69516
  · apply takeCell
    · decide +kernel
    · exact part69517
  · apply takeCell
    · decide +kernel
    · exact part69518
  · apply takeCell
    · decide +kernel
    · exact part69519
  · apply takeCell
    · decide +kernel
    · exact part69520

theorem part69528 : scan (.fork 59 deck) 1 7 5 f69528 4 8130 10317 = true := by decide +kernel
theorem part69530 : scan (.fork 59 deck) 1 7 5 f69530 4 10130 10319 = true := by decide +kernel
theorem part69531 : scan (.fork 59 deck) 1 7 5 f69531 4 11130 10320 = true := by decide +kernel
theorem part69532 : scan (.fork 59 deck) 1 7 5 f69532 4 12130 10321 = true := by decide +kernel
theorem part1321151 : scan (.fork 59 deck) 1 7 4 f1321151 5 64130 103235 = true := by decide +kernel
theorem part1321155 : scan (.fork 59 deck) 1 7 4 f1321155 5 104130 103239 = true := by decide +kernel
theorem part1321156 : scan (.fork 59 deck) 1 7 4 f1321156 5 114130 103240 = true := by decide +kernel
theorem part1321157 : scan (.fork 59 deck) 1 7 4 f1321157 5 124130 103241 = true := by decide +kernel
theorem part1321158 : scan (.fork 59 deck) 1 7 4 f1321158 5 134130 103242 = true := by decide +kernel
theorem part1321159 : scan (.fork 59 deck) 1 7 4 f1321159 5 144130 103243 = true := by decide +kernel
theorem part1321160 : scan (.fork 59 deck) 1 7 4 f1321160 5 154130 103244 = true := by decide +kernel
theorem part69534 : scan (.fork 59 deck) 1 7 5 f69534 4 14130 10323 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1321151
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1321155
  · apply takeCell
    · decide +kernel
    · exact part1321156
  · apply takeCell
    · decide +kernel
    · exact part1321157
  · apply takeCell
    · decide +kernel
    · exact part1321158
  · apply takeCell
    · decide +kernel
    · exact part1321159
  · apply takeCell
    · decide +kernel
    · exact part1321160
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69535 : scan (.fork 59 deck) 1 7 5 f69535 4 15130 10324 = true := by decide +kernel
theorem part69536 : scan (.fork 59 deck) 1 7 5 f69536 4 16130 10325 = true := by decide +kernel
theorem part69537 : scan (.fork 59 deck) 1 7 5 f69537 4 17130 10326 = true := by decide +kernel
theorem part69538 : scan (.fork 59 deck) 1 7 5 f69538 4 18130 10327 = true := by decide +kernel
theorem part3659 : scan (.fork 59 deck) 1 7 6 f3659 3 1130 1031 = true := by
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
    · exact part69528
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69530
  · apply takeCell
    · decide +kernel
    · exact part69531
  · apply takeCell
    · decide +kernel
    · exact part69532
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69534
  · apply takeCell
    · decide +kernel
    · exact part69535
  · apply takeCell
    · decide +kernel
    · exact part69536
  · apply takeCell
    · decide +kernel
    · exact part69537
  · apply takeCell
    · decide +kernel
    · exact part69538
  · decide +kernel

theorem part1321268 : scan (.fork 59 deck) 1 7 4 f1321268 5 81230 103208 = true := by decide +kernel
theorem part1321272 : scan (.fork 59 deck) 1 7 4 f1321272 5 121230 103212 = true := by decide +kernel
theorem part1321276 : scan (.fork 59 deck) 1 7 4 f1321276 5 161230 103216 = true := by decide +kernel
theorem part1321277 : scan (.fork 59 deck) 1 7 4 f1321277 5 171230 103217 = true := by decide +kernel
theorem part69540 : scan (.fork 59 deck) 1 7 5 f69540 4 1230 10320 = true := by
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
    · exact part1321268
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1321272
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1321276
  · apply takeCell
    · decide +kernel
    · exact part1321277
  · decide +kernel

theorem part69541 : scan (.fork 59 deck) 1 7 5 f69541 4 2230 10321 = true := by decide +kernel
theorem part69543 : scan (.fork 59 deck) 1 7 5 f69543 4 4230 10323 = true := by decide +kernel
theorem part1321336 : scan (.fork 59 deck) 1 7 4 f1321336 5 5230 103240 = true := by decide +kernel
theorem part1321338 : scan (.fork 59 deck) 1 7 4 f1321338 5 25230 103242 = true := by decide +kernel
theorem part1321339 : scan (.fork 59 deck) 1 7 4 f1321339 5 35230 103243 = true := by decide +kernel
theorem part1321340 : scan (.fork 59 deck) 1 7 4 f1321340 5 45230 103244 = true := by decide +kernel
theorem part1321341 : scan (.fork 59 deck) 1 7 4 f1321341 5 55230 103245 = true := by decide +kernel
theorem part1321342 : scan (.fork 59 deck) 1 7 4 f1321342 5 65230 103246 = true := by decide +kernel
theorem part1321344 : scan (.fork 59 deck) 1 7 4 f1321344 5 85230 103248 = true := by decide +kernel
theorem part1321347 : scan (.fork 59 deck) 1 7 4 f1321347 5 115230 103251 = true := by decide +kernel
theorem part1321348 : scan (.fork 59 deck) 1 7 4 f1321348 5 125230 103252 = true := by decide +kernel
theorem part1321349 : scan (.fork 59 deck) 1 7 4 f1321349 5 135230 103253 = true := by decide +kernel
theorem part1321350 : scan (.fork 59 deck) 1 7 4 f1321350 5 145230 103254 = true := by decide +kernel
theorem part69544 : scan (.fork 59 deck) 1 7 5 f69544 4 5230 10324 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1321336
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1321338
  · apply takeCell
    · decide +kernel
    · exact part1321339
  · apply takeCell
    · decide +kernel
    · exact part1321340
  · apply takeCell
    · decide +kernel
    · exact part1321341
  · apply takeCell
    · decide +kernel
    · exact part1321342
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1321344
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1321347
  · apply takeCell
    · decide +kernel
    · exact part1321348
  · apply takeCell
    · decide +kernel
    · exact part1321349
  · apply takeCell
    · decide +kernel
    · exact part1321350
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69545 : scan (.fork 59 deck) 1 7 5 f69545 4 6230 10325 = true := by decide +kernel
theorem part69546 : scan (.fork 59 deck) 1 7 5 f69546 4 7230 10326 = true := by decide +kernel
theorem part69547 : scan (.fork 59 deck) 1 7 5 f69547 4 8230 10327 = true := by decide +kernel
theorem part69548 : scan (.fork 59 deck) 1 7 5 f69548 4 9230 10328 = true := by decide +kernel
theorem part69549 : scan (.fork 59 deck) 1 7 5 f69549 4 10230 10329 = true := by decide +kernel
theorem part69551 : scan (.fork 59 deck) 1 7 5 f69551 4 12230 10331 = true := by decide +kernel
theorem part69552 : scan (.fork 59 deck) 1 7 5 f69552 4 13230 10332 = true := by decide +kernel
theorem part1321507 : scan (.fork 59 deck) 1 7 4 f1321507 5 14230 103330 = true := by decide +kernel
theorem part1321508 : scan (.fork 59 deck) 1 7 4 f1321508 5 24230 103331 = true := by decide +kernel
theorem part1321510 : scan (.fork 59 deck) 1 7 4 f1321510 5 44230 103333 = true := by decide +kernel
theorem part1321519 : scan (.fork 59 deck) 1 7 4 f1321519 5 134230 103342 = true := by decide +kernel
theorem part1321520 : scan (.fork 59 deck) 1 7 4 f1321520 5 144230 103343 = true := by decide +kernel
theorem part69553 : scan (.fork 59 deck) 1 7 5 f69553 4 14230 10333 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1321507
  · apply takeCell
    · decide +kernel
    · exact part1321508
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1321510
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
    · exact part1321519
  · apply takeCell
    · decide +kernel
    · exact part1321520
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69554 : scan (.fork 59 deck) 1 7 5 f69554 4 15230 10334 = true := by decide +kernel
theorem part69556 : scan (.fork 59 deck) 1 7 5 f69556 4 17230 10336 = true := by decide +kernel
theorem part69558 : scan (.fork 59 deck) 1 7 5 f69558 4 19230 10338 = true := by decide +kernel
theorem part3660 : scan (.fork 59 deck) 1 7 6 f3660 3 1230 1032 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69540
  · apply takeCell
    · decide +kernel
    · exact part69541
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69543
  · apply takeCell
    · decide +kernel
    · exact part69544
  · apply takeCell
    · decide +kernel
    · exact part69545
  · apply takeCell
    · decide +kernel
    · exact part69546
  · apply takeCell
    · decide +kernel
    · exact part69547
  · apply takeCell
    · decide +kernel
    · exact part69548
  · apply takeCell
    · decide +kernel
    · exact part69549
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69551
  · apply takeCell
    · decide +kernel
    · exact part69552
  · apply takeCell
    · decide +kernel
    · exact part69553
  · apply takeCell
    · decide +kernel
    · exact part69554
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69556
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69558

theorem part69560 : scan (.fork 59 deck) 1 7 5 f69560 4 2330 10331 = true := by decide +kernel
theorem part69561 : scan (.fork 59 deck) 1 7 5 f69561 4 3330 10332 = true := by decide +kernel
theorem part69568 : scan (.fork 59 deck) 1 7 5 f69568 4 10330 10339 = true := by decide +kernel
theorem part69569 : scan (.fork 59 deck) 1 7 5 f69569 4 11330 10340 = true := by decide +kernel
theorem part69570 : scan (.fork 59 deck) 1 7 5 f69570 4 12330 10341 = true := by decide +kernel
theorem part69576 : scan (.fork 59 deck) 1 7 5 f69576 4 18330 10347 = true := by decide +kernel
theorem part3661 : scan (.fork 59 deck) 1 7 6 f3661 3 1330 1033 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69560
  · apply takeCell
    · decide +kernel
    · exact part69561
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69568
  · apply takeCell
    · decide +kernel
    · exact part69569
  · apply takeCell
    · decide +kernel
    · exact part69570
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69576
  · decide +kernel

theorem part69583 : scan (.fork 59 deck) 1 7 5 f69583 4 6430 10345 = true := by decide +kernel
theorem part69584 : scan (.fork 59 deck) 1 7 5 f69584 4 7430 10346 = true := by decide +kernel
theorem part69585 : scan (.fork 59 deck) 1 7 5 f69585 4 8430 10347 = true := by decide +kernel
theorem part69586 : scan (.fork 59 deck) 1 7 5 f69586 4 9430 10348 = true := by decide +kernel
theorem part69587 : scan (.fork 59 deck) 1 7 5 f69587 4 10430 10349 = true := by decide +kernel
theorem part69591 : scan (.fork 59 deck) 1 7 5 f69591 4 14430 10353 = true := by decide +kernel
theorem part69592 : scan (.fork 59 deck) 1 7 5 f69592 4 15430 10354 = true := by decide +kernel
theorem part69594 : scan (.fork 59 deck) 1 7 5 f69594 4 17430 10356 = true := by decide +kernel
theorem part69596 : scan (.fork 59 deck) 1 7 5 f69596 4 19430 10358 = true := by decide +kernel
theorem part3662 : scan (.fork 59 deck) 1 7 6 f3662 3 1430 1034 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69583
  · apply takeCell
    · decide +kernel
    · exact part69584
  · apply takeCell
    · decide +kernel
    · exact part69585
  · apply takeCell
    · decide +kernel
    · exact part69586
  · apply takeCell
    · decide +kernel
    · exact part69587
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69591
  · apply takeCell
    · decide +kernel
    · exact part69592
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69594
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69596

theorem part69599 : scan (.fork 59 deck) 1 7 5 f69599 4 3530 10352 = true := by decide +kernel
theorem part69606 : scan (.fork 59 deck) 1 7 5 f69606 4 10530 10359 = true := by decide +kernel
theorem part69607 : scan (.fork 59 deck) 1 7 5 f69607 4 11530 10360 = true := by decide +kernel
theorem part69608 : scan (.fork 59 deck) 1 7 5 f69608 4 12530 10361 = true := by decide +kernel
theorem part3663 : scan (.fork 59 deck) 1 7 6 f3663 3 1530 1035 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69599
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69606
  · apply takeCell
    · decide +kernel
    · exact part69607
  · apply takeCell
    · decide +kernel
    · exact part69608
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69616 : scan (.fork 59 deck) 1 7 5 f69616 4 1630 10360 = true := by decide +kernel
theorem part69620 : scan (.fork 59 deck) 1 7 5 f69620 4 5630 10364 = true := by decide +kernel
theorem part69624 : scan (.fork 59 deck) 1 7 5 f69624 4 9630 10368 = true := by decide +kernel
theorem part69627 : scan (.fork 59 deck) 1 7 5 f69627 4 12630 10371 = true := by decide +kernel
theorem part69628 : scan (.fork 59 deck) 1 7 5 f69628 4 13630 10372 = true := by decide +kernel
theorem part69632 : scan (.fork 59 deck) 1 7 5 f69632 4 17630 10376 = true := by decide +kernel
theorem part3664 : scan (.fork 59 deck) 1 7 6 f3664 3 1630 1036 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69616
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69620
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69624
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69627
  · apply takeCell
    · decide +kernel
    · exact part69628
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69632
  · decide +kernel
  · decide +kernel

theorem part3665 : scan (.fork 59 deck) 1 7 6 f3665 3 1730 1037 = true := by decide +kernel
theorem part192 : scan (.fork 59 deck) 1 7 7 f192 2 30 102 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3648
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3650
  · apply takeCell
    · decide +kernel
    · exact part3651
  · apply takeCell
    · decide +kernel
    · exact part3652
  · apply takeCell
    · decide +kernel
    · exact part3653
  · apply takeCell
    · decide +kernel
    · exact part3654
  · apply takeCell
    · decide +kernel
    · exact part3655
  · apply takeCell
    · decide +kernel
    · exact part3656
  · apply takeCell
    · decide +kernel
    · exact part3657
  · apply takeCell
    · decide +kernel
    · exact part3658
  · apply takeCell
    · decide +kernel
    · exact part3659
  · apply takeCell
    · decide +kernel
    · exact part3660
  · apply takeCell
    · decide +kernel
    · exact part3661
  · apply takeCell
    · decide +kernel
    · exact part3662
  · apply takeCell
    · decide +kernel
    · exact part3663
  · apply takeCell
    · decide +kernel
    · exact part3664
  · apply takeCell
    · decide +kernel
    · exact part3665
  · decide +kernel

theorem part69674 : scan (.fork 59 deck) 1 7 5 f69674 4 1040 10301 = true := by decide +kernel
theorem part69676 : scan (.fork 59 deck) 1 7 5 f69676 4 3040 10303 = true := by decide +kernel
theorem part1323863 : scan (.fork 59 deck) 1 7 4 f1323863 5 4040 103040 = true := by decide +kernel
theorem part1323865 : scan (.fork 59 deck) 1 7 4 f1323865 5 24040 103042 = true := by decide +kernel
theorem part1323870 : scan (.fork 59 deck) 1 7 4 f1323870 5 74040 103047 = true := by decide +kernel
theorem part1323871 : scan (.fork 59 deck) 1 7 4 f1323871 5 84040 103048 = true := by decide +kernel
theorem part1323874 : scan (.fork 59 deck) 1 7 4 f1323874 5 114040 103051 = true := by decide +kernel
theorem part1323878 : scan (.fork 59 deck) 1 7 4 f1323878 5 154040 103055 = true := by decide +kernel
theorem part1323879 : scan (.fork 59 deck) 1 7 4 f1323879 5 164040 103056 = true := by decide +kernel
theorem part1323880 : scan (.fork 59 deck) 1 7 4 f1323880 5 174040 103057 = true := by decide +kernel
theorem part69677 : scan (.fork 59 deck) 1 7 5 f69677 4 4040 10304 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1323863
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1323865
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1323870
  · apply takeCell
    · decide +kernel
    · exact part1323871
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1323874
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1323878
  · apply takeCell
    · decide +kernel
    · exact part1323879
  · apply takeCell
    · decide +kernel
    · exact part1323880
  · decide +kernel

theorem part69678 : scan (.fork 59 deck) 1 7 5 f69678 4 5040 10305 = true := by decide +kernel
theorem part69679 : scan (.fork 59 deck) 1 7 5 f69679 4 6040 10306 = true := by decide +kernel
theorem part69682 : scan (.fork 59 deck) 1 7 5 f69682 4 9040 10309 = true := by decide +kernel
theorem part69685 : scan (.fork 59 deck) 1 7 5 f69685 4 12040 10312 = true := by decide +kernel
theorem part69686 : scan (.fork 59 deck) 1 7 5 f69686 4 13040 10313 = true := by decide +kernel
theorem part69687 : scan (.fork 59 deck) 1 7 5 f69687 4 14040 10314 = true := by decide +kernel
theorem part3667 : scan (.fork 59 deck) 1 7 6 f3667 3 40 1030 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69674
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69676
  · apply takeCell
    · decide +kernel
    · exact part69677
  · apply takeCell
    · decide +kernel
    · exact part69678
  · apply takeCell
    · decide +kernel
    · exact part69679
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69682
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69685
  · apply takeCell
    · decide +kernel
    · exact part69686
  · apply takeCell
    · decide +kernel
    · exact part69687
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69692 : scan (.fork 59 deck) 1 7 5 f69692 4 140 10310 = true := by decide +kernel
theorem part69693 : scan (.fork 59 deck) 1 7 5 f69693 4 1140 10311 = true := by decide +kernel
theorem part69694 : scan (.fork 59 deck) 1 7 5 f69694 4 2140 10312 = true := by decide +kernel
theorem part69695 : scan (.fork 59 deck) 1 7 5 f69695 4 3140 10313 = true := by decide +kernel
theorem part69697 : scan (.fork 59 deck) 1 7 5 f69697 4 5140 10315 = true := by decide +kernel
theorem part69701 : scan (.fork 59 deck) 1 7 5 f69701 4 9140 10319 = true := by decide +kernel
theorem part69702 : scan (.fork 59 deck) 1 7 5 f69702 4 10140 10320 = true := by decide +kernel
theorem part69703 : scan (.fork 59 deck) 1 7 5 f69703 4 11140 10321 = true := by decide +kernel
theorem part69704 : scan (.fork 59 deck) 1 7 5 f69704 4 12140 10322 = true := by decide +kernel
theorem part69709 : scan (.fork 59 deck) 1 7 5 f69709 4 17140 10327 = true := by decide +kernel
theorem part69710 : scan (.fork 59 deck) 1 7 5 f69710 4 18140 10328 = true := by decide +kernel
theorem part3668 : scan (.fork 59 deck) 1 7 6 f3668 3 140 1031 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69692
  · apply takeCell
    · decide +kernel
    · exact part69693
  · apply takeCell
    · decide +kernel
    · exact part69694
  · apply takeCell
    · decide +kernel
    · exact part69695
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69697
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69701
  · apply takeCell
    · decide +kernel
    · exact part69702
  · apply takeCell
    · decide +kernel
    · exact part69703
  · apply takeCell
    · decide +kernel
    · exact part69704
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69709
  · apply takeCell
    · decide +kernel
    · exact part69710

theorem part69717 : scan (.fork 59 deck) 1 7 5 f69717 4 6240 10326 = true := by decide +kernel
theorem part69719 : scan (.fork 59 deck) 1 7 5 f69719 4 8240 10328 = true := by decide +kernel
theorem part69720 : scan (.fork 59 deck) 1 7 5 f69720 4 9240 10329 = true := by decide +kernel
theorem part69721 : scan (.fork 59 deck) 1 7 5 f69721 4 10240 10330 = true := by decide +kernel
theorem part3669 : scan (.fork 59 deck) 1 7 6 f3669 3 240 1032 = true := by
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
    · exact part69717
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69719
  · apply takeCell
    · decide +kernel
    · exact part69720
  · apply takeCell
    · decide +kernel
    · exact part69721
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69730 : scan (.fork 59 deck) 1 7 5 f69730 4 340 10330 = true := by decide +kernel
theorem part69731 : scan (.fork 59 deck) 1 7 5 f69731 4 1340 10331 = true := by decide +kernel
theorem part69732 : scan (.fork 59 deck) 1 7 5 f69732 4 2340 10332 = true := by decide +kernel
theorem part69733 : scan (.fork 59 deck) 1 7 5 f69733 4 3340 10333 = true := by decide +kernel
theorem part69734 : scan (.fork 59 deck) 1 7 5 f69734 4 4340 10334 = true := by decide +kernel
theorem part69735 : scan (.fork 59 deck) 1 7 5 f69735 4 5340 10335 = true := by decide +kernel
theorem part69736 : scan (.fork 59 deck) 1 7 5 f69736 4 6340 10336 = true := by decide +kernel
theorem part69739 : scan (.fork 59 deck) 1 7 5 f69739 4 9340 10339 = true := by decide +kernel
theorem part69742 : scan (.fork 59 deck) 1 7 5 f69742 4 12340 10342 = true := by decide +kernel
theorem part1325161 : scan (.fork 59 deck) 1 7 4 f1325161 5 75340 103456 = true := by decide +kernel
theorem part1325162 : scan (.fork 59 deck) 1 7 4 f1325162 5 85340 103457 = true := by decide +kernel
theorem part1325163 : scan (.fork 59 deck) 1 7 4 f1325163 5 95340 103458 = true := by decide +kernel
theorem part1325170 : scan (.fork 59 deck) 1 7 4 f1325170 5 165340 103465 = true := by decide +kernel
theorem part69745 : scan (.fork 59 deck) 1 7 5 f69745 4 15340 10345 = true := by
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
    · exact part1325161
  · apply takeCell
    · decide +kernel
    · exact part1325162
  · apply takeCell
    · decide +kernel
    · exact part1325163
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1325170
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69748 : scan (.fork 59 deck) 1 7 5 f69748 4 18340 10348 = true := by decide +kernel
theorem part3670 : scan (.fork 59 deck) 1 7 6 f3670 3 340 1033 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69730
  · apply takeCell
    · decide +kernel
    · exact part69731
  · apply takeCell
    · decide +kernel
    · exact part69732
  · apply takeCell
    · decide +kernel
    · exact part69733
  · apply takeCell
    · decide +kernel
    · exact part69734
  · apply takeCell
    · decide +kernel
    · exact part69735
  · apply takeCell
    · decide +kernel
    · exact part69736
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69739
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69742
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69745
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69748

theorem part69749 : scan (.fork 59 deck) 1 7 5 f69749 4 440 10340 = true := by decide +kernel
theorem part69750 : scan (.fork 59 deck) 1 7 5 f69750 4 1440 10341 = true := by decide +kernel
theorem part69751 : scan (.fork 59 deck) 1 7 5 f69751 4 2440 10342 = true := by decide +kernel
theorem part69752 : scan (.fork 59 deck) 1 7 5 f69752 4 3440 10343 = true := by decide +kernel
theorem part3671 : scan (.fork 59 deck) 1 7 6 f3671 3 440 1034 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69749
  · apply takeCell
    · decide +kernel
    · exact part69750
  · apply takeCell
    · decide +kernel
    · exact part69751
  · apply takeCell
    · decide +kernel
    · exact part69752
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

theorem part3672 : scan (.fork 59 deck) 1 7 6 f3672 3 540 1035 = true := by decide +kernel
theorem part69788 : scan (.fork 59 deck) 1 7 5 f69788 4 1640 10361 = true := by decide +kernel
theorem part69789 : scan (.fork 59 deck) 1 7 5 f69789 4 2640 10362 = true := by decide +kernel
theorem part69790 : scan (.fork 59 deck) 1 7 5 f69790 4 3640 10363 = true := by decide +kernel
theorem part69796 : scan (.fork 59 deck) 1 7 5 f69796 4 9640 10369 = true := by decide +kernel
theorem part69797 : scan (.fork 59 deck) 1 7 5 f69797 4 10640 10370 = true := by decide +kernel
theorem part3673 : scan (.fork 59 deck) 1 7 6 f3673 3 640 1036 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69788
  · apply takeCell
    · decide +kernel
    · exact part69789
  · apply takeCell
    · decide +kernel
    · exact part69790
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69796
  · apply takeCell
    · decide +kernel
    · exact part69797
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69808 : scan (.fork 59 deck) 1 7 5 f69808 4 2740 10372 = true := by decide +kernel
theorem part69809 : scan (.fork 59 deck) 1 7 5 f69809 4 3740 10373 = true := by decide +kernel
theorem part69810 : scan (.fork 59 deck) 1 7 5 f69810 4 4740 10374 = true := by decide +kernel
theorem part69812 : scan (.fork 59 deck) 1 7 5 f69812 4 6740 10376 = true := by decide +kernel
theorem part69813 : scan (.fork 59 deck) 1 7 5 f69813 4 7740 10377 = true := by decide +kernel
theorem part69814 : scan (.fork 59 deck) 1 7 5 f69814 4 8740 10378 = true := by decide +kernel
theorem part69816 : scan (.fork 59 deck) 1 7 5 f69816 4 10740 10380 = true := by decide +kernel
theorem part69817 : scan (.fork 59 deck) 1 7 5 f69817 4 11740 10381 = true := by decide +kernel
theorem part69818 : scan (.fork 59 deck) 1 7 5 f69818 4 12740 10382 = true := by decide +kernel
theorem part69819 : scan (.fork 59 deck) 1 7 5 f69819 4 13740 10383 = true := by decide +kernel
theorem part69821 : scan (.fork 59 deck) 1 7 5 f69821 4 15740 10385 = true := by decide +kernel
theorem part69822 : scan (.fork 59 deck) 1 7 5 f69822 4 16740 10386 = true := by decide +kernel
theorem part3674 : scan (.fork 59 deck) 1 7 6 f3674 3 740 1037 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69808
  · apply takeCell
    · decide +kernel
    · exact part69809
  · apply takeCell
    · decide +kernel
    · exact part69810
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69812
  · apply takeCell
    · decide +kernel
    · exact part69813
  · apply takeCell
    · decide +kernel
    · exact part69814
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69816
  · apply takeCell
    · decide +kernel
    · exact part69817
  · apply takeCell
    · decide +kernel
    · exact part69818
  · apply takeCell
    · decide +kernel
    · exact part69819
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69821
  · apply takeCell
    · decide +kernel
    · exact part69822
  · decide +kernel
  · decide +kernel

theorem part69828 : scan (.fork 59 deck) 1 7 5 f69828 4 3840 10383 = true := by decide +kernel
theorem part69829 : scan (.fork 59 deck) 1 7 5 f69829 4 4840 10384 = true := by decide +kernel
theorem part69830 : scan (.fork 59 deck) 1 7 5 f69830 4 5840 10385 = true := by decide +kernel
theorem part69831 : scan (.fork 59 deck) 1 7 5 f69831 4 6840 10386 = true := by decide +kernel
theorem part69832 : scan (.fork 59 deck) 1 7 5 f69832 4 7840 10387 = true := by decide +kernel
theorem part69834 : scan (.fork 59 deck) 1 7 5 f69834 4 9840 10389 = true := by decide +kernel
theorem part69835 : scan (.fork 59 deck) 1 7 5 f69835 4 10840 10390 = true := by decide +kernel
theorem part69836 : scan (.fork 59 deck) 1 7 5 f69836 4 11840 10391 = true := by decide +kernel
theorem part69837 : scan (.fork 59 deck) 1 7 5 f69837 4 12840 10392 = true := by decide +kernel
theorem part69838 : scan (.fork 59 deck) 1 7 5 f69838 4 13840 10393 = true := by decide +kernel
theorem part69839 : scan (.fork 59 deck) 1 7 5 f69839 4 14840 10394 = true := by decide +kernel
theorem part3675 : scan (.fork 59 deck) 1 7 6 f3675 3 840 1038 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69828
  · apply takeCell
    · decide +kernel
    · exact part69829
  · apply takeCell
    · decide +kernel
    · exact part69830
  · apply takeCell
    · decide +kernel
    · exact part69831
  · apply takeCell
    · decide +kernel
    · exact part69832
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69834
  · apply takeCell
    · decide +kernel
    · exact part69835
  · apply takeCell
    · decide +kernel
    · exact part69836
  · apply takeCell
    · decide +kernel
    · exact part69837
  · apply takeCell
    · decide +kernel
    · exact part69838
  · apply takeCell
    · decide +kernel
    · exact part69839
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69844 : scan (.fork 59 deck) 1 7 5 f69844 4 940 10390 = true := by decide +kernel
theorem part69846 : scan (.fork 59 deck) 1 7 5 f69846 4 2940 10392 = true := by decide +kernel
theorem part69847 : scan (.fork 59 deck) 1 7 5 f69847 4 3940 10393 = true := by decide +kernel
theorem part69848 : scan (.fork 59 deck) 1 7 5 f69848 4 4940 10394 = true := by decide +kernel
theorem part69849 : scan (.fork 59 deck) 1 7 5 f69849 4 5940 10395 = true := by decide +kernel
theorem part69850 : scan (.fork 59 deck) 1 7 5 f69850 4 6940 10396 = true := by decide +kernel
theorem part69851 : scan (.fork 59 deck) 1 7 5 f69851 4 7940 10397 = true := by decide +kernel
theorem part69852 : scan (.fork 59 deck) 1 7 5 f69852 4 8940 10398 = true := by decide +kernel
theorem part69853 : scan (.fork 59 deck) 1 7 5 f69853 4 9940 10399 = true := by decide +kernel
theorem part1327226 : scan (.fork 59 deck) 1 7 4 f1327226 5 10940 104000 = true := by decide +kernel
theorem part1327227 : scan (.fork 59 deck) 1 7 4 f1327227 5 20940 104001 = true := by decide +kernel
theorem part1327229 : scan (.fork 59 deck) 1 7 4 f1327229 5 40940 104003 = true := by decide +kernel
theorem part1327235 : scan (.fork 59 deck) 1 7 4 f1327235 5 100940 104009 = true := by decide +kernel
theorem part1327236 : scan (.fork 59 deck) 1 7 4 f1327236 5 110940 104010 = true := by decide +kernel
theorem part1327237 : scan (.fork 59 deck) 1 7 4 f1327237 5 120940 104011 = true := by decide +kernel
theorem part69854 : scan (.fork 59 deck) 1 7 5 f69854 4 10940 10400 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1327226
  · apply takeCell
    · decide +kernel
    · exact part1327227
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1327229
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1327235
  · apply takeCell
    · decide +kernel
    · exact part1327236
  · apply takeCell
    · decide +kernel
    · exact part1327237
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1327247 : scan (.fork 59 deck) 1 7 4 f1327247 5 31940 104012 = true := by decide +kernel
theorem part1327252 : scan (.fork 59 deck) 1 7 4 f1327252 5 81940 104017 = true := by decide +kernel
theorem part1327253 : scan (.fork 59 deck) 1 7 4 f1327253 5 91940 104018 = true := by decide +kernel
theorem part1327255 : scan (.fork 59 deck) 1 7 4 f1327255 5 111940 104020 = true := by decide +kernel
theorem part1327256 : scan (.fork 59 deck) 1 7 4 f1327256 5 121940 104021 = true := by decide +kernel
theorem part1327257 : scan (.fork 59 deck) 1 7 4 f1327257 5 131940 104022 = true := by decide +kernel
theorem part69855 : scan (.fork 59 deck) 1 7 5 f69855 4 11940 10401 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1327247
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1327252
  · apply takeCell
    · decide +kernel
    · exact part1327253
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1327255
  · apply takeCell
    · decide +kernel
    · exact part1327256
  · apply takeCell
    · decide +kernel
    · exact part1327257
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69856 : scan (.fork 59 deck) 1 7 5 f69856 4 12940 10402 = true := by decide +kernel
theorem part69858 : scan (.fork 59 deck) 1 7 5 f69858 4 14940 10404 = true := by decide +kernel
theorem part69859 : scan (.fork 59 deck) 1 7 5 f69859 4 15940 10405 = true := by decide +kernel
theorem part69860 : scan (.fork 59 deck) 1 7 5 f69860 4 16940 10406 = true := by decide +kernel
theorem part69861 : scan (.fork 59 deck) 1 7 5 f69861 4 17940 10407 = true := by decide +kernel
theorem part69862 : scan (.fork 59 deck) 1 7 5 f69862 4 18940 10408 = true := by decide +kernel
theorem part3676 : scan (.fork 59 deck) 1 7 6 f3676 3 940 1039 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69844
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69846
  · apply takeCell
    · decide +kernel
    · exact part69847
  · apply takeCell
    · decide +kernel
    · exact part69848
  · apply takeCell
    · decide +kernel
    · exact part69849
  · apply takeCell
    · decide +kernel
    · exact part69850
  · apply takeCell
    · decide +kernel
    · exact part69851
  · apply takeCell
    · decide +kernel
    · exact part69852
  · apply takeCell
    · decide +kernel
    · exact part69853
  · apply takeCell
    · decide +kernel
    · exact part69854
  · apply takeCell
    · decide +kernel
    · exact part69855
  · apply takeCell
    · decide +kernel
    · exact part69856
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69858
  · apply takeCell
    · decide +kernel
    · exact part69859
  · apply takeCell
    · decide +kernel
    · exact part69860
  · apply takeCell
    · decide +kernel
    · exact part69861
  · apply takeCell
    · decide +kernel
    · exact part69862

theorem part69868 : scan (.fork 59 deck) 1 7 5 f69868 4 6040 10405 = true := by decide +kernel
theorem part69869 : scan (.fork 59 deck) 1 7 5 f69869 4 7040 10406 = true := by decide +kernel
theorem part69870 : scan (.fork 59 deck) 1 7 5 f69870 4 8040 10407 = true := by decide +kernel
theorem part69871 : scan (.fork 59 deck) 1 7 5 f69871 4 9040 10408 = true := by decide +kernel
theorem part69872 : scan (.fork 59 deck) 1 7 5 f69872 4 10040 10409 = true := by decide +kernel
theorem part69873 : scan (.fork 59 deck) 1 7 5 f69873 4 11040 10410 = true := by decide +kernel
theorem part69874 : scan (.fork 59 deck) 1 7 5 f69874 4 12040 10411 = true := by decide +kernel
theorem part69875 : scan (.fork 59 deck) 1 7 5 f69875 4 13040 10412 = true := by decide +kernel
theorem part69876 : scan (.fork 59 deck) 1 7 5 f69876 4 14040 10413 = true := by decide +kernel
theorem part69877 : scan (.fork 59 deck) 1 7 5 f69877 4 15040 10414 = true := by decide +kernel
theorem part69878 : scan (.fork 59 deck) 1 7 5 f69878 4 16040 10415 = true := by decide +kernel
theorem part69879 : scan (.fork 59 deck) 1 7 5 f69879 4 17040 10416 = true := by decide +kernel
theorem part69880 : scan (.fork 59 deck) 1 7 5 f69880 4 18040 10417 = true := by decide +kernel
theorem part3677 : scan (.fork 59 deck) 1 7 6 f3677 3 1040 1040 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69868
  · apply takeCell
    · decide +kernel
    · exact part69869
  · apply takeCell
    · decide +kernel
    · exact part69870
  · apply takeCell
    · decide +kernel
    · exact part69871
  · apply takeCell
    · decide +kernel
    · exact part69872
  · apply takeCell
    · decide +kernel
    · exact part69873
  · apply takeCell
    · decide +kernel
    · exact part69874
  · apply takeCell
    · decide +kernel
    · exact part69875
  · apply takeCell
    · decide +kernel
    · exact part69876
  · apply takeCell
    · decide +kernel
    · exact part69877
  · apply takeCell
    · decide +kernel
    · exact part69878
  · apply takeCell
    · decide +kernel
    · exact part69879
  · apply takeCell
    · decide +kernel
    · exact part69880
  · decide +kernel

theorem part69882 : scan (.fork 59 deck) 1 7 5 f69882 4 1140 10410 = true := by decide +kernel
theorem part69884 : scan (.fork 59 deck) 1 7 5 f69884 4 3140 10412 = true := by decide +kernel
theorem part69885 : scan (.fork 59 deck) 1 7 5 f69885 4 4140 10413 = true := by decide +kernel
theorem part69887 : scan (.fork 59 deck) 1 7 5 f69887 4 6140 10415 = true := by decide +kernel
theorem part69888 : scan (.fork 59 deck) 1 7 5 f69888 4 7140 10416 = true := by decide +kernel
theorem part69889 : scan (.fork 59 deck) 1 7 5 f69889 4 8140 10417 = true := by decide +kernel
theorem part69890 : scan (.fork 59 deck) 1 7 5 f69890 4 9140 10418 = true := by decide +kernel
theorem part69891 : scan (.fork 59 deck) 1 7 5 f69891 4 10140 10419 = true := by decide +kernel
theorem part69892 : scan (.fork 59 deck) 1 7 5 f69892 4 11140 10420 = true := by decide +kernel
theorem part69893 : scan (.fork 59 deck) 1 7 5 f69893 4 12140 10421 = true := by decide +kernel
theorem part69894 : scan (.fork 59 deck) 1 7 5 f69894 4 13140 10422 = true := by decide +kernel
theorem part69895 : scan (.fork 59 deck) 1 7 5 f69895 4 14140 10423 = true := by decide +kernel
theorem part69896 : scan (.fork 59 deck) 1 7 5 f69896 4 15140 10424 = true := by decide +kernel
theorem part69897 : scan (.fork 59 deck) 1 7 5 f69897 4 16140 10425 = true := by decide +kernel
theorem part69898 : scan (.fork 59 deck) 1 7 5 f69898 4 17140 10426 = true := by decide +kernel
theorem part69899 : scan (.fork 59 deck) 1 7 5 f69899 4 18140 10427 = true := by decide +kernel
theorem part3678 : scan (.fork 59 deck) 1 7 6 f3678 3 1140 1041 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69884
  · apply takeCell
    · decide +kernel
    · exact part69885
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69887
  · apply takeCell
    · decide +kernel
    · exact part69888
  · apply takeCell
    · decide +kernel
    · exact part69889
  · apply takeCell
    · decide +kernel
    · exact part69890
  · apply takeCell
    · decide +kernel
    · exact part69891
  · apply takeCell
    · decide +kernel
    · exact part69892
  · apply takeCell
    · decide +kernel
    · exact part69893
  · apply takeCell
    · decide +kernel
    · exact part69894
  · apply takeCell
    · decide +kernel
    · exact part69895
  · apply takeCell
    · decide +kernel
    · exact part69896
  · apply takeCell
    · decide +kernel
    · exact part69897
  · apply takeCell
    · decide +kernel
    · exact part69898
  · apply takeCell
    · decide +kernel
    · exact part69899
  · decide +kernel

theorem part69909 : scan (.fork 59 deck) 1 7 5 f69909 4 9240 10428 = true := by decide +kernel
theorem part69910 : scan (.fork 59 deck) 1 7 5 f69910 4 10240 10429 = true := by decide +kernel
theorem part69911 : scan (.fork 59 deck) 1 7 5 f69911 4 11240 10430 = true := by decide +kernel
theorem part69912 : scan (.fork 59 deck) 1 7 5 f69912 4 12240 10431 = true := by decide +kernel
theorem part1328347 : scan (.fork 59 deck) 1 7 4 f1328347 5 13240 104320 = true := by decide +kernel
theorem part1328350 : scan (.fork 59 deck) 1 7 4 f1328350 5 43240 104323 = true := by decide +kernel
theorem part1328353 : scan (.fork 59 deck) 1 7 4 f1328353 5 73240 104326 = true := by decide +kernel
theorem part1328355 : scan (.fork 59 deck) 1 7 4 f1328355 5 93240 104328 = true := by decide +kernel
theorem part1328356 : scan (.fork 59 deck) 1 7 4 f1328356 5 103240 104329 = true := by decide +kernel
theorem part1328357 : scan (.fork 59 deck) 1 7 4 f1328357 5 113240 104330 = true := by decide +kernel
theorem part1328359 : scan (.fork 59 deck) 1 7 4 f1328359 5 133240 104332 = true := by decide +kernel
theorem part69913 : scan (.fork 59 deck) 1 7 5 f69913 4 13240 10432 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1328347
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1328350
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1328353
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1328355
  · apply takeCell
    · decide +kernel
    · exact part1328356
  · apply takeCell
    · decide +kernel
    · exact part1328357
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1328359
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1328370 : scan (.fork 59 deck) 1 7 4 f1328370 5 54240 104334 = true := by decide +kernel
theorem part1328372 : scan (.fork 59 deck) 1 7 4 f1328372 5 74240 104336 = true := by decide +kernel
theorem part1328373 : scan (.fork 59 deck) 1 7 4 f1328373 5 84240 104337 = true := by decide +kernel
theorem part1328374 : scan (.fork 59 deck) 1 7 4 f1328374 5 94240 104338 = true := by decide +kernel
theorem part1328375 : scan (.fork 59 deck) 1 7 4 f1328375 5 104240 104339 = true := by decide +kernel
theorem part1328376 : scan (.fork 59 deck) 1 7 4 f1328376 5 114240 104340 = true := by decide +kernel
theorem part1328377 : scan (.fork 59 deck) 1 7 4 f1328377 5 124240 104341 = true := by decide +kernel
theorem part1328378 : scan (.fork 59 deck) 1 7 4 f1328378 5 134240 104342 = true := by decide +kernel
theorem part69914 : scan (.fork 59 deck) 1 7 5 f69914 4 14240 10433 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1328370
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1328372
  · apply takeCell
    · decide +kernel
    · exact part1328373
  · apply takeCell
    · decide +kernel
    · exact part1328374
  · apply takeCell
    · decide +kernel
    · exact part1328375
  · apply takeCell
    · decide +kernel
    · exact part1328376
  · apply takeCell
    · decide +kernel
    · exact part1328377
  · apply takeCell
    · decide +kernel
    · exact part1328378
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69915 : scan (.fork 59 deck) 1 7 5 f69915 4 15240 10434 = true := by decide +kernel
theorem part69916 : scan (.fork 59 deck) 1 7 5 f69916 4 16240 10435 = true := by decide +kernel
theorem part69917 : scan (.fork 59 deck) 1 7 5 f69917 4 17240 10436 = true := by decide +kernel
theorem part3679 : scan (.fork 59 deck) 1 7 6 f3679 3 1240 1042 = true := by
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
    · exact part69909
  · apply takeCell
    · decide +kernel
    · exact part69910
  · apply takeCell
    · decide +kernel
    · exact part69911
  · apply takeCell
    · decide +kernel
    · exact part69912
  · apply takeCell
    · decide +kernel
    · exact part69913
  · apply takeCell
    · decide +kernel
    · exact part69914
  · apply takeCell
    · decide +kernel
    · exact part69915
  · apply takeCell
    · decide +kernel
    · exact part69916
  · apply takeCell
    · decide +kernel
    · exact part69917
  · decide +kernel
  · decide +kernel

theorem part69925 : scan (.fork 59 deck) 1 7 5 f69925 4 6340 10435 = true := by decide +kernel
theorem part69937 : scan (.fork 59 deck) 1 7 5 f69937 4 18340 10447 = true := by decide +kernel
theorem part69938 : scan (.fork 59 deck) 1 7 5 f69938 4 19340 10448 = true := by decide +kernel
theorem part3680 : scan (.fork 59 deck) 1 7 6 f3680 3 1340 1043 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69925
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
    · exact part69937
  · apply takeCell
    · decide +kernel
    · exact part69938

theorem part69942 : scan (.fork 59 deck) 1 7 5 f69942 4 4440 10443 = true := by decide +kernel
theorem part69943 : scan (.fork 59 deck) 1 7 5 f69943 4 5440 10444 = true := by decide +kernel
theorem part69946 : scan (.fork 59 deck) 1 7 5 f69946 4 8440 10447 = true := by decide +kernel
theorem part69948 : scan (.fork 59 deck) 1 7 5 f69948 4 10440 10449 = true := by decide +kernel
theorem part69950 : scan (.fork 59 deck) 1 7 5 f69950 4 12440 10451 = true := by decide +kernel
theorem part69951 : scan (.fork 59 deck) 1 7 5 f69951 4 13440 10452 = true := by decide +kernel
theorem part3681 : scan (.fork 59 deck) 1 7 6 f3681 3 1440 1044 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69942
  · apply takeCell
    · decide +kernel
    · exact part69943
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69946
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69948
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69950
  · apply takeCell
    · decide +kernel
    · exact part69951
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69958 : scan (.fork 59 deck) 1 7 5 f69958 4 1540 10450 = true := by decide +kernel
theorem part69967 : scan (.fork 59 deck) 1 7 5 f69967 4 10540 10459 = true := by decide +kernel
theorem part69968 : scan (.fork 59 deck) 1 7 5 f69968 4 11540 10460 = true := by decide +kernel
theorem part69970 : scan (.fork 59 deck) 1 7 5 f69970 4 13540 10462 = true := by decide +kernel
theorem part69975 : scan (.fork 59 deck) 1 7 5 f69975 4 18540 10467 = true := by decide +kernel
theorem part69976 : scan (.fork 59 deck) 1 7 5 f69976 4 19540 10468 = true := by decide +kernel
theorem part3682 : scan (.fork 59 deck) 1 7 6 f3682 3 1540 1045 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69958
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
    · exact part69967
  · apply takeCell
    · decide +kernel
    · exact part69968
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69970
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69975
  · apply takeCell
    · decide +kernel
    · exact part69976

theorem part69980 : scan (.fork 59 deck) 1 7 5 f69980 4 4640 10463 = true := by decide +kernel
theorem part69981 : scan (.fork 59 deck) 1 7 5 f69981 4 5640 10464 = true := by decide +kernel
theorem part69982 : scan (.fork 59 deck) 1 7 5 f69982 4 6640 10465 = true := by decide +kernel
theorem part69983 : scan (.fork 59 deck) 1 7 5 f69983 4 7640 10466 = true := by decide +kernel
theorem part69986 : scan (.fork 59 deck) 1 7 5 f69986 4 10640 10469 = true := by decide +kernel
theorem part69989 : scan (.fork 59 deck) 1 7 5 f69989 4 13640 10472 = true := by decide +kernel
theorem part69991 : scan (.fork 59 deck) 1 7 5 f69991 4 15640 10474 = true := by decide +kernel
theorem part69992 : scan (.fork 59 deck) 1 7 5 f69992 4 16640 10475 = true := by decide +kernel
theorem part3683 : scan (.fork 59 deck) 1 7 6 f3683 3 1640 1046 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69980
  · apply takeCell
    · decide +kernel
    · exact part69981
  · apply takeCell
    · decide +kernel
    · exact part69982
  · apply takeCell
    · decide +kernel
    · exact part69983
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69986
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69989
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69991
  · apply takeCell
    · decide +kernel
    · exact part69992
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part69996 : scan (.fork 59 deck) 1 7 5 f69996 4 1740 10470 = true := by decide +kernel
theorem part69998 : scan (.fork 59 deck) 1 7 5 f69998 4 3740 10472 = true := by decide +kernel
theorem part70004 : scan (.fork 59 deck) 1 7 5 f70004 4 9740 10478 = true := by decide +kernel
theorem part70005 : scan (.fork 59 deck) 1 7 5 f70005 4 10740 10479 = true := by decide +kernel
theorem part70008 : scan (.fork 59 deck) 1 7 5 f70008 4 13740 10482 = true := by decide +kernel
theorem part70013 : scan (.fork 59 deck) 1 7 5 f70013 4 18740 10487 = true := by decide +kernel
theorem part70014 : scan (.fork 59 deck) 1 7 5 f70014 4 19740 10488 = true := by decide +kernel
theorem part3684 : scan (.fork 59 deck) 1 7 6 f3684 3 1740 1047 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69996
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69998
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70004
  · apply takeCell
    · decide +kernel
    · exact part70005
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70008
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70013
  · apply takeCell
    · decide +kernel
    · exact part70014

theorem part193 : scan (.fork 59 deck) 1 7 7 f193 2 40 103 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3667
  · apply takeCell
    · decide +kernel
    · exact part3668
  · apply takeCell
    · decide +kernel
    · exact part3669
  · apply takeCell
    · decide +kernel
    · exact part3670
  · apply takeCell
    · decide +kernel
    · exact part3671
  · apply takeCell
    · decide +kernel
    · exact part3672
  · apply takeCell
    · decide +kernel
    · exact part3673
  · apply takeCell
    · decide +kernel
    · exact part3674
  · apply takeCell
    · decide +kernel
    · exact part3675
  · apply takeCell
    · decide +kernel
    · exact part3676
  · apply takeCell
    · decide +kernel
    · exact part3677
  · apply takeCell
    · decide +kernel
    · exact part3678
  · apply takeCell
    · decide +kernel
    · exact part3679
  · apply takeCell
    · decide +kernel
    · exact part3680
  · apply takeCell
    · decide +kernel
    · exact part3681
  · apply takeCell
    · decide +kernel
    · exact part3682
  · apply takeCell
    · decide +kernel
    · exact part3683
  · apply takeCell
    · decide +kernel
    · exact part3684
  · decide +kernel

theorem part70122 : scan (.fork 59 deck) 1 7 5 f70122 4 12450 10452 = true := by decide +kernel
theorem part70123 : scan (.fork 59 deck) 1 7 5 f70123 4 13450 10453 = true := by decide +kernel
theorem part70124 : scan (.fork 59 deck) 1 7 5 f70124 4 14450 10454 = true := by decide +kernel
theorem part70125 : scan (.fork 59 deck) 1 7 5 f70125 4 15450 10455 = true := by decide +kernel
theorem part70126 : scan (.fork 59 deck) 1 7 5 f70126 4 16450 10456 = true := by decide +kernel
theorem part70128 : scan (.fork 59 deck) 1 7 5 f70128 4 18450 10458 = true := by decide +kernel
theorem part3690 : scan (.fork 59 deck) 1 7 6 f3690 3 450 1044 = true := by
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
    · exact part70122
  · apply takeCell
    · decide +kernel
    · exact part70123
  · apply takeCell
    · decide +kernel
    · exact part70124
  · apply takeCell
    · decide +kernel
    · exact part70125
  · apply takeCell
    · decide +kernel
    · exact part70126
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70128

theorem part70129 : scan (.fork 59 deck) 1 7 5 f70129 4 550 10450 = true := by decide +kernel
theorem part70130 : scan (.fork 59 deck) 1 7 5 f70130 4 1550 10451 = true := by decide +kernel
theorem part70131 : scan (.fork 59 deck) 1 7 5 f70131 4 2550 10452 = true := by decide +kernel
theorem part70132 : scan (.fork 59 deck) 1 7 5 f70132 4 3550 10453 = true := by decide +kernel
theorem part70133 : scan (.fork 59 deck) 1 7 5 f70133 4 4550 10454 = true := by decide +kernel
theorem part70134 : scan (.fork 59 deck) 1 7 5 f70134 4 5550 10455 = true := by decide +kernel
theorem part70136 : scan (.fork 59 deck) 1 7 5 f70136 4 7550 10457 = true := by decide +kernel
theorem part70137 : scan (.fork 59 deck) 1 7 5 f70137 4 8550 10458 = true := by decide +kernel
theorem part70138 : scan (.fork 59 deck) 1 7 5 f70138 4 9550 10459 = true := by decide +kernel
theorem part70139 : scan (.fork 59 deck) 1 7 5 f70139 4 10550 10460 = true := by decide +kernel
theorem part70140 : scan (.fork 59 deck) 1 7 5 f70140 4 11550 10461 = true := by decide +kernel
theorem part3691 : scan (.fork 59 deck) 1 7 6 f3691 3 550 1045 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70129
  · apply takeCell
    · decide +kernel
    · exact part70130
  · apply takeCell
    · decide +kernel
    · exact part70131
  · apply takeCell
    · decide +kernel
    · exact part70132
  · apply takeCell
    · decide +kernel
    · exact part70133
  · apply takeCell
    · decide +kernel
    · exact part70134
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70136
  · apply takeCell
    · decide +kernel
    · exact part70137
  · apply takeCell
    · decide +kernel
    · exact part70138
  · apply takeCell
    · decide +kernel
    · exact part70139
  · apply takeCell
    · decide +kernel
    · exact part70140
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70148 : scan (.fork 59 deck) 1 7 5 f70148 4 650 10460 = true := by decide +kernel
theorem part70149 : scan (.fork 59 deck) 1 7 5 f70149 4 1650 10461 = true := by decide +kernel
theorem part70150 : scan (.fork 59 deck) 1 7 5 f70150 4 2650 10462 = true := by decide +kernel
theorem part70151 : scan (.fork 59 deck) 1 7 5 f70151 4 3650 10463 = true := by decide +kernel
theorem part70152 : scan (.fork 59 deck) 1 7 5 f70152 4 4650 10464 = true := by decide +kernel
theorem part70153 : scan (.fork 59 deck) 1 7 5 f70153 4 5650 10465 = true := by decide +kernel
theorem part70154 : scan (.fork 59 deck) 1 7 5 f70154 4 6650 10466 = true := by decide +kernel
theorem part70155 : scan (.fork 59 deck) 1 7 5 f70155 4 7650 10467 = true := by decide +kernel
theorem part70156 : scan (.fork 59 deck) 1 7 5 f70156 4 8650 10468 = true := by decide +kernel
theorem part70157 : scan (.fork 59 deck) 1 7 5 f70157 4 9650 10469 = true := by decide +kernel
theorem part70158 : scan (.fork 59 deck) 1 7 5 f70158 4 10650 10470 = true := by decide +kernel
theorem part70162 : scan (.fork 59 deck) 1 7 5 f70162 4 14650 10474 = true := by decide +kernel
theorem part70163 : scan (.fork 59 deck) 1 7 5 f70163 4 15650 10475 = true := by decide +kernel
theorem part70164 : scan (.fork 59 deck) 1 7 5 f70164 4 16650 10476 = true := by decide +kernel
theorem part70165 : scan (.fork 59 deck) 1 7 5 f70165 4 17650 10477 = true := by decide +kernel
theorem part70166 : scan (.fork 59 deck) 1 7 5 f70166 4 18650 10478 = true := by decide +kernel
theorem part3692 : scan (.fork 59 deck) 1 7 6 f3692 3 650 1046 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70148
  · apply takeCell
    · decide +kernel
    · exact part70149
  · apply takeCell
    · decide +kernel
    · exact part70150
  · apply takeCell
    · decide +kernel
    · exact part70151
  · apply takeCell
    · decide +kernel
    · exact part70152
  · apply takeCell
    · decide +kernel
    · exact part70153
  · apply takeCell
    · decide +kernel
    · exact part70154
  · apply takeCell
    · decide +kernel
    · exact part70155
  · apply takeCell
    · decide +kernel
    · exact part70156
  · apply takeCell
    · decide +kernel
    · exact part70157
  · apply takeCell
    · decide +kernel
    · exact part70158
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70162
  · apply takeCell
    · decide +kernel
    · exact part70163
  · apply takeCell
    · decide +kernel
    · exact part70164
  · apply takeCell
    · decide +kernel
    · exact part70165
  · apply takeCell
    · decide +kernel
    · exact part70166

theorem part70168 : scan (.fork 59 deck) 1 7 5 f70168 4 1750 10471 = true := by decide +kernel
theorem part70169 : scan (.fork 59 deck) 1 7 5 f70169 4 2750 10472 = true := by decide +kernel
theorem part1333231 : scan (.fork 59 deck) 1 7 4 f1333231 5 13750 104731 = true := by decide +kernel
theorem part1333233 : scan (.fork 59 deck) 1 7 4 f1333233 5 33750 104733 = true := by decide +kernel
theorem part1333237 : scan (.fork 59 deck) 1 7 4 f1333237 5 73750 104737 = true := by decide +kernel
theorem part1333238 : scan (.fork 59 deck) 1 7 4 f1333238 5 83750 104738 = true := by decide +kernel
theorem part1333240 : scan (.fork 59 deck) 1 7 4 f1333240 5 103750 104740 = true := by decide +kernel
theorem part1333242 : scan (.fork 59 deck) 1 7 4 f1333242 5 123750 104742 = true := by decide +kernel
theorem part70170 : scan (.fork 59 deck) 1 7 5 f70170 4 3750 10473 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333231
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333233
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333237
  · apply takeCell
    · decide +kernel
    · exact part1333238
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333242
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1333250 : scan (.fork 59 deck) 1 7 4 f1333250 5 14750 104741 = true := by decide +kernel
theorem part1333256 : scan (.fork 59 deck) 1 7 4 f1333256 5 74750 104747 = true := by decide +kernel
theorem part1333257 : scan (.fork 59 deck) 1 7 4 f1333257 5 84750 104748 = true := by decide +kernel
theorem part1333258 : scan (.fork 59 deck) 1 7 4 f1333258 5 94750 104749 = true := by decide +kernel
theorem part1333259 : scan (.fork 59 deck) 1 7 4 f1333259 5 104750 104750 = true := by decide +kernel
theorem part1333260 : scan (.fork 59 deck) 1 7 4 f1333260 5 114750 104751 = true := by decide +kernel
theorem part1333265 : scan (.fork 59 deck) 1 7 4 f1333265 5 164750 104756 = true := by decide +kernel
theorem part70171 : scan (.fork 59 deck) 1 7 5 f70171 4 4750 10474 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333250
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333256
  · apply takeCell
    · decide +kernel
    · exact part1333257
  · apply takeCell
    · decide +kernel
    · exact part1333258
  · apply takeCell
    · decide +kernel
    · exact part1333259
  · apply takeCell
    · decide +kernel
    · exact part1333260
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333265
  · decide +kernel
  · decide +kernel

theorem part1333272 : scan (.fork 59 deck) 1 7 4 f1333272 5 45750 104754 = true := by decide +kernel
theorem part1333273 : scan (.fork 59 deck) 1 7 4 f1333273 5 55750 104755 = true := by decide +kernel
theorem part1333274 : scan (.fork 59 deck) 1 7 4 f1333274 5 65750 104756 = true := by decide +kernel
theorem part1333275 : scan (.fork 59 deck) 1 7 4 f1333275 5 75750 104757 = true := by decide +kernel
theorem part1333278 : scan (.fork 59 deck) 1 7 4 f1333278 5 105750 104760 = true := by decide +kernel
theorem part1333279 : scan (.fork 59 deck) 1 7 4 f1333279 5 115750 104761 = true := by decide +kernel
theorem part1333280 : scan (.fork 59 deck) 1 7 4 f1333280 5 125750 104762 = true := by decide +kernel
theorem part1333283 : scan (.fork 59 deck) 1 7 4 f1333283 5 155750 104765 = true := by decide +kernel
theorem part70172 : scan (.fork 59 deck) 1 7 5 f70172 4 5750 10475 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333272
  · apply takeCell
    · decide +kernel
    · exact part1333273
  · apply takeCell
    · decide +kernel
    · exact part1333274
  · apply takeCell
    · decide +kernel
    · exact part1333275
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333278
  · apply takeCell
    · decide +kernel
    · exact part1333279
  · apply takeCell
    · decide +kernel
    · exact part1333280
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333283
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70173 : scan (.fork 59 deck) 1 7 5 f70173 4 6750 10476 = true := by decide +kernel
theorem part70174 : scan (.fork 59 deck) 1 7 5 f70174 4 7750 10477 = true := by decide +kernel
theorem part70175 : scan (.fork 59 deck) 1 7 5 f70175 4 8750 10478 = true := by decide +kernel
theorem part70176 : scan (.fork 59 deck) 1 7 5 f70176 4 9750 10479 = true := by decide +kernel
theorem part70177 : scan (.fork 59 deck) 1 7 5 f70177 4 10750 10480 = true := by decide +kernel
theorem part70178 : scan (.fork 59 deck) 1 7 5 f70178 4 11750 10481 = true := by decide +kernel
theorem part70179 : scan (.fork 59 deck) 1 7 5 f70179 4 12750 10482 = true := by decide +kernel
theorem part70180 : scan (.fork 59 deck) 1 7 5 f70180 4 13750 10483 = true := by decide +kernel
theorem part70181 : scan (.fork 59 deck) 1 7 5 f70181 4 14750 10484 = true := by decide +kernel
theorem part70182 : scan (.fork 59 deck) 1 7 5 f70182 4 15750 10485 = true := by decide +kernel
theorem part70184 : scan (.fork 59 deck) 1 7 5 f70184 4 17750 10487 = true := by decide +kernel
theorem part3693 : scan (.fork 59 deck) 1 7 6 f3693 3 750 1047 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70168
  · apply takeCell
    · decide +kernel
    · exact part70169
  · apply takeCell
    · decide +kernel
    · exact part70170
  · apply takeCell
    · decide +kernel
    · exact part70171
  · apply takeCell
    · decide +kernel
    · exact part70172
  · apply takeCell
    · decide +kernel
    · exact part70173
  · apply takeCell
    · decide +kernel
    · exact part70174
  · apply takeCell
    · decide +kernel
    · exact part70175
  · apply takeCell
    · decide +kernel
    · exact part70176
  · apply takeCell
    · decide +kernel
    · exact part70177
  · apply takeCell
    · decide +kernel
    · exact part70178
  · apply takeCell
    · decide +kernel
    · exact part70179
  · apply takeCell
    · decide +kernel
    · exact part70180
  · apply takeCell
    · decide +kernel
    · exact part70181
  · apply takeCell
    · decide +kernel
    · exact part70182
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70184
  · decide +kernel

theorem part70186 : scan (.fork 59 deck) 1 7 5 f70186 4 850 10480 = true := by decide +kernel
theorem part70187 : scan (.fork 59 deck) 1 7 5 f70187 4 1850 10481 = true := by decide +kernel
theorem part70188 : scan (.fork 59 deck) 1 7 5 f70188 4 2850 10482 = true := by decide +kernel
theorem part70189 : scan (.fork 59 deck) 1 7 5 f70189 4 3850 10483 = true := by decide +kernel
theorem part70190 : scan (.fork 59 deck) 1 7 5 f70190 4 4850 10484 = true := by decide +kernel
theorem part70191 : scan (.fork 59 deck) 1 7 5 f70191 4 5850 10485 = true := by decide +kernel
theorem part70192 : scan (.fork 59 deck) 1 7 5 f70192 4 6850 10486 = true := by decide +kernel
theorem part70193 : scan (.fork 59 deck) 1 7 5 f70193 4 7850 10487 = true := by decide +kernel
theorem part70194 : scan (.fork 59 deck) 1 7 5 f70194 4 8850 10488 = true := by decide +kernel
theorem part70195 : scan (.fork 59 deck) 1 7 5 f70195 4 9850 10489 = true := by decide +kernel
theorem part1333730 : scan (.fork 59 deck) 1 7 4 f1333730 5 70850 104906 = true := by decide +kernel
theorem part1333731 : scan (.fork 59 deck) 1 7 4 f1333731 5 80850 104907 = true := by decide +kernel
theorem part1333732 : scan (.fork 59 deck) 1 7 4 f1333732 5 90850 104908 = true := by decide +kernel
theorem part1333733 : scan (.fork 59 deck) 1 7 4 f1333733 5 100850 104909 = true := by decide +kernel
theorem part1333738 : scan (.fork 59 deck) 1 7 4 f1333738 5 150850 104914 = true := by decide +kernel
theorem part1333739 : scan (.fork 59 deck) 1 7 4 f1333739 5 160850 104915 = true := by decide +kernel
theorem part1333741 : scan (.fork 59 deck) 1 7 4 f1333741 5 180850 104917 = true := by decide +kernel
theorem part70196 : scan (.fork 59 deck) 1 7 5 f70196 4 10850 10490 = true := by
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
    · exact part1333730
  · apply takeCell
    · decide +kernel
    · exact part1333731
  · apply takeCell
    · decide +kernel
    · exact part1333732
  · apply takeCell
    · decide +kernel
    · exact part1333733
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333738
  · apply takeCell
    · decide +kernel
    · exact part1333739
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1333741
  · decide +kernel

theorem part70197 : scan (.fork 59 deck) 1 7 5 f70197 4 11850 10491 = true := by decide +kernel
theorem part70198 : scan (.fork 59 deck) 1 7 5 f70198 4 12850 10492 = true := by decide +kernel
theorem part70199 : scan (.fork 59 deck) 1 7 5 f70199 4 13850 10493 = true := by decide +kernel
theorem part70200 : scan (.fork 59 deck) 1 7 5 f70200 4 14850 10494 = true := by decide +kernel
theorem part3694 : scan (.fork 59 deck) 1 7 6 f3694 3 850 1048 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70186
  · apply takeCell
    · decide +kernel
    · exact part70187
  · apply takeCell
    · decide +kernel
    · exact part70188
  · apply takeCell
    · decide +kernel
    · exact part70189
  · apply takeCell
    · decide +kernel
    · exact part70190
  · apply takeCell
    · decide +kernel
    · exact part70191
  · apply takeCell
    · decide +kernel
    · exact part70192
  · apply takeCell
    · decide +kernel
    · exact part70193
  · apply takeCell
    · decide +kernel
    · exact part70194
  · apply takeCell
    · decide +kernel
    · exact part70195
  · apply takeCell
    · decide +kernel
    · exact part70196
  · apply takeCell
    · decide +kernel
    · exact part70197
  · apply takeCell
    · decide +kernel
    · exact part70198
  · apply takeCell
    · decide +kernel
    · exact part70199
  · apply takeCell
    · decide +kernel
    · exact part70200
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70208 : scan (.fork 59 deck) 1 7 5 f70208 4 3950 10493 = true := by decide +kernel
theorem part70209 : scan (.fork 59 deck) 1 7 5 f70209 4 4950 10494 = true := by decide +kernel
theorem part70210 : scan (.fork 59 deck) 1 7 5 f70210 4 5950 10495 = true := by decide +kernel
theorem part70211 : scan (.fork 59 deck) 1 7 5 f70211 4 6950 10496 = true := by decide +kernel
theorem part70212 : scan (.fork 59 deck) 1 7 5 f70212 4 7950 10497 = true := by decide +kernel
theorem part70213 : scan (.fork 59 deck) 1 7 5 f70213 4 8950 10498 = true := by decide +kernel
theorem part70214 : scan (.fork 59 deck) 1 7 5 f70214 4 9950 10499 = true := by decide +kernel
theorem part70215 : scan (.fork 59 deck) 1 7 5 f70215 4 10950 10500 = true := by decide +kernel
theorem part70216 : scan (.fork 59 deck) 1 7 5 f70216 4 11950 10501 = true := by decide +kernel
theorem part70217 : scan (.fork 59 deck) 1 7 5 f70217 4 12950 10502 = true := by decide +kernel
theorem part70218 : scan (.fork 59 deck) 1 7 5 f70218 4 13950 10503 = true := by decide +kernel
theorem part70219 : scan (.fork 59 deck) 1 7 5 f70219 4 14950 10504 = true := by decide +kernel
theorem part3695 : scan (.fork 59 deck) 1 7 6 f3695 3 950 1049 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70208
  · apply takeCell
    · decide +kernel
    · exact part70209
  · apply takeCell
    · decide +kernel
    · exact part70210
  · apply takeCell
    · decide +kernel
    · exact part70211
  · apply takeCell
    · decide +kernel
    · exact part70212
  · apply takeCell
    · decide +kernel
    · exact part70213
  · apply takeCell
    · decide +kernel
    · exact part70214
  · apply takeCell
    · decide +kernel
    · exact part70215
  · apply takeCell
    · decide +kernel
    · exact part70216
  · apply takeCell
    · decide +kernel
    · exact part70217
  · apply takeCell
    · decide +kernel
    · exact part70218
  · apply takeCell
    · decide +kernel
    · exact part70219
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1334342 : scan (.fork 59 deck) 1 7 4 f1334342 5 105050 105050 = true := by decide +kernel
theorem part1334343 : scan (.fork 59 deck) 1 7 4 f1334343 5 115050 105051 = true := by decide +kernel
theorem part1334344 : scan (.fork 59 deck) 1 7 4 f1334344 5 125050 105052 = true := by decide +kernel
theorem part70228 : scan (.fork 59 deck) 1 7 5 f70228 4 5050 10504 = true := by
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
    · exact part1334342
  · apply takeCell
    · decide +kernel
    · exact part1334343
  · apply takeCell
    · decide +kernel
    · exact part1334344
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1334351 : scan (.fork 59 deck) 1 7 4 f1334351 5 6050 105050 = true := by decide +kernel
theorem part1334352 : scan (.fork 59 deck) 1 7 4 f1334352 5 16050 105051 = true := by decide +kernel
theorem part1334353 : scan (.fork 59 deck) 1 7 4 f1334353 5 26050 105052 = true := by decide +kernel
theorem part1334355 : scan (.fork 59 deck) 1 7 4 f1334355 5 46050 105054 = true := by decide +kernel
theorem part1334356 : scan (.fork 59 deck) 1 7 4 f1334356 5 56050 105055 = true := by decide +kernel
theorem part1334361 : scan (.fork 59 deck) 1 7 4 f1334361 5 106050 105060 = true := by decide +kernel
theorem part70229 : scan (.fork 59 deck) 1 7 5 f70229 4 6050 10505 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1334351
  · apply takeCell
    · decide +kernel
    · exact part1334352
  · apply takeCell
    · decide +kernel
    · exact part1334353
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1334355
  · apply takeCell
    · decide +kernel
    · exact part1334356
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1334361
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70230 : scan (.fork 59 deck) 1 7 5 f70230 4 7050 10506 = true := by decide +kernel
theorem part70231 : scan (.fork 59 deck) 1 7 5 f70231 4 8050 10507 = true := by decide +kernel
theorem part70232 : scan (.fork 59 deck) 1 7 5 f70232 4 9050 10508 = true := by decide +kernel
theorem part70233 : scan (.fork 59 deck) 1 7 5 f70233 4 10050 10509 = true := by decide +kernel
theorem part70234 : scan (.fork 59 deck) 1 7 5 f70234 4 11050 10510 = true := by decide +kernel
theorem part70235 : scan (.fork 59 deck) 1 7 5 f70235 4 12050 10511 = true := by decide +kernel
theorem part70236 : scan (.fork 59 deck) 1 7 5 f70236 4 13050 10512 = true := by decide +kernel
theorem part70237 : scan (.fork 59 deck) 1 7 5 f70237 4 14050 10513 = true := by decide +kernel
theorem part70238 : scan (.fork 59 deck) 1 7 5 f70238 4 15050 10514 = true := by decide +kernel
theorem part70239 : scan (.fork 59 deck) 1 7 5 f70239 4 16050 10515 = true := by decide +kernel
theorem part3696 : scan (.fork 59 deck) 1 7 6 f3696 3 1050 1050 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70228
  · apply takeCell
    · decide +kernel
    · exact part70229
  · apply takeCell
    · decide +kernel
    · exact part70230
  · apply takeCell
    · decide +kernel
    · exact part70231
  · apply takeCell
    · decide +kernel
    · exact part70232
  · apply takeCell
    · decide +kernel
    · exact part70233
  · apply takeCell
    · decide +kernel
    · exact part70234
  · apply takeCell
    · decide +kernel
    · exact part70235
  · apply takeCell
    · decide +kernel
    · exact part70236
  · apply takeCell
    · decide +kernel
    · exact part70237
  · apply takeCell
    · decide +kernel
    · exact part70238
  · apply takeCell
    · decide +kernel
    · exact part70239
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70249 : scan (.fork 59 deck) 1 7 5 f70249 4 7150 10516 = true := by decide +kernel
theorem part70250 : scan (.fork 59 deck) 1 7 5 f70250 4 8150 10517 = true := by decide +kernel
theorem part70251 : scan (.fork 59 deck) 1 7 5 f70251 4 9150 10518 = true := by decide +kernel
theorem part70252 : scan (.fork 59 deck) 1 7 5 f70252 4 10150 10519 = true := by decide +kernel
theorem part70254 : scan (.fork 59 deck) 1 7 5 f70254 4 12150 10521 = true := by decide +kernel
theorem part1334852 : scan (.fork 59 deck) 1 7 4 f1334852 5 83150 105227 = true := by decide +kernel
theorem part1334853 : scan (.fork 59 deck) 1 7 4 f1334853 5 93150 105228 = true := by decide +kernel
theorem part1334856 : scan (.fork 59 deck) 1 7 4 f1334856 5 123150 105231 = true := by decide +kernel
theorem part1334857 : scan (.fork 59 deck) 1 7 4 f1334857 5 133150 105232 = true := by decide +kernel
theorem part70255 : scan (.fork 59 deck) 1 7 5 f70255 4 13150 10522 = true := by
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
    · exact part1334852
  · apply takeCell
    · decide +kernel
    · exact part1334853
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1334856
  · apply takeCell
    · decide +kernel
    · exact part1334857
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70256 : scan (.fork 59 deck) 1 7 5 f70256 4 14150 10523 = true := by decide +kernel
theorem part70257 : scan (.fork 59 deck) 1 7 5 f70257 4 15150 10524 = true := by decide +kernel
theorem part70259 : scan (.fork 59 deck) 1 7 5 f70259 4 17150 10526 = true := by decide +kernel
theorem part70260 : scan (.fork 59 deck) 1 7 5 f70260 4 18150 10527 = true := by decide +kernel
theorem part3697 : scan (.fork 59 deck) 1 7 6 f3697 3 1150 1051 = true := by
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
    · exact part70249
  · apply takeCell
    · decide +kernel
    · exact part70250
  · apply takeCell
    · decide +kernel
    · exact part70251
  · apply takeCell
    · decide +kernel
    · exact part70252
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70254
  · apply takeCell
    · decide +kernel
    · exact part70255
  · apply takeCell
    · decide +kernel
    · exact part70256
  · apply takeCell
    · decide +kernel
    · exact part70257
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70259
  · apply takeCell
    · decide +kernel
    · exact part70260
  · decide +kernel

theorem part70268 : scan (.fork 59 deck) 1 7 5 f70268 4 7250 10526 = true := by decide +kernel
theorem part70269 : scan (.fork 59 deck) 1 7 5 f70269 4 8250 10527 = true := by decide +kernel
theorem part70270 : scan (.fork 59 deck) 1 7 5 f70270 4 9250 10528 = true := by decide +kernel
theorem part70271 : scan (.fork 59 deck) 1 7 5 f70271 4 10250 10529 = true := by decide +kernel
theorem part70272 : scan (.fork 59 deck) 1 7 5 f70272 4 11250 10530 = true := by decide +kernel
theorem part70273 : scan (.fork 59 deck) 1 7 5 f70273 4 12250 10531 = true := by decide +kernel
theorem part70274 : scan (.fork 59 deck) 1 7 5 f70274 4 13250 10532 = true := by decide +kernel
theorem part70275 : scan (.fork 59 deck) 1 7 5 f70275 4 14250 10533 = true := by decide +kernel
theorem part70276 : scan (.fork 59 deck) 1 7 5 f70276 4 15250 10534 = true := by decide +kernel
theorem part70277 : scan (.fork 59 deck) 1 7 5 f70277 4 16250 10535 = true := by decide +kernel
theorem part70279 : scan (.fork 59 deck) 1 7 5 f70279 4 18250 10537 = true := by decide +kernel
theorem part70280 : scan (.fork 59 deck) 1 7 5 f70280 4 19250 10538 = true := by decide +kernel
theorem part3698 : scan (.fork 59 deck) 1 7 6 f3698 3 1250 1052 = true := by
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
    · exact part70268
  · apply takeCell
    · decide +kernel
    · exact part70269
  · apply takeCell
    · decide +kernel
    · exact part70270
  · apply takeCell
    · decide +kernel
    · exact part70271
  · apply takeCell
    · decide +kernel
    · exact part70272
  · apply takeCell
    · decide +kernel
    · exact part70273
  · apply takeCell
    · decide +kernel
    · exact part70274
  · apply takeCell
    · decide +kernel
    · exact part70275
  · apply takeCell
    · decide +kernel
    · exact part70276
  · apply takeCell
    · decide +kernel
    · exact part70277
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70279
  · apply takeCell
    · decide +kernel
    · exact part70280

theorem part70281 : scan (.fork 59 deck) 1 7 5 f70281 4 1350 10530 = true := by decide +kernel
theorem part70282 : scan (.fork 59 deck) 1 7 5 f70282 4 2350 10531 = true := by decide +kernel
theorem part70283 : scan (.fork 59 deck) 1 7 5 f70283 4 3350 10532 = true := by decide +kernel
theorem part70284 : scan (.fork 59 deck) 1 7 5 f70284 4 4350 10533 = true := by decide +kernel
theorem part70287 : scan (.fork 59 deck) 1 7 5 f70287 4 7350 10536 = true := by decide +kernel
theorem part70290 : scan (.fork 59 deck) 1 7 5 f70290 4 10350 10539 = true := by decide +kernel
theorem part70291 : scan (.fork 59 deck) 1 7 5 f70291 4 11350 10540 = true := by decide +kernel
theorem part70292 : scan (.fork 59 deck) 1 7 5 f70292 4 12350 10541 = true := by decide +kernel
theorem part70293 : scan (.fork 59 deck) 1 7 5 f70293 4 13350 10542 = true := by decide +kernel
theorem part70294 : scan (.fork 59 deck) 1 7 5 f70294 4 14350 10543 = true := by decide +kernel
theorem part70296 : scan (.fork 59 deck) 1 7 5 f70296 4 16350 10545 = true := by decide +kernel
theorem part3699 : scan (.fork 59 deck) 1 7 6 f3699 3 1350 1053 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70281
  · apply takeCell
    · decide +kernel
    · exact part70282
  · apply takeCell
    · decide +kernel
    · exact part70283
  · apply takeCell
    · decide +kernel
    · exact part70284
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70287
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70290
  · apply takeCell
    · decide +kernel
    · exact part70291
  · apply takeCell
    · decide +kernel
    · exact part70292
  · apply takeCell
    · decide +kernel
    · exact part70293
  · apply takeCell
    · decide +kernel
    · exact part70294
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70296
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70300 : scan (.fork 59 deck) 1 7 5 f70300 4 1450 10540 = true := by decide +kernel
theorem part70305 : scan (.fork 59 deck) 1 7 5 f70305 4 6450 10545 = true := by decide +kernel
theorem part70306 : scan (.fork 59 deck) 1 7 5 f70306 4 7450 10546 = true := by decide +kernel
theorem part70308 : scan (.fork 59 deck) 1 7 5 f70308 4 9450 10548 = true := by decide +kernel
theorem part70309 : scan (.fork 59 deck) 1 7 5 f70309 4 10450 10549 = true := by decide +kernel
theorem part70310 : scan (.fork 59 deck) 1 7 5 f70310 4 11450 10550 = true := by decide +kernel
theorem part70313 : scan (.fork 59 deck) 1 7 5 f70313 4 14450 10553 = true := by decide +kernel
theorem part70314 : scan (.fork 59 deck) 1 7 5 f70314 4 15450 10554 = true := by decide +kernel
theorem part70315 : scan (.fork 59 deck) 1 7 5 f70315 4 16450 10555 = true := by decide +kernel
theorem part70316 : scan (.fork 59 deck) 1 7 5 f70316 4 17450 10556 = true := by decide +kernel
theorem part70317 : scan (.fork 59 deck) 1 7 5 f70317 4 18450 10557 = true := by decide +kernel
theorem part70318 : scan (.fork 59 deck) 1 7 5 f70318 4 19450 10558 = true := by decide +kernel
theorem part3700 : scan (.fork 59 deck) 1 7 6 f3700 3 1450 1054 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70300
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70305
  · apply takeCell
    · decide +kernel
    · exact part70306
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70308
  · apply takeCell
    · decide +kernel
    · exact part70309
  · apply takeCell
    · decide +kernel
    · exact part70310
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70313
  · apply takeCell
    · decide +kernel
    · exact part70314
  · apply takeCell
    · decide +kernel
    · exact part70315
  · apply takeCell
    · decide +kernel
    · exact part70316
  · apply takeCell
    · decide +kernel
    · exact part70317
  · apply takeCell
    · decide +kernel
    · exact part70318

theorem part70321 : scan (.fork 59 deck) 1 7 5 f70321 4 3550 10552 = true := by decide +kernel
theorem part70322 : scan (.fork 59 deck) 1 7 5 f70322 4 4550 10553 = true := by decide +kernel
theorem part70323 : scan (.fork 59 deck) 1 7 5 f70323 4 5550 10554 = true := by decide +kernel
theorem part70324 : scan (.fork 59 deck) 1 7 5 f70324 4 6550 10555 = true := by decide +kernel
theorem part70325 : scan (.fork 59 deck) 1 7 5 f70325 4 7550 10556 = true := by decide +kernel
theorem part70328 : scan (.fork 59 deck) 1 7 5 f70328 4 10550 10559 = true := by decide +kernel
theorem part70329 : scan (.fork 59 deck) 1 7 5 f70329 4 11550 10560 = true := by decide +kernel
theorem part70330 : scan (.fork 59 deck) 1 7 5 f70330 4 12550 10561 = true := by decide +kernel
theorem part70331 : scan (.fork 59 deck) 1 7 5 f70331 4 13550 10562 = true := by decide +kernel
theorem part70332 : scan (.fork 59 deck) 1 7 5 f70332 4 14550 10563 = true := by decide +kernel
theorem part3701 : scan (.fork 59 deck) 1 7 6 f3701 3 1550 1055 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70321
  · apply takeCell
    · decide +kernel
    · exact part70322
  · apply takeCell
    · decide +kernel
    · exact part70323
  · apply takeCell
    · decide +kernel
    · exact part70324
  · apply takeCell
    · decide +kernel
    · exact part70325
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70328
  · apply takeCell
    · decide +kernel
    · exact part70329
  · apply takeCell
    · decide +kernel
    · exact part70330
  · apply takeCell
    · decide +kernel
    · exact part70331
  · apply takeCell
    · decide +kernel
    · exact part70332
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70338 : scan (.fork 59 deck) 1 7 5 f70338 4 1650 10560 = true := by decide +kernel
theorem part70339 : scan (.fork 59 deck) 1 7 5 f70339 4 2650 10561 = true := by decide +kernel
theorem part70340 : scan (.fork 59 deck) 1 7 5 f70340 4 3650 10562 = true := by decide +kernel
theorem part70342 : scan (.fork 59 deck) 1 7 5 f70342 4 5650 10564 = true := by decide +kernel
theorem part70344 : scan (.fork 59 deck) 1 7 5 f70344 4 7650 10566 = true := by decide +kernel
theorem part70345 : scan (.fork 59 deck) 1 7 5 f70345 4 8650 10567 = true := by decide +kernel
theorem part70346 : scan (.fork 59 deck) 1 7 5 f70346 4 9650 10568 = true := by decide +kernel
theorem part70347 : scan (.fork 59 deck) 1 7 5 f70347 4 10650 10569 = true := by decide +kernel
theorem part70348 : scan (.fork 59 deck) 1 7 5 f70348 4 11650 10570 = true := by decide +kernel
theorem part70349 : scan (.fork 59 deck) 1 7 5 f70349 4 12650 10571 = true := by decide +kernel
theorem part70354 : scan (.fork 59 deck) 1 7 5 f70354 4 17650 10576 = true := by decide +kernel
theorem part70355 : scan (.fork 59 deck) 1 7 5 f70355 4 18650 10577 = true := by decide +kernel
theorem part70356 : scan (.fork 59 deck) 1 7 5 f70356 4 19650 10578 = true := by decide +kernel
theorem part3702 : scan (.fork 59 deck) 1 7 6 f3702 3 1650 1056 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70338
  · apply takeCell
    · decide +kernel
    · exact part70339
  · apply takeCell
    · decide +kernel
    · exact part70340
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70342
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70344
  · apply takeCell
    · decide +kernel
    · exact part70345
  · apply takeCell
    · decide +kernel
    · exact part70346
  · apply takeCell
    · decide +kernel
    · exact part70347
  · apply takeCell
    · decide +kernel
    · exact part70348
  · apply takeCell
    · decide +kernel
    · exact part70349
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70354
  · apply takeCell
    · decide +kernel
    · exact part70355
  · apply takeCell
    · decide +kernel
    · exact part70356

theorem part70357 : scan (.fork 59 deck) 1 7 5 f70357 4 1750 10570 = true := by decide +kernel
theorem part70358 : scan (.fork 59 deck) 1 7 5 f70358 4 2750 10571 = true := by decide +kernel
theorem part70359 : scan (.fork 59 deck) 1 7 5 f70359 4 3750 10572 = true := by decide +kernel
theorem part70360 : scan (.fork 59 deck) 1 7 5 f70360 4 4750 10573 = true := by decide +kernel
theorem part70366 : scan (.fork 59 deck) 1 7 5 f70366 4 10750 10579 = true := by decide +kernel
theorem part3703 : scan (.fork 59 deck) 1 7 6 f3703 3 1750 1057 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70357
  · apply takeCell
    · decide +kernel
    · exact part70358
  · apply takeCell
    · decide +kernel
    · exact part70359
  · apply takeCell
    · decide +kernel
    · exact part70360
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70366
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70380 : scan (.fork 59 deck) 1 7 5 f70380 4 5850 10584 = true := by decide +kernel
theorem part70382 : scan (.fork 59 deck) 1 7 5 f70382 4 7850 10586 = true := by decide +kernel
theorem part70383 : scan (.fork 59 deck) 1 7 5 f70383 4 8850 10587 = true := by decide +kernel
theorem part70384 : scan (.fork 59 deck) 1 7 5 f70384 4 9850 10588 = true := by decide +kernel
theorem part70388 : scan (.fork 59 deck) 1 7 5 f70388 4 13850 10592 = true := by decide +kernel
theorem part70389 : scan (.fork 59 deck) 1 7 5 f70389 4 14850 10593 = true := by decide +kernel
theorem part70390 : scan (.fork 59 deck) 1 7 5 f70390 4 15850 10594 = true := by decide +kernel
theorem part70392 : scan (.fork 59 deck) 1 7 5 f70392 4 17850 10596 = true := by decide +kernel
theorem part70394 : scan (.fork 59 deck) 1 7 5 f70394 4 19850 10598 = true := by decide +kernel
theorem part3704 : scan (.fork 59 deck) 1 7 6 f3704 3 1850 1058 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70380
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70382
  · apply takeCell
    · decide +kernel
    · exact part70383
  · apply takeCell
    · decide +kernel
    · exact part70384
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70388
  · apply takeCell
    · decide +kernel
    · exact part70389
  · apply takeCell
    · decide +kernel
    · exact part70390
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70392
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70394

theorem part194 : scan (.fork 59 deck) 1 7 7 f194 2 50 104 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3690
  · apply takeCell
    · decide +kernel
    · exact part3691
  · apply takeCell
    · decide +kernel
    · exact part3692
  · apply takeCell
    · decide +kernel
    · exact part3693
  · apply takeCell
    · decide +kernel
    · exact part3694
  · apply takeCell
    · decide +kernel
    · exact part3695
  · apply takeCell
    · decide +kernel
    · exact part3696
  · apply takeCell
    · decide +kernel
    · exact part3697
  · apply takeCell
    · decide +kernel
    · exact part3698
  · apply takeCell
    · decide +kernel
    · exact part3699
  · apply takeCell
    · decide +kernel
    · exact part3700
  · apply takeCell
    · decide +kernel
    · exact part3701
  · apply takeCell
    · decide +kernel
    · exact part3702
  · apply takeCell
    · decide +kernel
    · exact part3703
  · apply takeCell
    · decide +kernel
    · exact part3704

theorem part3705 : scan (.fork 59 deck) 1 7 6 f3705 3 60 1050 = true := by decide +kernel
theorem part70414 : scan (.fork 59 deck) 1 7 5 f70414 4 160 10510 = true := by decide +kernel
theorem part70421 : scan (.fork 59 deck) 1 7 5 f70421 4 7160 10517 = true := by decide +kernel
theorem part70422 : scan (.fork 59 deck) 1 7 5 f70422 4 8160 10518 = true := by decide +kernel
theorem part70424 : scan (.fork 59 deck) 1 7 5 f70424 4 10160 10520 = true := by decide +kernel
theorem part70425 : scan (.fork 59 deck) 1 7 5 f70425 4 11160 10521 = true := by decide +kernel
theorem part70426 : scan (.fork 59 deck) 1 7 5 f70426 4 12160 10522 = true := by decide +kernel
theorem part70427 : scan (.fork 59 deck) 1 7 5 f70427 4 13160 10523 = true := by decide +kernel
theorem part70429 : scan (.fork 59 deck) 1 7 5 f70429 4 15160 10525 = true := by decide +kernel
theorem part3706 : scan (.fork 59 deck) 1 7 6 f3706 3 160 1051 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70414
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70421
  · apply takeCell
    · decide +kernel
    · exact part70422
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70424
  · apply takeCell
    · decide +kernel
    · exact part70425
  · apply takeCell
    · decide +kernel
    · exact part70426
  · apply takeCell
    · decide +kernel
    · exact part70427
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70429
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70434 : scan (.fork 59 deck) 1 7 5 f70434 4 1260 10521 = true := by decide +kernel
theorem part70438 : scan (.fork 59 deck) 1 7 5 f70438 4 5260 10525 = true := by decide +kernel
theorem part70439 : scan (.fork 59 deck) 1 7 5 f70439 4 6260 10526 = true := by decide +kernel
theorem part1338360 : scan (.fork 59 deck) 1 7 4 f1338360 5 7260 105270 = true := by decide +kernel
theorem part1338366 : scan (.fork 59 deck) 1 7 4 f1338366 5 67260 105276 = true := by decide +kernel
theorem part1338367 : scan (.fork 59 deck) 1 7 4 f1338367 5 77260 105277 = true := by decide +kernel
theorem part1338374 : scan (.fork 59 deck) 1 7 4 f1338374 5 147260 105284 = true := by decide +kernel
theorem part1338375 : scan (.fork 59 deck) 1 7 4 f1338375 5 157260 105285 = true := by decide +kernel
theorem part1338376 : scan (.fork 59 deck) 1 7 4 f1338376 5 167260 105286 = true := by decide +kernel
theorem part70440 : scan (.fork 59 deck) 1 7 5 f70440 4 7260 10527 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1338360
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1338366
  · apply takeCell
    · decide +kernel
    · exact part1338367
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1338374
  · apply takeCell
    · decide +kernel
    · exact part1338375
  · apply takeCell
    · decide +kernel
    · exact part1338376
  · decide +kernel
  · decide +kernel

theorem part70442 : scan (.fork 59 deck) 1 7 5 f70442 4 9260 10529 = true := by decide +kernel
theorem part70443 : scan (.fork 59 deck) 1 7 5 f70443 4 10260 10530 = true := by decide +kernel
theorem part70447 : scan (.fork 59 deck) 1 7 5 f70447 4 14260 10534 = true := by decide +kernel
theorem part70448 : scan (.fork 59 deck) 1 7 5 f70448 4 15260 10535 = true := by decide +kernel
theorem part70449 : scan (.fork 59 deck) 1 7 5 f70449 4 16260 10536 = true := by decide +kernel
theorem part70450 : scan (.fork 59 deck) 1 7 5 f70450 4 17260 10537 = true := by decide +kernel
theorem part70451 : scan (.fork 59 deck) 1 7 5 f70451 4 18260 10538 = true := by decide +kernel
theorem part3707 : scan (.fork 59 deck) 1 7 6 f3707 3 260 1052 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70434
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70438
  · apply takeCell
    · decide +kernel
    · exact part70439
  · apply takeCell
    · decide +kernel
    · exact part70440
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70442
  · apply takeCell
    · decide +kernel
    · exact part70443
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70447
  · apply takeCell
    · decide +kernel
    · exact part70448
  · apply takeCell
    · decide +kernel
    · exact part70449
  · apply takeCell
    · decide +kernel
    · exact part70450
  · apply takeCell
    · decide +kernel
    · exact part70451

theorem part70455 : scan (.fork 59 deck) 1 7 5 f70455 4 3360 10533 = true := by decide +kernel
theorem part70456 : scan (.fork 59 deck) 1 7 5 f70456 4 4360 10534 = true := by decide +kernel
theorem part70457 : scan (.fork 59 deck) 1 7 5 f70457 4 5360 10535 = true := by decide +kernel
theorem part70458 : scan (.fork 59 deck) 1 7 5 f70458 4 6360 10536 = true := by decide +kernel
theorem part70463 : scan (.fork 59 deck) 1 7 5 f70463 4 11360 10541 = true := by decide +kernel
theorem part70464 : scan (.fork 59 deck) 1 7 5 f70464 4 12360 10542 = true := by decide +kernel
theorem part70465 : scan (.fork 59 deck) 1 7 5 f70465 4 13360 10543 = true := by decide +kernel
theorem part70466 : scan (.fork 59 deck) 1 7 5 f70466 4 14360 10544 = true := by decide +kernel
theorem part70467 : scan (.fork 59 deck) 1 7 5 f70467 4 15360 10545 = true := by decide +kernel
theorem part3708 : scan (.fork 59 deck) 1 7 6 f3708 3 360 1053 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70455
  · apply takeCell
    · decide +kernel
    · exact part70456
  · apply takeCell
    · decide +kernel
    · exact part70457
  · apply takeCell
    · decide +kernel
    · exact part70458
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70463
  · apply takeCell
    · decide +kernel
    · exact part70464
  · apply takeCell
    · decide +kernel
    · exact part70465
  · apply takeCell
    · decide +kernel
    · exact part70466
  · apply takeCell
    · decide +kernel
    · exact part70467
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70472 : scan (.fork 59 deck) 1 7 5 f70472 4 1460 10541 = true := by decide +kernel
theorem part70473 : scan (.fork 59 deck) 1 7 5 f70473 4 2460 10542 = true := by decide +kernel
theorem part70474 : scan (.fork 59 deck) 1 7 5 f70474 4 3460 10543 = true := by decide +kernel
theorem part70480 : scan (.fork 59 deck) 1 7 5 f70480 4 9460 10549 = true := by decide +kernel
theorem part70481 : scan (.fork 59 deck) 1 7 5 f70481 4 10460 10550 = true := by decide +kernel
theorem part70482 : scan (.fork 59 deck) 1 7 5 f70482 4 11460 10551 = true := by decide +kernel
theorem part70483 : scan (.fork 59 deck) 1 7 5 f70483 4 12460 10552 = true := by decide +kernel
theorem part70485 : scan (.fork 59 deck) 1 7 5 f70485 4 14460 10554 = true := by decide +kernel
theorem part70486 : scan (.fork 59 deck) 1 7 5 f70486 4 15460 10555 = true := by decide +kernel
theorem part70489 : scan (.fork 59 deck) 1 7 5 f70489 4 18460 10558 = true := by decide +kernel
theorem part3709 : scan (.fork 59 deck) 1 7 6 f3709 3 460 1054 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70472
  · apply takeCell
    · decide +kernel
    · exact part70473
  · apply takeCell
    · decide +kernel
    · exact part70474
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70480
  · apply takeCell
    · decide +kernel
    · exact part70481
  · apply takeCell
    · decide +kernel
    · exact part70482
  · apply takeCell
    · decide +kernel
    · exact part70483
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70485
  · apply takeCell
    · decide +kernel
    · exact part70486
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70489

theorem part70490 : scan (.fork 59 deck) 1 7 5 f70490 4 560 10550 = true := by decide +kernel
theorem part70495 : scan (.fork 59 deck) 1 7 5 f70495 4 5560 10555 = true := by decide +kernel
theorem part70498 : scan (.fork 59 deck) 1 7 5 f70498 4 8560 10558 = true := by decide +kernel
theorem part70499 : scan (.fork 59 deck) 1 7 5 f70499 4 9560 10559 = true := by decide +kernel
theorem part70500 : scan (.fork 59 deck) 1 7 5 f70500 4 10560 10560 = true := by decide +kernel
theorem part70503 : scan (.fork 59 deck) 1 7 5 f70503 4 13560 10563 = true := by decide +kernel
theorem part70504 : scan (.fork 59 deck) 1 7 5 f70504 4 14560 10564 = true := by decide +kernel
theorem part70505 : scan (.fork 59 deck) 1 7 5 f70505 4 15560 10565 = true := by decide +kernel
theorem part70506 : scan (.fork 59 deck) 1 7 5 f70506 4 16560 10566 = true := by decide +kernel
theorem part70507 : scan (.fork 59 deck) 1 7 5 f70507 4 17560 10567 = true := by decide +kernel
theorem part70508 : scan (.fork 59 deck) 1 7 5 f70508 4 18560 10568 = true := by decide +kernel
theorem part3710 : scan (.fork 59 deck) 1 7 6 f3710 3 560 1055 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70490
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70495
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70498
  · apply takeCell
    · decide +kernel
    · exact part70499
  · apply takeCell
    · decide +kernel
    · exact part70500
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70503
  · apply takeCell
    · decide +kernel
    · exact part70504
  · apply takeCell
    · decide +kernel
    · exact part70505
  · apply takeCell
    · decide +kernel
    · exact part70506
  · apply takeCell
    · decide +kernel
    · exact part70507
  · apply takeCell
    · decide +kernel
    · exact part70508

theorem part70509 : scan (.fork 59 deck) 1 7 5 f70509 4 660 10560 = true := by decide +kernel
theorem part70510 : scan (.fork 59 deck) 1 7 5 f70510 4 1660 10561 = true := by decide +kernel
theorem part70511 : scan (.fork 59 deck) 1 7 5 f70511 4 2660 10562 = true := by decide +kernel
theorem part70512 : scan (.fork 59 deck) 1 7 5 f70512 4 3660 10563 = true := by decide +kernel
theorem part70513 : scan (.fork 59 deck) 1 7 5 f70513 4 4660 10564 = true := by decide +kernel
theorem part70514 : scan (.fork 59 deck) 1 7 5 f70514 4 5660 10565 = true := by decide +kernel
theorem part70516 : scan (.fork 59 deck) 1 7 5 f70516 4 7660 10567 = true := by decide +kernel
theorem part70517 : scan (.fork 59 deck) 1 7 5 f70517 4 8660 10568 = true := by decide +kernel
theorem part70518 : scan (.fork 59 deck) 1 7 5 f70518 4 9660 10569 = true := by decide +kernel
theorem part70519 : scan (.fork 59 deck) 1 7 5 f70519 4 10660 10570 = true := by decide +kernel
theorem part3711 : scan (.fork 59 deck) 1 7 6 f3711 3 660 1056 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70509
  · apply takeCell
    · decide +kernel
    · exact part70510
  · apply takeCell
    · decide +kernel
    · exact part70511
  · apply takeCell
    · decide +kernel
    · exact part70512
  · apply takeCell
    · decide +kernel
    · exact part70513
  · apply takeCell
    · decide +kernel
    · exact part70514
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70516
  · apply takeCell
    · decide +kernel
    · exact part70517
  · apply takeCell
    · decide +kernel
    · exact part70518
  · apply takeCell
    · decide +kernel
    · exact part70519
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70528 : scan (.fork 59 deck) 1 7 5 f70528 4 760 10570 = true := by decide +kernel
theorem part70529 : scan (.fork 59 deck) 1 7 5 f70529 4 1760 10571 = true := by decide +kernel
theorem part70530 : scan (.fork 59 deck) 1 7 5 f70530 4 2760 10572 = true := by decide +kernel
theorem part70531 : scan (.fork 59 deck) 1 7 5 f70531 4 3760 10573 = true := by decide +kernel
theorem part70532 : scan (.fork 59 deck) 1 7 5 f70532 4 4760 10574 = true := by decide +kernel
theorem part1340130 : scan (.fork 59 deck) 1 7 4 f1340130 5 35760 105753 = true := by decide +kernel
theorem part1340132 : scan (.fork 59 deck) 1 7 4 f1340132 5 55760 105755 = true := by decide +kernel
theorem part1340133 : scan (.fork 59 deck) 1 7 4 f1340133 5 65760 105756 = true := by decide +kernel
theorem part1340134 : scan (.fork 59 deck) 1 7 4 f1340134 5 75760 105757 = true := by decide +kernel
theorem part1340138 : scan (.fork 59 deck) 1 7 4 f1340138 5 115760 105761 = true := by decide +kernel
theorem part1340139 : scan (.fork 59 deck) 1 7 4 f1340139 5 125760 105762 = true := by decide +kernel
theorem part1340140 : scan (.fork 59 deck) 1 7 4 f1340140 5 135760 105763 = true := by decide +kernel
theorem part70533 : scan (.fork 59 deck) 1 7 5 f70533 4 5760 10575 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1340130
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1340132
  · apply takeCell
    · decide +kernel
    · exact part1340133
  · apply takeCell
    · decide +kernel
    · exact part1340134
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1340138
  · apply takeCell
    · decide +kernel
    · exact part1340139
  · apply takeCell
    · decide +kernel
    · exact part1340140
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70534 : scan (.fork 59 deck) 1 7 5 f70534 4 6760 10576 = true := by decide +kernel
theorem part70535 : scan (.fork 59 deck) 1 7 5 f70535 4 7760 10577 = true := by decide +kernel
theorem part70536 : scan (.fork 59 deck) 1 7 5 f70536 4 8760 10578 = true := by decide +kernel
theorem part70537 : scan (.fork 59 deck) 1 7 5 f70537 4 9760 10579 = true := by decide +kernel
theorem part70538 : scan (.fork 59 deck) 1 7 5 f70538 4 10760 10580 = true := by decide +kernel
theorem part3712 : scan (.fork 59 deck) 1 7 6 f3712 3 760 1057 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70528
  · apply takeCell
    · decide +kernel
    · exact part70529
  · apply takeCell
    · decide +kernel
    · exact part70530
  · apply takeCell
    · decide +kernel
    · exact part70531
  · apply takeCell
    · decide +kernel
    · exact part70532
  · apply takeCell
    · decide +kernel
    · exact part70533
  · apply takeCell
    · decide +kernel
    · exact part70534
  · apply takeCell
    · decide +kernel
    · exact part70535
  · apply takeCell
    · decide +kernel
    · exact part70536
  · apply takeCell
    · decide +kernel
    · exact part70537
  · apply takeCell
    · decide +kernel
    · exact part70538
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70550 : scan (.fork 59 deck) 1 7 5 f70550 4 3860 10583 = true := by decide +kernel
theorem part70551 : scan (.fork 59 deck) 1 7 5 f70551 4 4860 10584 = true := by decide +kernel
theorem part70552 : scan (.fork 59 deck) 1 7 5 f70552 4 5860 10585 = true := by decide +kernel
theorem part70553 : scan (.fork 59 deck) 1 7 5 f70553 4 6860 10586 = true := by decide +kernel
theorem part70554 : scan (.fork 59 deck) 1 7 5 f70554 4 7860 10587 = true := by decide +kernel
theorem part3713 : scan (.fork 59 deck) 1 7 6 f3713 3 860 1058 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70550
  · apply takeCell
    · decide +kernel
    · exact part70551
  · apply takeCell
    · decide +kernel
    · exact part70552
  · apply takeCell
    · decide +kernel
    · exact part70553
  · apply takeCell
    · decide +kernel
    · exact part70554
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

theorem part70567 : scan (.fork 59 deck) 1 7 5 f70567 4 1960 10591 = true := by decide +kernel
theorem part70570 : scan (.fork 59 deck) 1 7 5 f70570 4 4960 10594 = true := by decide +kernel
theorem part70571 : scan (.fork 59 deck) 1 7 5 f70571 4 5960 10595 = true := by decide +kernel
theorem part70572 : scan (.fork 59 deck) 1 7 5 f70572 4 6960 10596 = true := by decide +kernel
theorem part70573 : scan (.fork 59 deck) 1 7 5 f70573 4 7960 10597 = true := by decide +kernel
theorem part70574 : scan (.fork 59 deck) 1 7 5 f70574 4 8960 10598 = true := by decide +kernel
theorem part70575 : scan (.fork 59 deck) 1 7 5 f70575 4 9960 10599 = true := by decide +kernel
theorem part70576 : scan (.fork 59 deck) 1 7 5 f70576 4 10960 10600 = true := by decide +kernel
theorem part70577 : scan (.fork 59 deck) 1 7 5 f70577 4 11960 10601 = true := by decide +kernel
theorem part70578 : scan (.fork 59 deck) 1 7 5 f70578 4 12960 10602 = true := by decide +kernel
theorem part70579 : scan (.fork 59 deck) 1 7 5 f70579 4 13960 10603 = true := by decide +kernel
theorem part70582 : scan (.fork 59 deck) 1 7 5 f70582 4 16960 10606 = true := by decide +kernel
theorem part70583 : scan (.fork 59 deck) 1 7 5 f70583 4 17960 10607 = true := by decide +kernel
theorem part3714 : scan (.fork 59 deck) 1 7 6 f3714 3 960 1059 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70567
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70570
  · apply takeCell
    · decide +kernel
    · exact part70571
  · apply takeCell
    · decide +kernel
    · exact part70572
  · apply takeCell
    · decide +kernel
    · exact part70573
  · apply takeCell
    · decide +kernel
    · exact part70574
  · apply takeCell
    · decide +kernel
    · exact part70575
  · apply takeCell
    · decide +kernel
    · exact part70576
  · apply takeCell
    · decide +kernel
    · exact part70577
  · apply takeCell
    · decide +kernel
    · exact part70578
  · apply takeCell
    · decide +kernel
    · exact part70579
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70582
  · apply takeCell
    · decide +kernel
    · exact part70583
  · decide +kernel

theorem part70590 : scan (.fork 59 deck) 1 7 5 f70590 4 6060 10605 = true := by decide +kernel
theorem part70591 : scan (.fork 59 deck) 1 7 5 f70591 4 7060 10606 = true := by decide +kernel
theorem part70593 : scan (.fork 59 deck) 1 7 5 f70593 4 9060 10608 = true := by decide +kernel
theorem part70594 : scan (.fork 59 deck) 1 7 5 f70594 4 10060 10609 = true := by decide +kernel
theorem part70595 : scan (.fork 59 deck) 1 7 5 f70595 4 11060 10610 = true := by decide +kernel
theorem part70596 : scan (.fork 59 deck) 1 7 5 f70596 4 12060 10611 = true := by decide +kernel
theorem part70597 : scan (.fork 59 deck) 1 7 5 f70597 4 13060 10612 = true := by decide +kernel
theorem part3715 : scan (.fork 59 deck) 1 7 6 f3715 3 1060 1060 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70590
  · apply takeCell
    · decide +kernel
    · exact part70591
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70593
  · apply takeCell
    · decide +kernel
    · exact part70594
  · apply takeCell
    · decide +kernel
    · exact part70595
  · apply takeCell
    · decide +kernel
    · exact part70596
  · apply takeCell
    · decide +kernel
    · exact part70597
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70607 : scan (.fork 59 deck) 1 7 5 f70607 4 4160 10613 = true := by decide +kernel
theorem part70608 : scan (.fork 59 deck) 1 7 5 f70608 4 5160 10614 = true := by decide +kernel
theorem part70609 : scan (.fork 59 deck) 1 7 5 f70609 4 6160 10615 = true := by decide +kernel
theorem part70610 : scan (.fork 59 deck) 1 7 5 f70610 4 7160 10616 = true := by decide +kernel
theorem part70611 : scan (.fork 59 deck) 1 7 5 f70611 4 8160 10617 = true := by decide +kernel
theorem part70613 : scan (.fork 59 deck) 1 7 5 f70613 4 10160 10619 = true := by decide +kernel
theorem part70614 : scan (.fork 59 deck) 1 7 5 f70614 4 11160 10620 = true := by decide +kernel
theorem part70615 : scan (.fork 59 deck) 1 7 5 f70615 4 12160 10621 = true := by decide +kernel
theorem part70616 : scan (.fork 59 deck) 1 7 5 f70616 4 13160 10622 = true := by decide +kernel
theorem part70617 : scan (.fork 59 deck) 1 7 5 f70617 4 14160 10623 = true := by decide +kernel
theorem part70618 : scan (.fork 59 deck) 1 7 5 f70618 4 15160 10624 = true := by decide +kernel
theorem part70619 : scan (.fork 59 deck) 1 7 5 f70619 4 16160 10625 = true := by decide +kernel
theorem part3716 : scan (.fork 59 deck) 1 7 6 f3716 3 1160 1061 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70607
  · apply takeCell
    · decide +kernel
    · exact part70608
  · apply takeCell
    · decide +kernel
    · exact part70609
  · apply takeCell
    · decide +kernel
    · exact part70610
  · apply takeCell
    · decide +kernel
    · exact part70611
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70613
  · apply takeCell
    · decide +kernel
    · exact part70614
  · apply takeCell
    · decide +kernel
    · exact part70615
  · apply takeCell
    · decide +kernel
    · exact part70616
  · apply takeCell
    · decide +kernel
    · exact part70617
  · apply takeCell
    · decide +kernel
    · exact part70618
  · apply takeCell
    · decide +kernel
    · exact part70619
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70624 : scan (.fork 59 deck) 1 7 5 f70624 4 2260 10621 = true := by decide +kernel
theorem part70625 : scan (.fork 59 deck) 1 7 5 f70625 4 3260 10622 = true := by decide +kernel
theorem part70626 : scan (.fork 59 deck) 1 7 5 f70626 4 4260 10623 = true := by decide +kernel
theorem part70628 : scan (.fork 59 deck) 1 7 5 f70628 4 6260 10625 = true := by decide +kernel
theorem part70629 : scan (.fork 59 deck) 1 7 5 f70629 4 7260 10626 = true := by decide +kernel
theorem part70630 : scan (.fork 59 deck) 1 7 5 f70630 4 8260 10627 = true := by decide +kernel
theorem part70631 : scan (.fork 59 deck) 1 7 5 f70631 4 9260 10628 = true := by decide +kernel
theorem part70632 : scan (.fork 59 deck) 1 7 5 f70632 4 10260 10629 = true := by decide +kernel
theorem part1342033 : scan (.fork 59 deck) 1 7 4 f1342033 5 71260 106306 = true := by decide +kernel
theorem part1342034 : scan (.fork 59 deck) 1 7 4 f1342034 5 81260 106307 = true := by decide +kernel
theorem part1342035 : scan (.fork 59 deck) 1 7 4 f1342035 5 91260 106308 = true := by decide +kernel
theorem part1342040 : scan (.fork 59 deck) 1 7 4 f1342040 5 141260 106313 = true := by decide +kernel
theorem part1342042 : scan (.fork 59 deck) 1 7 4 f1342042 5 161260 106315 = true := by decide +kernel
theorem part1342043 : scan (.fork 59 deck) 1 7 4 f1342043 5 171260 106316 = true := by decide +kernel
theorem part70633 : scan (.fork 59 deck) 1 7 5 f70633 4 11260 10630 = true := by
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
    · exact part1342033
  · apply takeCell
    · decide +kernel
    · exact part1342034
  · apply takeCell
    · decide +kernel
    · exact part1342035
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1342040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1342042
  · apply takeCell
    · decide +kernel
    · exact part1342043
  · decide +kernel
  · decide +kernel

theorem part70634 : scan (.fork 59 deck) 1 7 5 f70634 4 12260 10631 = true := by decide +kernel
theorem part70635 : scan (.fork 59 deck) 1 7 5 f70635 4 13260 10632 = true := by decide +kernel
theorem part70636 : scan (.fork 59 deck) 1 7 5 f70636 4 14260 10633 = true := by decide +kernel
theorem part70637 : scan (.fork 59 deck) 1 7 5 f70637 4 15260 10634 = true := by decide +kernel
theorem part70638 : scan (.fork 59 deck) 1 7 5 f70638 4 16260 10635 = true := by decide +kernel
theorem part70639 : scan (.fork 59 deck) 1 7 5 f70639 4 17260 10636 = true := by decide +kernel
theorem part3717 : scan (.fork 59 deck) 1 7 6 f3717 3 1260 1062 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70624
  · apply takeCell
    · decide +kernel
    · exact part70625
  · apply takeCell
    · decide +kernel
    · exact part70626
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70628
  · apply takeCell
    · decide +kernel
    · exact part70629
  · apply takeCell
    · decide +kernel
    · exact part70630
  · apply takeCell
    · decide +kernel
    · exact part70631
  · apply takeCell
    · decide +kernel
    · exact part70632
  · apply takeCell
    · decide +kernel
    · exact part70633
  · apply takeCell
    · decide +kernel
    · exact part70634
  · apply takeCell
    · decide +kernel
    · exact part70635
  · apply takeCell
    · decide +kernel
    · exact part70636
  · apply takeCell
    · decide +kernel
    · exact part70637
  · apply takeCell
    · decide +kernel
    · exact part70638
  · apply takeCell
    · decide +kernel
    · exact part70639
  · decide +kernel
  · decide +kernel

theorem part70642 : scan (.fork 59 deck) 1 7 5 f70642 4 1360 10630 = true := by decide +kernel
theorem part70646 : scan (.fork 59 deck) 1 7 5 f70646 4 5360 10634 = true := by decide +kernel
theorem part70647 : scan (.fork 59 deck) 1 7 5 f70647 4 6360 10635 = true := by decide +kernel
theorem part70649 : scan (.fork 59 deck) 1 7 5 f70649 4 8360 10637 = true := by decide +kernel
theorem part70650 : scan (.fork 59 deck) 1 7 5 f70650 4 9360 10638 = true := by decide +kernel
theorem part70651 : scan (.fork 59 deck) 1 7 5 f70651 4 10360 10639 = true := by decide +kernel
theorem part70652 : scan (.fork 59 deck) 1 7 5 f70652 4 11360 10640 = true := by decide +kernel
theorem part70653 : scan (.fork 59 deck) 1 7 5 f70653 4 12360 10641 = true := by decide +kernel
theorem part70654 : scan (.fork 59 deck) 1 7 5 f70654 4 13360 10642 = true := by decide +kernel
theorem part70655 : scan (.fork 59 deck) 1 7 5 f70655 4 14360 10643 = true := by decide +kernel
theorem part70656 : scan (.fork 59 deck) 1 7 5 f70656 4 15360 10644 = true := by decide +kernel
theorem part70657 : scan (.fork 59 deck) 1 7 5 f70657 4 16360 10645 = true := by decide +kernel
theorem part70658 : scan (.fork 59 deck) 1 7 5 f70658 4 17360 10646 = true := by decide +kernel
theorem part3718 : scan (.fork 59 deck) 1 7 6 f3718 3 1360 1063 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70642
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70646
  · apply takeCell
    · decide +kernel
    · exact part70647
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70649
  · apply takeCell
    · decide +kernel
    · exact part70650
  · apply takeCell
    · decide +kernel
    · exact part70651
  · apply takeCell
    · decide +kernel
    · exact part70652
  · apply takeCell
    · decide +kernel
    · exact part70653
  · apply takeCell
    · decide +kernel
    · exact part70654
  · apply takeCell
    · decide +kernel
    · exact part70655
  · apply takeCell
    · decide +kernel
    · exact part70656
  · apply takeCell
    · decide +kernel
    · exact part70657
  · apply takeCell
    · decide +kernel
    · exact part70658
  · decide +kernel
  · decide +kernel

theorem part70666 : scan (.fork 59 deck) 1 7 5 f70666 4 6460 10645 = true := by decide +kernel
theorem part70667 : scan (.fork 59 deck) 1 7 5 f70667 4 7460 10646 = true := by decide +kernel
theorem part70670 : scan (.fork 59 deck) 1 7 5 f70670 4 10460 10649 = true := by decide +kernel
theorem part70671 : scan (.fork 59 deck) 1 7 5 f70671 4 11460 10650 = true := by decide +kernel
theorem part70674 : scan (.fork 59 deck) 1 7 5 f70674 4 14460 10653 = true := by decide +kernel
theorem part70676 : scan (.fork 59 deck) 1 7 5 f70676 4 16460 10655 = true := by decide +kernel
theorem part70677 : scan (.fork 59 deck) 1 7 5 f70677 4 17460 10656 = true := by decide +kernel
theorem part70678 : scan (.fork 59 deck) 1 7 5 f70678 4 18460 10657 = true := by decide +kernel
theorem part70679 : scan (.fork 59 deck) 1 7 5 f70679 4 19460 10658 = true := by decide +kernel
theorem part3719 : scan (.fork 59 deck) 1 7 6 f3719 3 1460 1064 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70666
  · apply takeCell
    · decide +kernel
    · exact part70667
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70670
  · apply takeCell
    · decide +kernel
    · exact part70671
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70674
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70676
  · apply takeCell
    · decide +kernel
    · exact part70677
  · apply takeCell
    · decide +kernel
    · exact part70678
  · apply takeCell
    · decide +kernel
    · exact part70679

theorem part70682 : scan (.fork 59 deck) 1 7 5 f70682 4 3560 10652 = true := by decide +kernel
theorem part70683 : scan (.fork 59 deck) 1 7 5 f70683 4 4560 10653 = true := by decide +kernel
theorem part70684 : scan (.fork 59 deck) 1 7 5 f70684 4 5560 10654 = true := by decide +kernel
theorem part70685 : scan (.fork 59 deck) 1 7 5 f70685 4 6560 10655 = true := by decide +kernel
theorem part70690 : scan (.fork 59 deck) 1 7 5 f70690 4 11560 10660 = true := by decide +kernel
theorem part70691 : scan (.fork 59 deck) 1 7 5 f70691 4 12560 10661 = true := by decide +kernel
theorem part70692 : scan (.fork 59 deck) 1 7 5 f70692 4 13560 10662 = true := by decide +kernel
theorem part70697 : scan (.fork 59 deck) 1 7 5 f70697 4 18560 10667 = true := by decide +kernel
theorem part70698 : scan (.fork 59 deck) 1 7 5 f70698 4 19560 10668 = true := by decide +kernel
theorem part3720 : scan (.fork 59 deck) 1 7 6 f3720 3 1560 1065 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70682
  · apply takeCell
    · decide +kernel
    · exact part70683
  · apply takeCell
    · decide +kernel
    · exact part70684
  · apply takeCell
    · decide +kernel
    · exact part70685
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70690
  · apply takeCell
    · decide +kernel
    · exact part70691
  · apply takeCell
    · decide +kernel
    · exact part70692
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70697
  · apply takeCell
    · decide +kernel
    · exact part70698

theorem part3721 : scan (.fork 59 deck) 1 7 6 f3721 3 1660 1066 = true := by decide +kernel
theorem part195 : scan (.fork 59 deck) 1 7 7 f195 2 60 105 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3705
  · apply takeCell
    · decide +kernel
    · exact part3706
  · apply takeCell
    · decide +kernel
    · exact part3707
  · apply takeCell
    · decide +kernel
    · exact part3708
  · apply takeCell
    · decide +kernel
    · exact part3709
  · apply takeCell
    · decide +kernel
    · exact part3710
  · apply takeCell
    · decide +kernel
    · exact part3711
  · apply takeCell
    · decide +kernel
    · exact part3712
  · apply takeCell
    · decide +kernel
    · exact part3713
  · apply takeCell
    · decide +kernel
    · exact part3714
  · apply takeCell
    · decide +kernel
    · exact part3715
  · apply takeCell
    · decide +kernel
    · exact part3716
  · apply takeCell
    · decide +kernel
    · exact part3717
  · apply takeCell
    · decide +kernel
    · exact part3718
  · apply takeCell
    · decide +kernel
    · exact part3719
  · apply takeCell
    · decide +kernel
    · exact part3720
  · apply takeCell
    · decide +kernel
    · exact part3721
  · decide +kernel
  · decide +kernel

theorem part70756 : scan (.fork 59 deck) 1 7 5 f70756 4 70 10600 = true := by decide +kernel
theorem part70757 : scan (.fork 59 deck) 1 7 5 f70757 4 1070 10601 = true := by decide +kernel
theorem part70758 : scan (.fork 59 deck) 1 7 5 f70758 4 2070 10602 = true := by decide +kernel
theorem part70759 : scan (.fork 59 deck) 1 7 5 f70759 4 3070 10603 = true := by decide +kernel
theorem part70760 : scan (.fork 59 deck) 1 7 5 f70760 4 4070 10604 = true := by decide +kernel
theorem part3724 : scan (.fork 59 deck) 1 7 6 f3724 3 70 1060 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70756
  · apply takeCell
    · decide +kernel
    · exact part70757
  · apply takeCell
    · decide +kernel
    · exact part70758
  · apply takeCell
    · decide +kernel
    · exact part70759
  · apply takeCell
    · decide +kernel
    · exact part70760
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

theorem part3730 : scan (.fork 59 deck) 1 7 6 f3730 3 670 1066 = true := by decide +kernel
theorem part3731 : scan (.fork 59 deck) 1 7 6 f3731 3 770 1067 = true := by decide +kernel
theorem part3732 : scan (.fork 59 deck) 1 7 6 f3732 3 870 1068 = true := by decide +kernel
theorem part3733 : scan (.fork 59 deck) 1 7 6 f3733 3 970 1069 = true := by decide +kernel
theorem part70948 : scan (.fork 59 deck) 1 7 5 f70948 4 3070 10702 = true := by decide +kernel
theorem part70949 : scan (.fork 59 deck) 1 7 5 f70949 4 4070 10703 = true := by decide +kernel
theorem part70950 : scan (.fork 59 deck) 1 7 5 f70950 4 5070 10704 = true := by decide +kernel
theorem part70951 : scan (.fork 59 deck) 1 7 5 f70951 4 6070 10705 = true := by decide +kernel
theorem part70952 : scan (.fork 59 deck) 1 7 5 f70952 4 7070 10706 = true := by decide +kernel
theorem part70954 : scan (.fork 59 deck) 1 7 5 f70954 4 9070 10708 = true := by decide +kernel
theorem part70955 : scan (.fork 59 deck) 1 7 5 f70955 4 10070 10709 = true := by decide +kernel
theorem part70956 : scan (.fork 59 deck) 1 7 5 f70956 4 11070 10710 = true := by decide +kernel
theorem part70957 : scan (.fork 59 deck) 1 7 5 f70957 4 12070 10711 = true := by decide +kernel
theorem part70958 : scan (.fork 59 deck) 1 7 5 f70958 4 13070 10712 = true := by decide +kernel
theorem part3734 : scan (.fork 59 deck) 1 7 6 f3734 3 1070 1070 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70948
  · apply takeCell
    · decide +kernel
    · exact part70949
  · apply takeCell
    · decide +kernel
    · exact part70950
  · apply takeCell
    · decide +kernel
    · exact part70951
  · apply takeCell
    · decide +kernel
    · exact part70952
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70954
  · apply takeCell
    · decide +kernel
    · exact part70955
  · apply takeCell
    · decide +kernel
    · exact part70956
  · apply takeCell
    · decide +kernel
    · exact part70957
  · apply takeCell
    · decide +kernel
    · exact part70958
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70968 : scan (.fork 59 deck) 1 7 5 f70968 4 4170 10713 = true := by decide +kernel
theorem part70970 : scan (.fork 59 deck) 1 7 5 f70970 4 6170 10715 = true := by decide +kernel
theorem part70971 : scan (.fork 59 deck) 1 7 5 f70971 4 7170 10716 = true := by decide +kernel
theorem part70972 : scan (.fork 59 deck) 1 7 5 f70972 4 8170 10717 = true := by decide +kernel
theorem part70973 : scan (.fork 59 deck) 1 7 5 f70973 4 9170 10718 = true := by decide +kernel
theorem part70974 : scan (.fork 59 deck) 1 7 5 f70974 4 10170 10719 = true := by decide +kernel
theorem part70975 : scan (.fork 59 deck) 1 7 5 f70975 4 11170 10720 = true := by decide +kernel
theorem part70976 : scan (.fork 59 deck) 1 7 5 f70976 4 12170 10721 = true := by decide +kernel
theorem part70977 : scan (.fork 59 deck) 1 7 5 f70977 4 13170 10722 = true := by decide +kernel
theorem part70979 : scan (.fork 59 deck) 1 7 5 f70979 4 15170 10724 = true := by decide +kernel
theorem part3735 : scan (.fork 59 deck) 1 7 6 f3735 3 1170 1071 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70968
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70970
  · apply takeCell
    · decide +kernel
    · exact part70971
  · apply takeCell
    · decide +kernel
    · exact part70972
  · apply takeCell
    · decide +kernel
    · exact part70973
  · apply takeCell
    · decide +kernel
    · exact part70974
  · apply takeCell
    · decide +kernel
    · exact part70975
  · apply takeCell
    · decide +kernel
    · exact part70976
  · apply takeCell
    · decide +kernel
    · exact part70977
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70979
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70989 : scan (.fork 59 deck) 1 7 5 f70989 4 6270 10725 = true := by decide +kernel
theorem part70990 : scan (.fork 59 deck) 1 7 5 f70990 4 7270 10726 = true := by decide +kernel
theorem part70991 : scan (.fork 59 deck) 1 7 5 f70991 4 8270 10727 = true := by decide +kernel
theorem part70992 : scan (.fork 59 deck) 1 7 5 f70992 4 9270 10728 = true := by decide +kernel
theorem part70993 : scan (.fork 59 deck) 1 7 5 f70993 4 10270 10729 = true := by decide +kernel
theorem part70994 : scan (.fork 59 deck) 1 7 5 f70994 4 11270 10730 = true := by decide +kernel
theorem part70995 : scan (.fork 59 deck) 1 7 5 f70995 4 12270 10731 = true := by decide +kernel
theorem part70996 : scan (.fork 59 deck) 1 7 5 f70996 4 13270 10732 = true := by decide +kernel
theorem part70997 : scan (.fork 59 deck) 1 7 5 f70997 4 14270 10733 = true := by decide +kernel
theorem part3736 : scan (.fork 59 deck) 1 7 6 f3736 3 1270 1072 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70989
  · apply takeCell
    · decide +kernel
    · exact part70990
  · apply takeCell
    · decide +kernel
    · exact part70991
  · apply takeCell
    · decide +kernel
    · exact part70992
  · apply takeCell
    · decide +kernel
    · exact part70993
  · apply takeCell
    · decide +kernel
    · exact part70994
  · apply takeCell
    · decide +kernel
    · exact part70995
  · apply takeCell
    · decide +kernel
    · exact part70996
  · apply takeCell
    · decide +kernel
    · exact part70997
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71008 : scan (.fork 59 deck) 1 7 5 f71008 4 6370 10735 = true := by decide +kernel
theorem part71011 : scan (.fork 59 deck) 1 7 5 f71011 4 9370 10738 = true := by decide +kernel
theorem part71012 : scan (.fork 59 deck) 1 7 5 f71012 4 10370 10739 = true := by decide +kernel
theorem part71013 : scan (.fork 59 deck) 1 7 5 f71013 4 11370 10740 = true := by decide +kernel
theorem part71014 : scan (.fork 59 deck) 1 7 5 f71014 4 12370 10741 = true := by decide +kernel
theorem part71015 : scan (.fork 59 deck) 1 7 5 f71015 4 13370 10742 = true := by decide +kernel
theorem part71016 : scan (.fork 59 deck) 1 7 5 f71016 4 14370 10743 = true := by decide +kernel
theorem part71017 : scan (.fork 59 deck) 1 7 5 f71017 4 15370 10744 = true := by decide +kernel
theorem part3737 : scan (.fork 59 deck) 1 7 6 f3737 3 1370 1073 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71008
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71011
  · apply takeCell
    · decide +kernel
    · exact part71012
  · apply takeCell
    · decide +kernel
    · exact part71013
  · apply takeCell
    · decide +kernel
    · exact part71014
  · apply takeCell
    · decide +kernel
    · exact part71015
  · apply takeCell
    · decide +kernel
    · exact part71016
  · apply takeCell
    · decide +kernel
    · exact part71017
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71028 : scan (.fork 59 deck) 1 7 5 f71028 4 7470 10746 = true := by decide +kernel
theorem part71031 : scan (.fork 59 deck) 1 7 5 f71031 4 10470 10749 = true := by decide +kernel
theorem part71032 : scan (.fork 59 deck) 1 7 5 f71032 4 11470 10750 = true := by decide +kernel
theorem part71033 : scan (.fork 59 deck) 1 7 5 f71033 4 12470 10751 = true := by decide +kernel
theorem part71037 : scan (.fork 59 deck) 1 7 5 f71037 4 16470 10755 = true := by decide +kernel
theorem part3738 : scan (.fork 59 deck) 1 7 6 f3738 3 1470 1074 = true := by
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
    · exact part71028
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71031
  · apply takeCell
    · decide +kernel
    · exact part71032
  · apply takeCell
    · decide +kernel
    · exact part71033
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71037
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71050 : scan (.fork 59 deck) 1 7 5 f71050 4 10570 10759 = true := by decide +kernel
theorem part71051 : scan (.fork 59 deck) 1 7 5 f71051 4 11570 10760 = true := by decide +kernel
theorem part71052 : scan (.fork 59 deck) 1 7 5 f71052 4 12570 10761 = true := by decide +kernel
theorem part71053 : scan (.fork 59 deck) 1 7 5 f71053 4 13570 10762 = true := by decide +kernel
theorem part71057 : scan (.fork 59 deck) 1 7 5 f71057 4 17570 10766 = true := by decide +kernel
theorem part3739 : scan (.fork 59 deck) 1 7 6 f3739 3 1570 1075 = true := by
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
    · exact part71050
  · apply takeCell
    · decide +kernel
    · exact part71051
  · apply takeCell
    · decide +kernel
    · exact part71052
  · apply takeCell
    · decide +kernel
    · exact part71053
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71057
  · decide +kernel
  · decide +kernel

theorem part3740 : scan (.fork 59 deck) 1 7 6 f3740 3 1670 1076 = true := by decide +kernel
theorem part196 : scan (.fork 59 deck) 1 7 7 f196 2 70 106 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3724
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3730
  · apply takeCell
    · decide +kernel
    · exact part3731
  · apply takeCell
    · decide +kernel
    · exact part3732
  · apply takeCell
    · decide +kernel
    · exact part3733
  · apply takeCell
    · decide +kernel
    · exact part3734
  · apply takeCell
    · decide +kernel
    · exact part3735
  · apply takeCell
    · decide +kernel
    · exact part3736
  · apply takeCell
    · decide +kernel
    · exact part3737
  · apply takeCell
    · decide +kernel
    · exact part3738
  · apply takeCell
    · decide +kernel
    · exact part3739
  · apply takeCell
    · decide +kernel
    · exact part3740
  · decide +kernel
  · decide +kernel

theorem part3752 : scan (.fork 59 deck) 1 7 6 f3752 3 980 1079 = true := by decide +kernel
theorem part71310 : scan (.fork 59 deck) 1 7 5 f71310 4 4080 10803 = true := by decide +kernel
theorem part71312 : scan (.fork 59 deck) 1 7 5 f71312 4 6080 10805 = true := by decide +kernel
theorem part71313 : scan (.fork 59 deck) 1 7 5 f71313 4 7080 10806 = true := by decide +kernel
theorem part71314 : scan (.fork 59 deck) 1 7 5 f71314 4 8080 10807 = true := by decide +kernel
theorem part71315 : scan (.fork 59 deck) 1 7 5 f71315 4 9080 10808 = true := by decide +kernel
theorem part71316 : scan (.fork 59 deck) 1 7 5 f71316 4 10080 10809 = true := by decide +kernel
theorem part3753 : scan (.fork 59 deck) 1 7 6 f3753 3 1080 1080 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71310
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71312
  · apply takeCell
    · decide +kernel
    · exact part71313
  · apply takeCell
    · decide +kernel
    · exact part71314
  · apply takeCell
    · decide +kernel
    · exact part71315
  · apply takeCell
    · decide +kernel
    · exact part71316
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71330 : scan (.fork 59 deck) 1 7 5 f71330 4 5180 10814 = true := by decide +kernel
theorem part71335 : scan (.fork 59 deck) 1 7 5 f71335 4 10180 10819 = true := by decide +kernel
theorem part71336 : scan (.fork 59 deck) 1 7 5 f71336 4 11180 10820 = true := by decide +kernel
theorem part71337 : scan (.fork 59 deck) 1 7 5 f71337 4 12180 10821 = true := by decide +kernel
theorem part71338 : scan (.fork 59 deck) 1 7 5 f71338 4 13180 10822 = true := by decide +kernel
theorem part71339 : scan (.fork 59 deck) 1 7 5 f71339 4 14180 10823 = true := by decide +kernel
theorem part3754 : scan (.fork 59 deck) 1 7 6 f3754 3 1180 1081 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71330
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71335
  · apply takeCell
    · decide +kernel
    · exact part71336
  · apply takeCell
    · decide +kernel
    · exact part71337
  · apply takeCell
    · decide +kernel
    · exact part71338
  · apply takeCell
    · decide +kernel
    · exact part71339
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71348 : scan (.fork 59 deck) 1 7 5 f71348 4 4280 10823 = true := by decide +kernel
theorem part71349 : scan (.fork 59 deck) 1 7 5 f71349 4 5280 10824 = true := by decide +kernel
theorem part71350 : scan (.fork 59 deck) 1 7 5 f71350 4 6280 10825 = true := by decide +kernel
theorem part71351 : scan (.fork 59 deck) 1 7 5 f71351 4 7280 10826 = true := by decide +kernel
theorem part71353 : scan (.fork 59 deck) 1 7 5 f71353 4 9280 10828 = true := by decide +kernel
theorem part71354 : scan (.fork 59 deck) 1 7 5 f71354 4 10280 10829 = true := by decide +kernel
theorem part71355 : scan (.fork 59 deck) 1 7 5 f71355 4 11280 10830 = true := by decide +kernel
theorem part71356 : scan (.fork 59 deck) 1 7 5 f71356 4 12280 10831 = true := by decide +kernel
theorem part71357 : scan (.fork 59 deck) 1 7 5 f71357 4 13280 10832 = true := by decide +kernel
theorem part71358 : scan (.fork 59 deck) 1 7 5 f71358 4 14280 10833 = true := by decide +kernel
theorem part3755 : scan (.fork 59 deck) 1 7 6 f3755 3 1280 1082 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71348
  · apply takeCell
    · decide +kernel
    · exact part71349
  · apply takeCell
    · decide +kernel
    · exact part71350
  · apply takeCell
    · decide +kernel
    · exact part71351
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71353
  · apply takeCell
    · decide +kernel
    · exact part71354
  · apply takeCell
    · decide +kernel
    · exact part71355
  · apply takeCell
    · decide +kernel
    · exact part71356
  · apply takeCell
    · decide +kernel
    · exact part71357
  · apply takeCell
    · decide +kernel
    · exact part71358
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71370 : scan (.fork 59 deck) 1 7 5 f71370 4 7380 10836 = true := by decide +kernel
theorem part71371 : scan (.fork 59 deck) 1 7 5 f71371 4 8380 10837 = true := by decide +kernel
theorem part71373 : scan (.fork 59 deck) 1 7 5 f71373 4 10380 10839 = true := by decide +kernel
theorem part1356114 : scan (.fork 59 deck) 1 7 4 f1356114 5 91380 108408 = true := by decide +kernel
theorem part1356117 : scan (.fork 59 deck) 1 7 4 f1356117 5 121380 108411 = true := by decide +kernel
theorem part1356118 : scan (.fork 59 deck) 1 7 4 f1356118 5 131380 108412 = true := by decide +kernel
theorem part1356119 : scan (.fork 59 deck) 1 7 4 f1356119 5 141380 108413 = true := by decide +kernel
theorem part1356120 : scan (.fork 59 deck) 1 7 4 f1356120 5 151380 108414 = true := by decide +kernel
theorem part71374 : scan (.fork 59 deck) 1 7 5 f71374 4 11380 10840 = true := by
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
    · exact part1356114
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1356117
  · apply takeCell
    · decide +kernel
    · exact part1356118
  · apply takeCell
    · decide +kernel
    · exact part1356119
  · apply takeCell
    · decide +kernel
    · exact part1356120
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71375 : scan (.fork 59 deck) 1 7 5 f71375 4 12380 10841 = true := by decide +kernel
theorem part71376 : scan (.fork 59 deck) 1 7 5 f71376 4 13380 10842 = true := by decide +kernel
theorem part71377 : scan (.fork 59 deck) 1 7 5 f71377 4 14380 10843 = true := by decide +kernel
theorem part71378 : scan (.fork 59 deck) 1 7 5 f71378 4 15380 10844 = true := by decide +kernel
theorem part71379 : scan (.fork 59 deck) 1 7 5 f71379 4 16380 10845 = true := by decide +kernel
theorem part3756 : scan (.fork 59 deck) 1 7 6 f3756 3 1380 1083 = true := by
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
    · exact part71370
  · apply takeCell
    · decide +kernel
    · exact part71371
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71373
  · apply takeCell
    · decide +kernel
    · exact part71374
  · apply takeCell
    · decide +kernel
    · exact part71375
  · apply takeCell
    · decide +kernel
    · exact part71376
  · apply takeCell
    · decide +kernel
    · exact part71377
  · apply takeCell
    · decide +kernel
    · exact part71378
  · apply takeCell
    · decide +kernel
    · exact part71379
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3757 : scan (.fork 59 deck) 1 7 6 f3757 3 1480 1084 = true := by decide +kernel
theorem part71410 : scan (.fork 59 deck) 1 7 5 f71410 4 9580 10858 = true := by decide +kernel
theorem part71411 : scan (.fork 59 deck) 1 7 5 f71411 4 10580 10859 = true := by decide +kernel
theorem part71412 : scan (.fork 59 deck) 1 7 5 f71412 4 11580 10860 = true := by decide +kernel
theorem part71413 : scan (.fork 59 deck) 1 7 5 f71413 4 12580 10861 = true := by decide +kernel
theorem part71414 : scan (.fork 59 deck) 1 7 5 f71414 4 13580 10862 = true := by decide +kernel
theorem part71415 : scan (.fork 59 deck) 1 7 5 f71415 4 14580 10863 = true := by decide +kernel
theorem part71416 : scan (.fork 59 deck) 1 7 5 f71416 4 15580 10864 = true := by decide +kernel
theorem part71417 : scan (.fork 59 deck) 1 7 5 f71417 4 16580 10865 = true := by decide +kernel
theorem part71418 : scan (.fork 59 deck) 1 7 5 f71418 4 17580 10866 = true := by decide +kernel
theorem part71419 : scan (.fork 59 deck) 1 7 5 f71419 4 18580 10867 = true := by decide +kernel
theorem part3758 : scan (.fork 59 deck) 1 7 6 f3758 3 1580 1085 = true := by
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
    · exact part71410
  · apply takeCell
    · decide +kernel
    · exact part71411
  · apply takeCell
    · decide +kernel
    · exact part71412
  · apply takeCell
    · decide +kernel
    · exact part71413
  · apply takeCell
    · decide +kernel
    · exact part71414
  · apply takeCell
    · decide +kernel
    · exact part71415
  · apply takeCell
    · decide +kernel
    · exact part71416
  · apply takeCell
    · decide +kernel
    · exact part71417
  · apply takeCell
    · decide +kernel
    · exact part71418
  · apply takeCell
    · decide +kernel
    · exact part71419
  · decide +kernel

theorem part71430 : scan (.fork 59 deck) 1 7 5 f71430 4 10680 10869 = true := by decide +kernel
theorem part71432 : scan (.fork 59 deck) 1 7 5 f71432 4 12680 10871 = true := by decide +kernel
theorem part71433 : scan (.fork 59 deck) 1 7 5 f71433 4 13680 10872 = true := by decide +kernel
theorem part71434 : scan (.fork 59 deck) 1 7 5 f71434 4 14680 10873 = true := by decide +kernel
theorem part71435 : scan (.fork 59 deck) 1 7 5 f71435 4 15680 10874 = true := by decide +kernel
theorem part71436 : scan (.fork 59 deck) 1 7 5 f71436 4 16680 10875 = true := by decide +kernel
theorem part71437 : scan (.fork 59 deck) 1 7 5 f71437 4 17680 10876 = true := by decide +kernel
theorem part3759 : scan (.fork 59 deck) 1 7 6 f3759 3 1680 1086 = true := by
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
    · exact part71430
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71432
  · apply takeCell
    · decide +kernel
    · exact part71433
  · apply takeCell
    · decide +kernel
    · exact part71434
  · apply takeCell
    · decide +kernel
    · exact part71435
  · apply takeCell
    · decide +kernel
    · exact part71436
  · apply takeCell
    · decide +kernel
    · exact part71437
  · decide +kernel
  · decide +kernel

theorem part3760 : scan (.fork 59 deck) 1 7 6 f3760 3 1780 1087 = true := by decide +kernel
theorem part197 : scan (.fork 59 deck) 1 7 7 f197 2 80 107 = true := by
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
    · exact part3752
  · apply takeCell
    · decide +kernel
    · exact part3753
  · apply takeCell
    · decide +kernel
    · exact part3754
  · apply takeCell
    · decide +kernel
    · exact part3755
  · apply takeCell
    · decide +kernel
    · exact part3756
  · apply takeCell
    · decide +kernel
    · exact part3757
  · apply takeCell
    · decide +kernel
    · exact part3758
  · apply takeCell
    · decide +kernel
    · exact part3759
  · apply takeCell
    · decide +kernel
    · exact part3760
  · decide +kernel

theorem part71640 : scan (.fork 59 deck) 1 7 5 f71640 4 10890 10890 = true := by decide +kernel
theorem part71641 : scan (.fork 59 deck) 1 7 5 f71641 4 11890 10891 = true := by decide +kernel
theorem part71642 : scan (.fork 59 deck) 1 7 5 f71642 4 12890 10892 = true := by decide +kernel
theorem part71645 : scan (.fork 59 deck) 1 7 5 f71645 4 15890 10895 = true := by decide +kernel
theorem part71646 : scan (.fork 59 deck) 1 7 5 f71646 4 16890 10896 = true := by decide +kernel
theorem part71647 : scan (.fork 59 deck) 1 7 5 f71647 4 17890 10897 = true := by decide +kernel
theorem part71648 : scan (.fork 59 deck) 1 7 5 f71648 4 18890 10898 = true := by decide +kernel
theorem part3770 : scan (.fork 59 deck) 1 7 6 f3770 3 890 1088 = true := by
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
    · exact part71640
  · apply takeCell
    · decide +kernel
    · exact part71641
  · apply takeCell
    · decide +kernel
    · exact part71642
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71645
  · apply takeCell
    · decide +kernel
    · exact part71646
  · apply takeCell
    · decide +kernel
    · exact part71647
  · apply takeCell
    · decide +kernel
    · exact part71648

theorem part3771 : scan (.fork 59 deck) 1 7 6 f3771 3 990 1089 = true := by decide +kernel
theorem part71669 : scan (.fork 59 deck) 1 7 5 f71669 4 2090 10901 = true := by decide +kernel
theorem part71670 : scan (.fork 59 deck) 1 7 5 f71670 4 3090 10902 = true := by decide +kernel
theorem part1361751 : scan (.fork 59 deck) 1 7 4 f1361751 5 24090 109032 = true := by decide +kernel
theorem part1361752 : scan (.fork 59 deck) 1 7 4 f1361752 5 34090 109033 = true := by decide +kernel
theorem part1361753 : scan (.fork 59 deck) 1 7 4 f1361753 5 44090 109034 = true := by decide +kernel
theorem part1361754 : scan (.fork 59 deck) 1 7 4 f1361754 5 54090 109035 = true := by decide +kernel
theorem part1361756 : scan (.fork 59 deck) 1 7 4 f1361756 5 74090 109037 = true := by decide +kernel
theorem part1361761 : scan (.fork 59 deck) 1 7 4 f1361761 5 124090 109042 = true := by decide +kernel
theorem part71671 : scan (.fork 59 deck) 1 7 5 f71671 4 4090 10903 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1361751
  · apply takeCell
    · decide +kernel
    · exact part1361752
  · apply takeCell
    · decide +kernel
    · exact part1361753
  · apply takeCell
    · decide +kernel
    · exact part1361754
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1361756
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1361761
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71672 : scan (.fork 59 deck) 1 7 5 f71672 4 5090 10904 = true := by decide +kernel
theorem part71673 : scan (.fork 59 deck) 1 7 5 f71673 4 6090 10905 = true := by decide +kernel
theorem part71674 : scan (.fork 59 deck) 1 7 5 f71674 4 7090 10906 = true := by decide +kernel
theorem part71675 : scan (.fork 59 deck) 1 7 5 f71675 4 8090 10907 = true := by decide +kernel
theorem part71676 : scan (.fork 59 deck) 1 7 5 f71676 4 9090 10908 = true := by decide +kernel
theorem part71677 : scan (.fork 59 deck) 1 7 5 f71677 4 10090 10909 = true := by decide +kernel
theorem part3772 : scan (.fork 59 deck) 1 7 6 f3772 3 1090 1090 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71669
  · apply takeCell
    · decide +kernel
    · exact part71670
  · apply takeCell
    · decide +kernel
    · exact part71671
  · apply takeCell
    · decide +kernel
    · exact part71672
  · apply takeCell
    · decide +kernel
    · exact part71673
  · apply takeCell
    · decide +kernel
    · exact part71674
  · apply takeCell
    · decide +kernel
    · exact part71675
  · apply takeCell
    · decide +kernel
    · exact part71676
  · apply takeCell
    · decide +kernel
    · exact part71677
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71688 : scan (.fork 59 deck) 1 7 5 f71688 4 2190 10911 = true := by decide +kernel
theorem part71689 : scan (.fork 59 deck) 1 7 5 f71689 4 3190 10912 = true := by decide +kernel
theorem part71690 : scan (.fork 59 deck) 1 7 5 f71690 4 4190 10913 = true := by decide +kernel
theorem part71691 : scan (.fork 59 deck) 1 7 5 f71691 4 5190 10914 = true := by decide +kernel
theorem part71692 : scan (.fork 59 deck) 1 7 5 f71692 4 6190 10915 = true := by decide +kernel
theorem part71694 : scan (.fork 59 deck) 1 7 5 f71694 4 8190 10917 = true := by decide +kernel
theorem part71695 : scan (.fork 59 deck) 1 7 5 f71695 4 9190 10918 = true := by decide +kernel
theorem part71696 : scan (.fork 59 deck) 1 7 5 f71696 4 10190 10919 = true := by decide +kernel
theorem part71697 : scan (.fork 59 deck) 1 7 5 f71697 4 11190 10920 = true := by decide +kernel
theorem part3773 : scan (.fork 59 deck) 1 7 6 f3773 3 1190 1091 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71688
  · apply takeCell
    · decide +kernel
    · exact part71689
  · apply takeCell
    · decide +kernel
    · exact part71690
  · apply takeCell
    · decide +kernel
    · exact part71691
  · apply takeCell
    · decide +kernel
    · exact part71692
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71694
  · apply takeCell
    · decide +kernel
    · exact part71695
  · apply takeCell
    · decide +kernel
    · exact part71696
  · apply takeCell
    · decide +kernel
    · exact part71697
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71710 : scan (.fork 59 deck) 1 7 5 f71710 4 5290 10924 = true := by decide +kernel
theorem part71711 : scan (.fork 59 deck) 1 7 5 f71711 4 6290 10925 = true := by decide +kernel
theorem part71712 : scan (.fork 59 deck) 1 7 5 f71712 4 7290 10926 = true := by decide +kernel
theorem part71713 : scan (.fork 59 deck) 1 7 5 f71713 4 8290 10927 = true := by decide +kernel
theorem part71714 : scan (.fork 59 deck) 1 7 5 f71714 4 9290 10928 = true := by decide +kernel
theorem part71715 : scan (.fork 59 deck) 1 7 5 f71715 4 10290 10929 = true := by decide +kernel
theorem part71717 : scan (.fork 59 deck) 1 7 5 f71717 4 12290 10931 = true := by decide +kernel
theorem part3774 : scan (.fork 59 deck) 1 7 6 f3774 3 1290 1092 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71710
  · apply takeCell
    · decide +kernel
    · exact part71711
  · apply takeCell
    · decide +kernel
    · exact part71712
  · apply takeCell
    · decide +kernel
    · exact part71713
  · apply takeCell
    · decide +kernel
    · exact part71714
  · apply takeCell
    · decide +kernel
    · exact part71715
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71717
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71729 : scan (.fork 59 deck) 1 7 5 f71729 4 5390 10934 = true := by decide +kernel
theorem part71730 : scan (.fork 59 deck) 1 7 5 f71730 4 6390 10935 = true := by decide +kernel
theorem part71731 : scan (.fork 59 deck) 1 7 5 f71731 4 7390 10936 = true := by decide +kernel
theorem part71732 : scan (.fork 59 deck) 1 7 5 f71732 4 8390 10937 = true := by decide +kernel
theorem part71733 : scan (.fork 59 deck) 1 7 5 f71733 4 9390 10938 = true := by decide +kernel
theorem part71734 : scan (.fork 59 deck) 1 7 5 f71734 4 10390 10939 = true := by decide +kernel
theorem part71735 : scan (.fork 59 deck) 1 7 5 f71735 4 11390 10940 = true := by decide +kernel
theorem part71736 : scan (.fork 59 deck) 1 7 5 f71736 4 12390 10941 = true := by decide +kernel
theorem part71737 : scan (.fork 59 deck) 1 7 5 f71737 4 13390 10942 = true := by decide +kernel
theorem part3775 : scan (.fork 59 deck) 1 7 6 f3775 3 1390 1093 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71729
  · apply takeCell
    · decide +kernel
    · exact part71730
  · apply takeCell
    · decide +kernel
    · exact part71731
  · apply takeCell
    · decide +kernel
    · exact part71732
  · apply takeCell
    · decide +kernel
    · exact part71733
  · apply takeCell
    · decide +kernel
    · exact part71734
  · apply takeCell
    · decide +kernel
    · exact part71735
  · apply takeCell
    · decide +kernel
    · exact part71736
  · apply takeCell
    · decide +kernel
    · exact part71737
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71748 : scan (.fork 59 deck) 1 7 5 f71748 4 5490 10944 = true := by decide +kernel
theorem part71749 : scan (.fork 59 deck) 1 7 5 f71749 4 6490 10945 = true := by decide +kernel
theorem part71750 : scan (.fork 59 deck) 1 7 5 f71750 4 7490 10946 = true := by decide +kernel
theorem part71751 : scan (.fork 59 deck) 1 7 5 f71751 4 8490 10947 = true := by decide +kernel
theorem part71752 : scan (.fork 59 deck) 1 7 5 f71752 4 9490 10948 = true := by decide +kernel
theorem part71754 : scan (.fork 59 deck) 1 7 5 f71754 4 11490 10950 = true := by decide +kernel
theorem part71757 : scan (.fork 59 deck) 1 7 5 f71757 4 14490 10953 = true := by decide +kernel
theorem part3776 : scan (.fork 59 deck) 1 7 6 f3776 3 1490 1094 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71748
  · apply takeCell
    · decide +kernel
    · exact part71749
  · apply takeCell
    · decide +kernel
    · exact part71750
  · apply takeCell
    · decide +kernel
    · exact part71751
  · apply takeCell
    · decide +kernel
    · exact part71752
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71754
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71757
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71768 : scan (.fork 59 deck) 1 7 5 f71768 4 6590 10955 = true := by decide +kernel
theorem part71770 : scan (.fork 59 deck) 1 7 5 f71770 4 8590 10957 = true := by decide +kernel
theorem part71771 : scan (.fork 59 deck) 1 7 5 f71771 4 9590 10958 = true := by decide +kernel
theorem part71773 : scan (.fork 59 deck) 1 7 5 f71773 4 11590 10960 = true := by decide +kernel
theorem part71774 : scan (.fork 59 deck) 1 7 5 f71774 4 12590 10961 = true := by decide +kernel
theorem part71775 : scan (.fork 59 deck) 1 7 5 f71775 4 13590 10962 = true := by decide +kernel
theorem part71776 : scan (.fork 59 deck) 1 7 5 f71776 4 14590 10963 = true := by decide +kernel
theorem part71777 : scan (.fork 59 deck) 1 7 5 f71777 4 15590 10964 = true := by decide +kernel
theorem part3777 : scan (.fork 59 deck) 1 7 6 f3777 3 1590 1095 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71768
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71770
  · apply takeCell
    · decide +kernel
    · exact part71771
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71773
  · apply takeCell
    · decide +kernel
    · exact part71774
  · apply takeCell
    · decide +kernel
    · exact part71775
  · apply takeCell
    · decide +kernel
    · exact part71776
  · apply takeCell
    · decide +kernel
    · exact part71777
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71790 : scan (.fork 59 deck) 1 7 5 f71790 4 9690 10968 = true := by decide +kernel
theorem part71793 : scan (.fork 59 deck) 1 7 5 f71793 4 12690 10971 = true := by decide +kernel
theorem part71794 : scan (.fork 59 deck) 1 7 5 f71794 4 13690 10972 = true := by decide +kernel
theorem part71796 : scan (.fork 59 deck) 1 7 5 f71796 4 15690 10974 = true := by decide +kernel
theorem part71797 : scan (.fork 59 deck) 1 7 5 f71797 4 16690 10975 = true := by decide +kernel
theorem part3778 : scan (.fork 59 deck) 1 7 6 f3778 3 1690 1096 = true := by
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
    · exact part71790
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71793
  · apply takeCell
    · decide +kernel
    · exact part71794
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71796
  · apply takeCell
    · decide +kernel
    · exact part71797
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part71808 : scan (.fork 59 deck) 1 7 5 f71808 4 8790 10977 = true := by decide +kernel
theorem part71811 : scan (.fork 59 deck) 1 7 5 f71811 4 11790 10980 = true := by decide +kernel
theorem part71812 : scan (.fork 59 deck) 1 7 5 f71812 4 12790 10981 = true := by decide +kernel
theorem part71813 : scan (.fork 59 deck) 1 7 5 f71813 4 13790 10982 = true := by decide +kernel
theorem part71816 : scan (.fork 59 deck) 1 7 5 f71816 4 16790 10985 = true := by decide +kernel
theorem part71817 : scan (.fork 59 deck) 1 7 5 f71817 4 17790 10986 = true := by decide +kernel
theorem part3779 : scan (.fork 59 deck) 1 7 6 f3779 3 1790 1097 = true := by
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
    · exact part71808
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71811
  · apply takeCell
    · decide +kernel
    · exact part71812
  · apply takeCell
    · decide +kernel
    · exact part71813
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71816
  · apply takeCell
    · decide +kernel
    · exact part71817
  · decide +kernel
  · decide +kernel

theorem part71828 : scan (.fork 59 deck) 1 7 5 f71828 4 9890 10988 = true := by decide +kernel
theorem part71830 : scan (.fork 59 deck) 1 7 5 f71830 4 11890 10990 = true := by decide +kernel
theorem part71831 : scan (.fork 59 deck) 1 7 5 f71831 4 12890 10991 = true := by decide +kernel
theorem part71832 : scan (.fork 59 deck) 1 7 5 f71832 4 13890 10992 = true := by decide +kernel
theorem part71833 : scan (.fork 59 deck) 1 7 5 f71833 4 14890 10993 = true := by decide +kernel
theorem part71834 : scan (.fork 59 deck) 1 7 5 f71834 4 15890 10994 = true := by decide +kernel
theorem part71835 : scan (.fork 59 deck) 1 7 5 f71835 4 16890 10995 = true := by decide +kernel
theorem part71836 : scan (.fork 59 deck) 1 7 5 f71836 4 17890 10996 = true := by decide +kernel
theorem part71838 : scan (.fork 59 deck) 1 7 5 f71838 4 19890 10998 = true := by decide +kernel
theorem part3780 : scan (.fork 59 deck) 1 7 6 f3780 3 1890 1098 = true := by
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
    · exact part71828
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71830
  · apply takeCell
    · decide +kernel
    · exact part71831
  · apply takeCell
    · decide +kernel
    · exact part71832
  · apply takeCell
    · decide +kernel
    · exact part71833
  · apply takeCell
    · decide +kernel
    · exact part71834
  · apply takeCell
    · decide +kernel
    · exact part71835
  · apply takeCell
    · decide +kernel
    · exact part71836
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71838

theorem part198 : scan (.fork 59 deck) 1 7 7 f198 2 90 108 = true := by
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
    · exact part3770
  · apply takeCell
    · decide +kernel
    · exact part3771
  · apply takeCell
    · decide +kernel
    · exact part3772
  · apply takeCell
    · decide +kernel
    · exact part3773
  · apply takeCell
    · decide +kernel
    · exact part3774
  · apply takeCell
    · decide +kernel
    · exact part3775
  · apply takeCell
    · decide +kernel
    · exact part3776
  · apply takeCell
    · decide +kernel
    · exact part3777
  · apply takeCell
    · decide +kernel
    · exact part3778
  · apply takeCell
    · decide +kernel
    · exact part3779
  · apply takeCell
    · decide +kernel
    · exact part3780

theorem part71839 : scan (.fork 59 deck) 1 7 5 f71839 4 100 10900 = true := by decide +kernel
theorem part71840 : scan (.fork 59 deck) 1 7 5 f71840 4 1100 10901 = true := by decide +kernel
theorem part71841 : scan (.fork 59 deck) 1 7 5 f71841 4 2100 10902 = true := by decide +kernel
theorem part71842 : scan (.fork 59 deck) 1 7 5 f71842 4 3100 10903 = true := by decide +kernel
theorem part71844 : scan (.fork 59 deck) 1 7 5 f71844 4 5100 10905 = true := by decide +kernel
theorem part71846 : scan (.fork 59 deck) 1 7 5 f71846 4 7100 10907 = true := by decide +kernel
theorem part71848 : scan (.fork 59 deck) 1 7 5 f71848 4 9100 10909 = true := by decide +kernel
theorem part71849 : scan (.fork 59 deck) 1 7 5 f71849 4 10100 10910 = true := by decide +kernel
theorem part3781 : scan (.fork 59 deck) 1 7 6 f3781 3 100 1090 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part71839
  · apply takeCell
    · decide +kernel
    · exact part71840
  · apply takeCell
    · decide +kernel
    · exact part71841
  · apply takeCell
    · decide +kernel
    · exact part71842
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71844
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71848
  · apply takeCell
    · decide +kernel
    · exact part71849
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3782 : scan (.fork 59 deck) 1 7 6 f3782 3 200 1091 = true := by decide +kernel
theorem part71939 : scan (.fork 59 deck) 1 7 5 f71939 4 5600 10955 = true := by decide +kernel
theorem part71940 : scan (.fork 59 deck) 1 7 5 f71940 4 6600 10956 = true := by decide +kernel
theorem part71941 : scan (.fork 59 deck) 1 7 5 f71941 4 7600 10957 = true := by decide +kernel
theorem part71947 : scan (.fork 59 deck) 1 7 5 f71947 4 13600 10963 = true := by decide +kernel
theorem part71948 : scan (.fork 59 deck) 1 7 5 f71948 4 14600 10964 = true := by decide +kernel
theorem part3786 : scan (.fork 59 deck) 1 7 6 f3786 3 600 1095 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71939
  · apply takeCell
    · decide +kernel
    · exact part71940
  · apply takeCell
    · decide +kernel
    · exact part71941
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part71947
  · apply takeCell
    · decide +kernel
    · exact part71948
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3788 : scan (.fork 59 deck) 1 7 6 f3788 3 800 1097 = true := by decide +kernel
theorem part3789 : scan (.fork 59 deck) 1 7 6 f3789 3 900 1098 = true := by decide +kernel
theorem part72010 : scan (.fork 59 deck) 1 7 5 f72010 4 1000 10990 = true := by decide +kernel
theorem part72011 : scan (.fork 59 deck) 1 7 5 f72011 4 2000 10991 = true := by decide +kernel
theorem part72012 : scan (.fork 59 deck) 1 7 5 f72012 4 3000 10992 = true := by decide +kernel
theorem part72014 : scan (.fork 59 deck) 1 7 5 f72014 4 5000 10994 = true := by decide +kernel
theorem part72015 : scan (.fork 59 deck) 1 7 5 f72015 4 6000 10995 = true := by decide +kernel
theorem part72016 : scan (.fork 59 deck) 1 7 5 f72016 4 7000 10996 = true := by decide +kernel
theorem part72017 : scan (.fork 59 deck) 1 7 5 f72017 4 8000 10997 = true := by decide +kernel
theorem part72018 : scan (.fork 59 deck) 1 7 5 f72018 4 9000 10998 = true := by decide +kernel
theorem part72019 : scan (.fork 59 deck) 1 7 5 f72019 4 10000 10999 = true := by decide +kernel
theorem part72020 : scan (.fork 59 deck) 1 7 5 f72020 4 11000 11000 = true := by decide +kernel
theorem part72021 : scan (.fork 59 deck) 1 7 5 f72021 4 12000 11001 = true := by decide +kernel
theorem part3790 : scan (.fork 59 deck) 1 7 6 f3790 3 1000 1099 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part72010
  · apply takeCell
    · decide +kernel
    · exact part72011
  · apply takeCell
    · decide +kernel
    · exact part72012
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72014
  · apply takeCell
    · decide +kernel
    · exact part72015
  · apply takeCell
    · decide +kernel
    · exact part72016
  · apply takeCell
    · decide +kernel
    · exact part72017
  · apply takeCell
    · decide +kernel
    · exact part72018
  · apply takeCell
    · decide +kernel
    · exact part72019
  · apply takeCell
    · decide +kernel
    · exact part72020
  · apply takeCell
    · decide +kernel
    · exact part72021
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part199 : scan (.fork 59 deck) 1 7 7 f199 2 100 109 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3781
  · apply takeCell
    · decide +kernel
    · exact part3782
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3786
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3788
  · apply takeCell
    · decide +kernel
    · exact part3789
  · apply takeCell
    · decide +kernel
    · exact part3790
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3800 : scan (.fork 59 deck) 1 7 6 f3800 3 110 1100 = true := by decide +kernel
theorem part1372560 : scan (.fork 59 deck) 1 7 4 f1372560 5 2310 110220 = true := by decide +kernel
theorem part1372562 : scan (.fork 59 deck) 1 7 4 f1372562 5 22310 110222 = true := by decide +kernel
theorem part1372570 : scan (.fork 59 deck) 1 7 4 f1372570 5 102310 110230 = true := by decide +kernel
theorem part1372571 : scan (.fork 59 deck) 1 7 4 f1372571 5 112310 110231 = true := by decide +kernel
theorem part1372578 : scan (.fork 59 deck) 1 7 4 f1372578 5 182310 110238 = true := by decide +kernel
theorem part72240 : scan (.fork 59 deck) 1 7 5 f72240 4 2310 11022 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1372560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1372562
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1372570
  · apply takeCell
    · decide +kernel
    · exact part1372571
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1372578

theorem part72241 : scan (.fork 59 deck) 1 7 5 f72241 4 3310 11023 = true := by decide +kernel
theorem part72242 : scan (.fork 59 deck) 1 7 5 f72242 4 4310 11024 = true := by decide +kernel
theorem part72244 : scan (.fork 59 deck) 1 7 5 f72244 4 6310 11026 = true := by decide +kernel
theorem part72248 : scan (.fork 59 deck) 1 7 5 f72248 4 10310 11030 = true := by decide +kernel
theorem part72249 : scan (.fork 59 deck) 1 7 5 f72249 4 11310 11031 = true := by decide +kernel
theorem part72250 : scan (.fork 59 deck) 1 7 5 f72250 4 12310 11032 = true := by decide +kernel
theorem part3802 : scan (.fork 59 deck) 1 7 6 f3802 3 310 1102 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72240
  · apply takeCell
    · decide +kernel
    · exact part72241
  · apply takeCell
    · decide +kernel
    · exact part72242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72244
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72248
  · apply takeCell
    · decide +kernel
    · exact part72249
  · apply takeCell
    · decide +kernel
    · exact part72250
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part72257 : scan (.fork 59 deck) 1 7 5 f72257 4 410 11030 = true := by decide +kernel
theorem part72258 : scan (.fork 59 deck) 1 7 5 f72258 4 1410 11031 = true := by decide +kernel
theorem part72264 : scan (.fork 59 deck) 1 7 5 f72264 4 7410 11037 = true := by decide +kernel
theorem part72266 : scan (.fork 59 deck) 1 7 5 f72266 4 9410 11039 = true := by decide +kernel
theorem part72267 : scan (.fork 59 deck) 1 7 5 f72267 4 10410 11040 = true := by decide +kernel
theorem part3803 : scan (.fork 59 deck) 1 7 6 f3803 3 410 1103 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part72257
  · apply takeCell
    · decide +kernel
    · exact part72258
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72264
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72266
  · apply takeCell
    · decide +kernel
    · exact part72267
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3804 : scan (.fork 59 deck) 1 7 6 f3804 3 510 1104 = true := by decide +kernel
theorem part3805 : scan (.fork 59 deck) 1 7 6 f3805 3 610 1105 = true := by decide +kernel
theorem part3806 : scan (.fork 59 deck) 1 7 6 f3806 3 710 1106 = true := by decide +kernel
theorem part3808 : scan (.fork 59 deck) 1 7 6 f3808 3 910 1108 = true := by decide +kernel
theorem part72398 : scan (.fork 59 deck) 1 7 5 f72398 4 9110 11108 = true := by decide +kernel
theorem part72400 : scan (.fork 59 deck) 1 7 5 f72400 4 11110 11110 = true := by decide +kernel
theorem part72401 : scan (.fork 59 deck) 1 7 5 f72401 4 12110 11111 = true := by decide +kernel
theorem part72402 : scan (.fork 59 deck) 1 7 5 f72402 4 13110 11112 = true := by decide +kernel
theorem part72408 : scan (.fork 59 deck) 1 7 5 f72408 4 19110 11118 = true := by decide +kernel
theorem part3810 : scan (.fork 59 deck) 1 7 6 f3810 3 1110 1110 = true := by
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
    · exact part72398
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72400
  · apply takeCell
    · decide +kernel
    · exact part72401
  · apply takeCell
    · decide +kernel
    · exact part72402
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72408

theorem part72409 : scan (.fork 59 deck) 1 7 5 f72409 4 1210 11110 = true := by decide +kernel
theorem part72410 : scan (.fork 59 deck) 1 7 5 f72410 4 2210 11111 = true := by decide +kernel
theorem part72411 : scan (.fork 59 deck) 1 7 5 f72411 4 3210 11112 = true := by decide +kernel
theorem part72417 : scan (.fork 59 deck) 1 7 5 f72417 4 9210 11118 = true := by decide +kernel
theorem part72418 : scan (.fork 59 deck) 1 7 5 f72418 4 10210 11119 = true := by decide +kernel
theorem part72424 : scan (.fork 59 deck) 1 7 5 f72424 4 16210 11125 = true := by decide +kernel
theorem part72425 : scan (.fork 59 deck) 1 7 5 f72425 4 17210 11126 = true := by decide +kernel
theorem part3811 : scan (.fork 59 deck) 1 7 6 f3811 3 1210 1111 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part72409
  · apply takeCell
    · decide +kernel
    · exact part72410
  · apply takeCell
    · decide +kernel
    · exact part72411
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72417
  · apply takeCell
    · decide +kernel
    · exact part72418
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72424
  · apply takeCell
    · decide +kernel
    · exact part72425
  · decide +kernel
  · decide +kernel

theorem part3812 : scan (.fork 59 deck) 1 7 6 f3812 3 1310 1112 = true := by decide +kernel
theorem part72447 : scan (.fork 59 deck) 1 7 5 f72447 4 1410 11130 = true := by decide +kernel
theorem part72448 : scan (.fork 59 deck) 1 7 5 f72448 4 2410 11131 = true := by decide +kernel
theorem part72449 : scan (.fork 59 deck) 1 7 5 f72449 4 3410 11132 = true := by decide +kernel
theorem part72450 : scan (.fork 59 deck) 1 7 5 f72450 4 4410 11133 = true := by decide +kernel
theorem part72456 : scan (.fork 59 deck) 1 7 5 f72456 4 10410 11139 = true := by decide +kernel
theorem part72457 : scan (.fork 59 deck) 1 7 5 f72457 4 11410 11140 = true := by decide +kernel
theorem part72458 : scan (.fork 59 deck) 1 7 5 f72458 4 12410 11141 = true := by decide +kernel
theorem part3813 : scan (.fork 59 deck) 1 7 6 f3813 3 1410 1113 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part72447
  · apply takeCell
    · decide +kernel
    · exact part72448
  · apply takeCell
    · decide +kernel
    · exact part72449
  · apply takeCell
    · decide +kernel
    · exact part72450
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72456
  · apply takeCell
    · decide +kernel
    · exact part72457
  · apply takeCell
    · decide +kernel
    · exact part72458
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3814 : scan (.fork 59 deck) 1 7 6 f3814 3 1510 1114 = true := by decide +kernel
theorem part3816 : scan (.fork 59 deck) 1 7 6 f3816 3 1710 1116 = true := by decide +kernel
theorem part3818 : scan (.fork 59 deck) 1 7 6 f3818 3 1910 1118 = true := by decide +kernel
theorem part200 : scan (.fork 59 deck) 1 7 7 f200 2 110 110 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3802
  · apply takeCell
    · decide +kernel
    · exact part3803
  · apply takeCell
    · decide +kernel
    · exact part3804
  · apply takeCell
    · decide +kernel
    · exact part3805
  · apply takeCell
    · decide +kernel
    · exact part3806
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3808
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3810
  · apply takeCell
    · decide +kernel
    · exact part3811
  · apply takeCell
    · decide +kernel
    · exact part3812
  · apply takeCell
    · decide +kernel
    · exact part3813
  · apply takeCell
    · decide +kernel
    · exact part3814
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3816
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3818

theorem part72565 : scan (.fork 59 deck) 1 7 5 f72565 4 4120 11104 = true := by decide +kernel
theorem part72566 : scan (.fork 59 deck) 1 7 5 f72566 4 5120 11105 = true := by decide +kernel
theorem part72567 : scan (.fork 59 deck) 1 7 5 f72567 4 6120 11106 = true := by decide +kernel
theorem part72568 : scan (.fork 59 deck) 1 7 5 f72568 4 7120 11107 = true := by decide +kernel
theorem part72569 : scan (.fork 59 deck) 1 7 5 f72569 4 8120 11108 = true := by decide +kernel
theorem part72574 : scan (.fork 59 deck) 1 7 5 f72574 4 13120 11113 = true := by decide +kernel
theorem part72575 : scan (.fork 59 deck) 1 7 5 f72575 4 14120 11114 = true := by decide +kernel
theorem part72577 : scan (.fork 59 deck) 1 7 5 f72577 4 16120 11116 = true := by decide +kernel
theorem part3819 : scan (.fork 59 deck) 1 7 6 f3819 3 120 1110 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72565
  · apply takeCell
    · decide +kernel
    · exact part72566
  · apply takeCell
    · decide +kernel
    · exact part72567
  · apply takeCell
    · decide +kernel
    · exact part72568
  · apply takeCell
    · decide +kernel
    · exact part72569
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72574
  · apply takeCell
    · decide +kernel
    · exact part72575
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72577
  · decide +kernel
  · decide +kernel

theorem part72581 : scan (.fork 59 deck) 1 7 5 f72581 4 1220 11111 = true := by decide +kernel
theorem part72582 : scan (.fork 59 deck) 1 7 5 f72582 4 2220 11112 = true := by decide +kernel
theorem part72583 : scan (.fork 59 deck) 1 7 5 f72583 4 3220 11113 = true := by decide +kernel
theorem part72584 : scan (.fork 59 deck) 1 7 5 f72584 4 4220 11114 = true := by decide +kernel
theorem part72589 : scan (.fork 59 deck) 1 7 5 f72589 4 9220 11119 = true := by decide +kernel
theorem part72590 : scan (.fork 59 deck) 1 7 5 f72590 4 10220 11120 = true := by decide +kernel
theorem part72591 : scan (.fork 59 deck) 1 7 5 f72591 4 11220 11121 = true := by decide +kernel
theorem part72592 : scan (.fork 59 deck) 1 7 5 f72592 4 12220 11122 = true := by decide +kernel
theorem part72593 : scan (.fork 59 deck) 1 7 5 f72593 4 13220 11123 = true := by decide +kernel
theorem part72597 : scan (.fork 59 deck) 1 7 5 f72597 4 17220 11127 = true := by decide +kernel
theorem part1379362 : scan (.fork 59 deck) 1 7 4 f1379362 5 18220 111280 = true := by decide +kernel
theorem part1379363 : scan (.fork 59 deck) 1 7 4 f1379363 5 28220 111281 = true := by decide +kernel
theorem part1379364 : scan (.fork 59 deck) 1 7 4 f1379364 5 38220 111282 = true := by decide +kernel
theorem part1379365 : scan (.fork 59 deck) 1 7 4 f1379365 5 48220 111283 = true := by decide +kernel
theorem part1379370 : scan (.fork 59 deck) 1 7 4 f1379370 5 98220 111288 = true := by decide +kernel
theorem part1379372 : scan (.fork 59 deck) 1 7 4 f1379372 5 118220 111290 = true := by decide +kernel
theorem part1379379 : scan (.fork 59 deck) 1 7 4 f1379379 5 188220 111297 = true := by decide +kernel
theorem part72598 : scan (.fork 59 deck) 1 7 5 f72598 4 18220 11128 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1379362
  · apply takeCell
    · decide +kernel
    · exact part1379363
  · apply takeCell
    · decide +kernel
    · exact part1379364
  · apply takeCell
    · decide +kernel
    · exact part1379365
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1379370
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1379372
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1379379
  · decide +kernel

theorem part3820 : scan (.fork 59 deck) 1 7 6 f3820 3 220 1111 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72581
  · apply takeCell
    · decide +kernel
    · exact part72582
  · apply takeCell
    · decide +kernel
    · exact part72583
  · apply takeCell
    · decide +kernel
    · exact part72584
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72589
  · apply takeCell
    · decide +kernel
    · exact part72590
  · apply takeCell
    · decide +kernel
    · exact part72591
  · apply takeCell
    · decide +kernel
    · exact part72592
  · apply takeCell
    · decide +kernel
    · exact part72593
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72597
  · apply takeCell
    · decide +kernel
    · exact part72598

theorem part3821 : scan (.fork 59 deck) 1 7 6 f3821 3 320 1112 = true := by decide +kernel
theorem part3822 : scan (.fork 59 deck) 1 7 6 f3822 3 420 1113 = true := by decide +kernel
theorem part3823 : scan (.fork 59 deck) 1 7 6 f3823 3 520 1114 = true := by decide +kernel
theorem part72701 : scan (.fork 59 deck) 1 7 5 f72701 4 7820 11177 = true := by decide +kernel
theorem part72702 : scan (.fork 59 deck) 1 7 5 f72702 4 8820 11178 = true := by decide +kernel
theorem part72703 : scan (.fork 59 deck) 1 7 5 f72703 4 9820 11179 = true := by decide +kernel
theorem part72704 : scan (.fork 59 deck) 1 7 5 f72704 4 10820 11180 = true := by decide +kernel
theorem part72709 : scan (.fork 59 deck) 1 7 5 f72709 4 15820 11185 = true := by decide +kernel
theorem part72710 : scan (.fork 59 deck) 1 7 5 f72710 4 16820 11186 = true := by decide +kernel
theorem part72711 : scan (.fork 59 deck) 1 7 5 f72711 4 17820 11187 = true := by decide +kernel
theorem part72712 : scan (.fork 59 deck) 1 7 5 f72712 4 18820 11188 = true := by decide +kernel
theorem part3826 : scan (.fork 59 deck) 1 7 6 f3826 3 820 1117 = true := by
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
    · exact part72701
  · apply takeCell
    · decide +kernel
    · exact part72702
  · apply takeCell
    · decide +kernel
    · exact part72703
  · apply takeCell
    · decide +kernel
    · exact part72704
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72709
  · apply takeCell
    · decide +kernel
    · exact part72710
  · apply takeCell
    · decide +kernel
    · exact part72711
  · apply takeCell
    · decide +kernel
    · exact part72712

theorem part72714 : scan (.fork 59 deck) 1 7 5 f72714 4 1920 11181 = true := by decide +kernel
theorem part72717 : scan (.fork 59 deck) 1 7 5 f72717 4 4920 11184 = true := by decide +kernel
theorem part72718 : scan (.fork 59 deck) 1 7 5 f72718 4 5920 11185 = true := by decide +kernel
theorem part72719 : scan (.fork 59 deck) 1 7 5 f72719 4 6920 11186 = true := by decide +kernel
theorem part72720 : scan (.fork 59 deck) 1 7 5 f72720 4 7920 11187 = true := by decide +kernel
theorem part72726 : scan (.fork 59 deck) 1 7 5 f72726 4 13920 11193 = true := by decide +kernel
theorem part72727 : scan (.fork 59 deck) 1 7 5 f72727 4 14920 11194 = true := by decide +kernel
theorem part72728 : scan (.fork 59 deck) 1 7 5 f72728 4 15920 11195 = true := by decide +kernel
theorem part72729 : scan (.fork 59 deck) 1 7 5 f72729 4 16920 11196 = true := by decide +kernel
theorem part3827 : scan (.fork 59 deck) 1 7 6 f3827 3 920 1118 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72714
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72717
  · apply takeCell
    · decide +kernel
    · exact part72718
  · apply takeCell
    · decide +kernel
    · exact part72719
  · apply takeCell
    · decide +kernel
    · exact part72720
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72726
  · apply takeCell
    · decide +kernel
    · exact part72727
  · apply takeCell
    · decide +kernel
    · exact part72728
  · apply takeCell
    · decide +kernel
    · exact part72729
  · decide +kernel
  · decide +kernel

theorem part72732 : scan (.fork 59 deck) 1 7 5 f72732 4 1020 11190 = true := by decide +kernel
theorem part72733 : scan (.fork 59 deck) 1 7 5 f72733 4 2020 11191 = true := by decide +kernel
theorem part72734 : scan (.fork 59 deck) 1 7 5 f72734 4 3020 11192 = true := by decide +kernel
theorem part72736 : scan (.fork 59 deck) 1 7 5 f72736 4 5020 11194 = true := by decide +kernel
theorem part72738 : scan (.fork 59 deck) 1 7 5 f72738 4 7020 11196 = true := by decide +kernel
theorem part72739 : scan (.fork 59 deck) 1 7 5 f72739 4 8020 11197 = true := by decide +kernel
theorem part72740 : scan (.fork 59 deck) 1 7 5 f72740 4 9020 11198 = true := by decide +kernel
theorem part1382080 : scan (.fork 59 deck) 1 7 4 f1382080 5 20020 111991 = true := by decide +kernel
theorem part1382083 : scan (.fork 59 deck) 1 7 4 f1382083 5 50020 111994 = true := by decide +kernel
theorem part1382088 : scan (.fork 59 deck) 1 7 4 f1382088 5 100020 111999 = true := by decide +kernel
theorem part1382089 : scan (.fork 59 deck) 1 7 4 f1382089 5 110020 112000 = true := by decide +kernel
theorem part1382090 : scan (.fork 59 deck) 1 7 4 f1382090 5 120020 112001 = true := by decide +kernel
theorem part1382091 : scan (.fork 59 deck) 1 7 4 f1382091 5 130020 112002 = true := by decide +kernel
theorem part1382092 : scan (.fork 59 deck) 1 7 4 f1382092 5 140020 112003 = true := by decide +kernel
theorem part72741 : scan (.fork 59 deck) 1 7 5 f72741 4 10020 11199 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382080
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382083
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382088
  · apply takeCell
    · decide +kernel
    · exact part1382089
  · apply takeCell
    · decide +kernel
    · exact part1382090
  · apply takeCell
    · decide +kernel
    · exact part1382091
  · apply takeCell
    · decide +kernel
    · exact part1382092
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1382098 : scan (.fork 59 deck) 1 7 4 f1382098 5 11020 112000 = true := by decide +kernel
theorem part1382099 : scan (.fork 59 deck) 1 7 4 f1382099 5 21020 112001 = true := by decide +kernel
theorem part1382100 : scan (.fork 59 deck) 1 7 4 f1382100 5 31020 112002 = true := by decide +kernel
theorem part1382107 : scan (.fork 59 deck) 1 7 4 f1382107 5 101020 112009 = true := by decide +kernel
theorem part1382108 : scan (.fork 59 deck) 1 7 4 f1382108 5 111020 112010 = true := by decide +kernel
theorem part1382109 : scan (.fork 59 deck) 1 7 4 f1382109 5 121020 112011 = true := by decide +kernel
theorem part1382110 : scan (.fork 59 deck) 1 7 4 f1382110 5 131020 112012 = true := by decide +kernel
theorem part1382115 : scan (.fork 59 deck) 1 7 4 f1382115 5 181020 112017 = true := by decide +kernel
theorem part72742 : scan (.fork 59 deck) 1 7 5 f72742 4 11020 11200 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1382098
  · apply takeCell
    · decide +kernel
    · exact part1382099
  · apply takeCell
    · decide +kernel
    · exact part1382100
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382107
  · apply takeCell
    · decide +kernel
    · exact part1382108
  · apply takeCell
    · decide +kernel
    · exact part1382109
  · apply takeCell
    · decide +kernel
    · exact part1382110
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382115
  · decide +kernel

theorem part72743 : scan (.fork 59 deck) 1 7 5 f72743 4 12020 11201 = true := by decide +kernel
theorem part72744 : scan (.fork 59 deck) 1 7 5 f72744 4 13020 11202 = true := by decide +kernel
theorem part72745 : scan (.fork 59 deck) 1 7 5 f72745 4 14020 11203 = true := by decide +kernel
theorem part72746 : scan (.fork 59 deck) 1 7 5 f72746 4 15020 11204 = true := by decide +kernel
theorem part72748 : scan (.fork 59 deck) 1 7 5 f72748 4 17020 11206 = true := by decide +kernel
theorem part1382231 : scan (.fork 59 deck) 1 7 4 f1382231 5 18020 112070 = true := by decide +kernel
theorem part1382240 : scan (.fork 59 deck) 1 7 4 f1382240 5 108020 112079 = true := by decide +kernel
theorem part1382242 : scan (.fork 59 deck) 1 7 4 f1382242 5 128020 112081 = true := by decide +kernel
theorem part1382246 : scan (.fork 59 deck) 1 7 4 f1382246 5 168020 112085 = true := by decide +kernel
theorem part72749 : scan (.fork 59 deck) 1 7 5 f72749 4 18020 11207 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1382231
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
    · exact part1382240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382242
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382246
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part72750 : scan (.fork 59 deck) 1 7 5 f72750 4 19020 11208 = true := by decide +kernel
theorem part3828 : scan (.fork 59 deck) 1 7 6 f3828 3 1020 1119 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part72732
  · apply takeCell
    · decide +kernel
    · exact part72733
  · apply takeCell
    · decide +kernel
    · exact part72734
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72736
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72738
  · apply takeCell
    · decide +kernel
    · exact part72739
  · apply takeCell
    · decide +kernel
    · exact part72740
  · apply takeCell
    · decide +kernel
    · exact part72741
  · apply takeCell
    · decide +kernel
    · exact part72742
  · apply takeCell
    · decide +kernel
    · exact part72743
  · apply takeCell
    · decide +kernel
    · exact part72744
  · apply takeCell
    · decide +kernel
    · exact part72745
  · apply takeCell
    · decide +kernel
    · exact part72746
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72748
  · apply takeCell
    · decide +kernel
    · exact part72749
  · apply takeCell
    · decide +kernel
    · exact part72750

theorem part72758 : scan (.fork 59 deck) 1 7 5 f72758 4 8120 11207 = true := by decide +kernel
theorem part72759 : scan (.fork 59 deck) 1 7 5 f72759 4 9120 11208 = true := by decide +kernel
theorem part1382442 : scan (.fork 59 deck) 1 7 4 f1382442 5 30120 112092 = true := by decide +kernel
theorem part1382443 : scan (.fork 59 deck) 1 7 4 f1382443 5 40120 112093 = true := by decide +kernel
theorem part1382447 : scan (.fork 59 deck) 1 7 4 f1382447 5 80120 112097 = true := by decide +kernel
theorem part1382449 : scan (.fork 59 deck) 1 7 4 f1382449 5 100120 112099 = true := by decide +kernel
theorem part1382450 : scan (.fork 59 deck) 1 7 4 f1382450 5 110120 112100 = true := by decide +kernel
theorem part72760 : scan (.fork 59 deck) 1 7 5 f72760 4 10120 11209 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382442
  · apply takeCell
    · decide +kernel
    · exact part1382443
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382447
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1382449
  · apply takeCell
    · decide +kernel
    · exact part1382450
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part72761 : scan (.fork 59 deck) 1 7 5 f72761 4 11120 11210 = true := by decide +kernel
theorem part72767 : scan (.fork 59 deck) 1 7 5 f72767 4 17120 11216 = true := by decide +kernel
theorem part72768 : scan (.fork 59 deck) 1 7 5 f72768 4 18120 11217 = true := by decide +kernel
theorem part72769 : scan (.fork 59 deck) 1 7 5 f72769 4 19120 11218 = true := by decide +kernel
theorem part3829 : scan (.fork 59 deck) 1 7 6 f3829 3 1120 1120 = true := by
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
    · exact part72758
  · apply takeCell
    · decide +kernel
    · exact part72759
  · apply takeCell
    · decide +kernel
    · exact part72760
  · apply takeCell
    · decide +kernel
    · exact part72761
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72767
  · apply takeCell
    · decide +kernel
    · exact part72768
  · apply takeCell
    · decide +kernel
    · exact part72769

theorem part72770 : scan (.fork 59 deck) 1 7 5 f72770 4 1220 11210 = true := by decide +kernel
theorem part72774 : scan (.fork 59 deck) 1 7 5 f72774 4 5220 11214 = true := by decide +kernel
theorem part72775 : scan (.fork 59 deck) 1 7 5 f72775 4 6220 11215 = true := by decide +kernel
theorem part72776 : scan (.fork 59 deck) 1 7 5 f72776 4 7220 11216 = true := by decide +kernel
theorem part3830 : scan (.fork 59 deck) 1 7 6 f3830 3 1220 1121 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part72770
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72774
  · apply takeCell
    · decide +kernel
    · exact part72775
  · apply takeCell
    · decide +kernel
    · exact part72776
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

theorem part72857 : scan (.fork 59 deck) 1 7 5 f72857 4 12620 11261 = true := by decide +kernel
theorem part72858 : scan (.fork 59 deck) 1 7 5 f72858 4 13620 11262 = true := by decide +kernel
theorem part72859 : scan (.fork 59 deck) 1 7 5 f72859 4 14620 11263 = true := by decide +kernel
theorem part72861 : scan (.fork 59 deck) 1 7 5 f72861 4 16620 11265 = true := by decide +kernel
theorem part72862 : scan (.fork 59 deck) 1 7 5 f72862 4 17620 11266 = true := by decide +kernel
theorem part72863 : scan (.fork 59 deck) 1 7 5 f72863 4 18620 11267 = true := by decide +kernel
theorem part3834 : scan (.fork 59 deck) 1 7 6 f3834 3 1620 1125 = true := by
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
    · exact part72857
  · apply takeCell
    · decide +kernel
    · exact part72858
  · apply takeCell
    · decide +kernel
    · exact part72859
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72861
  · apply takeCell
    · decide +kernel
    · exact part72862
  · apply takeCell
    · decide +kernel
    · exact part72863
  · decide +kernel

theorem part72869 : scan (.fork 59 deck) 1 7 5 f72869 4 5720 11264 = true := by decide +kernel
theorem part72870 : scan (.fork 59 deck) 1 7 5 f72870 4 6720 11265 = true := by decide +kernel
theorem part72871 : scan (.fork 59 deck) 1 7 5 f72871 4 7720 11266 = true := by decide +kernel
theorem part72872 : scan (.fork 59 deck) 1 7 5 f72872 4 8720 11267 = true := by decide +kernel
theorem part72877 : scan (.fork 59 deck) 1 7 5 f72877 4 13720 11272 = true := by decide +kernel
theorem part72878 : scan (.fork 59 deck) 1 7 5 f72878 4 14720 11273 = true := by decide +kernel
theorem part72879 : scan (.fork 59 deck) 1 7 5 f72879 4 15720 11274 = true := by decide +kernel
theorem part3835 : scan (.fork 59 deck) 1 7 6 f3835 3 1720 1126 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72869
  · apply takeCell
    · decide +kernel
    · exact part72870
  · apply takeCell
    · decide +kernel
    · exact part72871
  · apply takeCell
    · decide +kernel
    · exact part72872
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72877
  · apply takeCell
    · decide +kernel
    · exact part72878
  · apply takeCell
    · decide +kernel
    · exact part72879
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part72885 : scan (.fork 59 deck) 1 7 5 f72885 4 2820 11271 = true := by decide +kernel
theorem part72886 : scan (.fork 59 deck) 1 7 5 f72886 4 3820 11272 = true := by decide +kernel
theorem part72892 : scan (.fork 59 deck) 1 7 5 f72892 4 9820 11278 = true := by decide +kernel
theorem part72893 : scan (.fork 59 deck) 1 7 5 f72893 4 10820 11279 = true := by decide +kernel
theorem part72894 : scan (.fork 59 deck) 1 7 5 f72894 4 11820 11280 = true := by decide +kernel
theorem part72895 : scan (.fork 59 deck) 1 7 5 f72895 4 12820 11281 = true := by decide +kernel
theorem part72900 : scan (.fork 59 deck) 1 7 5 f72900 4 17820 11286 = true := by decide +kernel
theorem part72901 : scan (.fork 59 deck) 1 7 5 f72901 4 18820 11287 = true := by decide +kernel
theorem part72902 : scan (.fork 59 deck) 1 7 5 f72902 4 19820 11288 = true := by decide +kernel
theorem part3836 : scan (.fork 59 deck) 1 7 6 f3836 3 1820 1127 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72885
  · apply takeCell
    · decide +kernel
    · exact part72886
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72892
  · apply takeCell
    · decide +kernel
    · exact part72893
  · apply takeCell
    · decide +kernel
    · exact part72894
  · apply takeCell
    · decide +kernel
    · exact part72895
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72900
  · apply takeCell
    · decide +kernel
    · exact part72901
  · apply takeCell
    · decide +kernel
    · exact part72902

theorem part201 : scan (.fork 59 deck) 1 7 7 f201 2 120 111 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3819
  · apply takeCell
    · decide +kernel
    · exact part3820
  · apply takeCell
    · decide +kernel
    · exact part3821
  · apply takeCell
    · decide +kernel
    · exact part3822
  · apply takeCell
    · decide +kernel
    · exact part3823
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3826
  · apply takeCell
    · decide +kernel
    · exact part3827
  · apply takeCell
    · decide +kernel
    · exact part3828
  · apply takeCell
    · decide +kernel
    · exact part3829
  · apply takeCell
    · decide +kernel
    · exact part3830
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3834
  · apply takeCell
    · decide +kernel
    · exact part3835
  · apply takeCell
    · decide +kernel
    · exact part3836
  · decide +kernel

theorem part72998 : scan (.fork 59 deck) 1 7 5 f72998 4 530 11240 = true := by decide +kernel
theorem part72999 : scan (.fork 59 deck) 1 7 5 f72999 4 1530 11241 = true := by decide +kernel
theorem part73000 : scan (.fork 59 deck) 1 7 5 f73000 4 2530 11242 = true := by decide +kernel
theorem part73002 : scan (.fork 59 deck) 1 7 5 f73002 4 4530 11244 = true := by decide +kernel
theorem part73003 : scan (.fork 59 deck) 1 7 5 f73003 4 5530 11245 = true := by decide +kernel
theorem part73004 : scan (.fork 59 deck) 1 7 5 f73004 4 6530 11246 = true := by decide +kernel
theorem part73008 : scan (.fork 59 deck) 1 7 5 f73008 4 10530 11250 = true := by decide +kernel
theorem part73010 : scan (.fork 59 deck) 1 7 5 f73010 4 12530 11252 = true := by decide +kernel
theorem part73012 : scan (.fork 59 deck) 1 7 5 f73012 4 14530 11254 = true := by decide +kernel
theorem part73016 : scan (.fork 59 deck) 1 7 5 f73016 4 18530 11258 = true := by decide +kernel
theorem part3842 : scan (.fork 59 deck) 1 7 6 f3842 3 530 1124 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part72998
  · apply takeCell
    · decide +kernel
    · exact part72999
  · apply takeCell
    · decide +kernel
    · exact part73000
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73002
  · apply takeCell
    · decide +kernel
    · exact part73003
  · apply takeCell
    · decide +kernel
    · exact part73004
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73008
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73010
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73012
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73016

theorem part3843 : scan (.fork 59 deck) 1 7 6 f3843 3 630 1125 = true := by decide +kernel
theorem part73036 : scan (.fork 59 deck) 1 7 5 f73036 4 730 11260 = true := by decide +kernel
theorem part73044 : scan (.fork 59 deck) 1 7 5 f73044 4 8730 11268 = true := by decide +kernel
theorem part73045 : scan (.fork 59 deck) 1 7 5 f73045 4 9730 11269 = true := by decide +kernel
theorem part73046 : scan (.fork 59 deck) 1 7 5 f73046 4 10730 11270 = true := by decide +kernel
theorem part73053 : scan (.fork 59 deck) 1 7 5 f73053 4 17730 11277 = true := by decide +kernel
theorem part73054 : scan (.fork 59 deck) 1 7 5 f73054 4 18730 11278 = true := by decide +kernel
theorem part3844 : scan (.fork 59 deck) 1 7 6 f3844 3 730 1126 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73036
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73044
  · apply takeCell
    · decide +kernel
    · exact part73045
  · apply takeCell
    · decide +kernel
    · exact part73046
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73053
  · apply takeCell
    · decide +kernel
    · exact part73054

theorem part73058 : scan (.fork 59 deck) 1 7 5 f73058 4 3830 11273 = true := by decide +kernel
theorem part73060 : scan (.fork 59 deck) 1 7 5 f73060 4 5830 11275 = true := by decide +kernel
theorem part73061 : scan (.fork 59 deck) 1 7 5 f73061 4 6830 11276 = true := by decide +kernel
theorem part73066 : scan (.fork 59 deck) 1 7 5 f73066 4 11830 11281 = true := by decide +kernel
theorem part73067 : scan (.fork 59 deck) 1 7 5 f73067 4 12830 11282 = true := by decide +kernel
theorem part73068 : scan (.fork 59 deck) 1 7 5 f73068 4 13830 11283 = true := by decide +kernel
theorem part73070 : scan (.fork 59 deck) 1 7 5 f73070 4 15830 11285 = true := by decide +kernel
theorem part3845 : scan (.fork 59 deck) 1 7 6 f3845 3 830 1127 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73058
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73060
  · apply takeCell
    · decide +kernel
    · exact part73061
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73066
  · apply takeCell
    · decide +kernel
    · exact part73067
  · apply takeCell
    · decide +kernel
    · exact part73068
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73070
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73074 : scan (.fork 59 deck) 1 7 5 f73074 4 930 11280 = true := by decide +kernel
theorem part73076 : scan (.fork 59 deck) 1 7 5 f73076 4 2930 11282 = true := by decide +kernel
theorem part73078 : scan (.fork 59 deck) 1 7 5 f73078 4 4930 11284 = true := by decide +kernel
theorem part73086 : scan (.fork 59 deck) 1 7 5 f73086 4 12930 11292 = true := by decide +kernel
theorem part73087 : scan (.fork 59 deck) 1 7 5 f73087 4 13930 11293 = true := by decide +kernel
theorem part73088 : scan (.fork 59 deck) 1 7 5 f73088 4 14930 11294 = true := by decide +kernel
theorem part3846 : scan (.fork 59 deck) 1 7 6 f3846 3 930 1128 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73074
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73076
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73078
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73086
  · apply takeCell
    · decide +kernel
    · exact part73087
  · apply takeCell
    · decide +kernel
    · exact part73088
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3847 : scan (.fork 59 deck) 1 7 6 f3847 3 1030 1129 = true := by decide +kernel
theorem part3848 : scan (.fork 59 deck) 1 7 6 f3848 3 1130 1130 = true := by decide +kernel
theorem part3849 : scan (.fork 59 deck) 1 7 6 f3849 3 1230 1131 = true := by decide +kernel
theorem part73159 : scan (.fork 59 deck) 1 7 5 f73159 4 10330 11329 = true := by decide +kernel
theorem part73160 : scan (.fork 59 deck) 1 7 5 f73160 4 11330 11330 = true := by decide +kernel
theorem part73162 : scan (.fork 59 deck) 1 7 5 f73162 4 13330 11332 = true := by decide +kernel
theorem part73163 : scan (.fork 59 deck) 1 7 5 f73163 4 14330 11333 = true := by decide +kernel
theorem part73164 : scan (.fork 59 deck) 1 7 5 f73164 4 15330 11334 = true := by decide +kernel
theorem part73165 : scan (.fork 59 deck) 1 7 5 f73165 4 16330 11335 = true := by decide +kernel
theorem part73166 : scan (.fork 59 deck) 1 7 5 f73166 4 17330 11336 = true := by decide +kernel
theorem part73168 : scan (.fork 59 deck) 1 7 5 f73168 4 19330 11338 = true := by decide +kernel
theorem part3850 : scan (.fork 59 deck) 1 7 6 f3850 3 1330 1132 = true := by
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
    · exact part73159
  · apply takeCell
    · decide +kernel
    · exact part73160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73162
  · apply takeCell
    · decide +kernel
    · exact part73163
  · apply takeCell
    · decide +kernel
    · exact part73164
  · apply takeCell
    · decide +kernel
    · exact part73165
  · apply takeCell
    · decide +kernel
    · exact part73166
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73168

theorem part73169 : scan (.fork 59 deck) 1 7 5 f73169 4 1430 11330 = true := by decide +kernel
theorem part73170 : scan (.fork 59 deck) 1 7 5 f73170 4 2430 11331 = true := by decide +kernel
theorem part73171 : scan (.fork 59 deck) 1 7 5 f73171 4 3430 11332 = true := by decide +kernel
theorem part73172 : scan (.fork 59 deck) 1 7 5 f73172 4 4430 11333 = true := by decide +kernel
theorem part73173 : scan (.fork 59 deck) 1 7 5 f73173 4 5430 11334 = true := by decide +kernel
theorem part73174 : scan (.fork 59 deck) 1 7 5 f73174 4 6430 11335 = true := by decide +kernel
theorem part73178 : scan (.fork 59 deck) 1 7 5 f73178 4 10430 11339 = true := by decide +kernel
theorem part73179 : scan (.fork 59 deck) 1 7 5 f73179 4 11430 11340 = true := by decide +kernel
theorem part73180 : scan (.fork 59 deck) 1 7 5 f73180 4 12430 11341 = true := by decide +kernel
theorem part3851 : scan (.fork 59 deck) 1 7 6 f3851 3 1430 1133 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73169
  · apply takeCell
    · decide +kernel
    · exact part73170
  · apply takeCell
    · decide +kernel
    · exact part73171
  · apply takeCell
    · decide +kernel
    · exact part73172
  · apply takeCell
    · decide +kernel
    · exact part73173
  · apply takeCell
    · decide +kernel
    · exact part73174
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73178
  · apply takeCell
    · decide +kernel
    · exact part73179
  · apply takeCell
    · decide +kernel
    · exact part73180
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73188 : scan (.fork 59 deck) 1 7 5 f73188 4 1530 11340 = true := by decide +kernel
theorem part73189 : scan (.fork 59 deck) 1 7 5 f73189 4 2530 11341 = true := by decide +kernel
theorem part73194 : scan (.fork 59 deck) 1 7 5 f73194 4 7530 11346 = true := by decide +kernel
theorem part73196 : scan (.fork 59 deck) 1 7 5 f73196 4 9530 11348 = true := by decide +kernel
theorem part73197 : scan (.fork 59 deck) 1 7 5 f73197 4 10530 11349 = true := by decide +kernel
theorem part73198 : scan (.fork 59 deck) 1 7 5 f73198 4 11530 11350 = true := by decide +kernel
theorem part73200 : scan (.fork 59 deck) 1 7 5 f73200 4 13530 11352 = true := by decide +kernel
theorem part73202 : scan (.fork 59 deck) 1 7 5 f73202 4 15530 11354 = true := by decide +kernel
theorem part73204 : scan (.fork 59 deck) 1 7 5 f73204 4 17530 11356 = true := by decide +kernel
theorem part73206 : scan (.fork 59 deck) 1 7 5 f73206 4 19530 11358 = true := by decide +kernel
theorem part3852 : scan (.fork 59 deck) 1 7 6 f3852 3 1530 1134 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73188
  · apply takeCell
    · decide +kernel
    · exact part73189
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73194
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73196
  · apply takeCell
    · decide +kernel
    · exact part73197
  · apply takeCell
    · decide +kernel
    · exact part73198
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73202
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73204
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73206

theorem part73209 : scan (.fork 59 deck) 1 7 5 f73209 4 3630 11352 = true := by decide +kernel
theorem part73210 : scan (.fork 59 deck) 1 7 5 f73210 4 4630 11353 = true := by decide +kernel
theorem part73211 : scan (.fork 59 deck) 1 7 5 f73211 4 5630 11354 = true := by decide +kernel
theorem part73212 : scan (.fork 59 deck) 1 7 5 f73212 4 6630 11355 = true := by decide +kernel
theorem part73216 : scan (.fork 59 deck) 1 7 5 f73216 4 10630 11359 = true := by decide +kernel
theorem part73218 : scan (.fork 59 deck) 1 7 5 f73218 4 12630 11361 = true := by decide +kernel
theorem part73221 : scan (.fork 59 deck) 1 7 5 f73221 4 15630 11364 = true := by decide +kernel
theorem part3853 : scan (.fork 59 deck) 1 7 6 f3853 3 1630 1135 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73209
  · apply takeCell
    · decide +kernel
    · exact part73210
  · apply takeCell
    · decide +kernel
    · exact part73211
  · apply takeCell
    · decide +kernel
    · exact part73212
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73216
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73218
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73221
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73226 : scan (.fork 59 deck) 1 7 5 f73226 4 1730 11360 = true := by decide +kernel
theorem part73228 : scan (.fork 59 deck) 1 7 5 f73228 4 3730 11362 = true := by decide +kernel
theorem part73229 : scan (.fork 59 deck) 1 7 5 f73229 4 4730 11363 = true := by decide +kernel
theorem part73236 : scan (.fork 59 deck) 1 7 5 f73236 4 11730 11370 = true := by decide +kernel
theorem part73238 : scan (.fork 59 deck) 1 7 5 f73238 4 13730 11372 = true := by decide +kernel
theorem part73239 : scan (.fork 59 deck) 1 7 5 f73239 4 14730 11373 = true := by decide +kernel
theorem part73240 : scan (.fork 59 deck) 1 7 5 f73240 4 15730 11374 = true := by decide +kernel
theorem part73241 : scan (.fork 59 deck) 1 7 5 f73241 4 16730 11375 = true := by decide +kernel
theorem part3854 : scan (.fork 59 deck) 1 7 6 f3854 3 1730 1136 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73226
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73228
  · apply takeCell
    · decide +kernel
    · exact part73229
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73236
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73238
  · apply takeCell
    · decide +kernel
    · exact part73239
  · apply takeCell
    · decide +kernel
    · exact part73240
  · apply takeCell
    · decide +kernel
    · exact part73241
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3855 : scan (.fork 59 deck) 1 7 6 f3855 3 1830 1137 = true := by decide +kernel
theorem part73268 : scan (.fork 59 deck) 1 7 5 f73268 4 5930 11384 = true := by decide +kernel
theorem part73270 : scan (.fork 59 deck) 1 7 5 f73270 4 7930 11386 = true := by decide +kernel
theorem part73271 : scan (.fork 59 deck) 1 7 5 f73271 4 8930 11387 = true := by decide +kernel
theorem part73272 : scan (.fork 59 deck) 1 7 5 f73272 4 9930 11388 = true := by decide +kernel
theorem part73276 : scan (.fork 59 deck) 1 7 5 f73276 4 13930 11392 = true := by decide +kernel
theorem part73277 : scan (.fork 59 deck) 1 7 5 f73277 4 14930 11393 = true := by decide +kernel
theorem part73278 : scan (.fork 59 deck) 1 7 5 f73278 4 15930 11394 = true := by decide +kernel
theorem part73280 : scan (.fork 59 deck) 1 7 5 f73280 4 17930 11396 = true := by decide +kernel
theorem part73282 : scan (.fork 59 deck) 1 7 5 f73282 4 19930 11398 = true := by decide +kernel
theorem part3856 : scan (.fork 59 deck) 1 7 6 f3856 3 1930 1138 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73268
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73270
  · apply takeCell
    · decide +kernel
    · exact part73271
  · apply takeCell
    · decide +kernel
    · exact part73272
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73276
  · apply takeCell
    · decide +kernel
    · exact part73277
  · apply takeCell
    · decide +kernel
    · exact part73278
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73282

theorem part202 : scan (.fork 59 deck) 1 7 7 f202 2 130 112 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3842
  · apply takeCell
    · decide +kernel
    · exact part3843
  · apply takeCell
    · decide +kernel
    · exact part3844
  · apply takeCell
    · decide +kernel
    · exact part3845
  · apply takeCell
    · decide +kernel
    · exact part3846
  · apply takeCell
    · decide +kernel
    · exact part3847
  · apply takeCell
    · decide +kernel
    · exact part3848
  · apply takeCell
    · decide +kernel
    · exact part3849
  · apply takeCell
    · decide +kernel
    · exact part3850
  · apply takeCell
    · decide +kernel
    · exact part3851
  · apply takeCell
    · decide +kernel
    · exact part3852
  · apply takeCell
    · decide +kernel
    · exact part3853
  · apply takeCell
    · decide +kernel
    · exact part3854
  · apply takeCell
    · decide +kernel
    · exact part3855
  · apply takeCell
    · decide +kernel
    · exact part3856

theorem part3857 : scan (.fork 59 deck) 1 7 6 f3857 3 140 1130 = true := by decide +kernel
theorem part73302 : scan (.fork 59 deck) 1 7 5 f73302 4 240 11310 = true := by decide +kernel
theorem part73306 : scan (.fork 59 deck) 1 7 5 f73306 4 4240 11314 = true := by decide +kernel
theorem part73307 : scan (.fork 59 deck) 1 7 5 f73307 4 5240 11315 = true := by decide +kernel
theorem part73308 : scan (.fork 59 deck) 1 7 5 f73308 4 6240 11316 = true := by decide +kernel
theorem part73311 : scan (.fork 59 deck) 1 7 5 f73311 4 9240 11319 = true := by decide +kernel
theorem part73312 : scan (.fork 59 deck) 1 7 5 f73312 4 10240 11320 = true := by decide +kernel
theorem part73313 : scan (.fork 59 deck) 1 7 5 f73313 4 11240 11321 = true := by decide +kernel
theorem part73314 : scan (.fork 59 deck) 1 7 5 f73314 4 12240 11322 = true := by decide +kernel
theorem part73315 : scan (.fork 59 deck) 1 7 5 f73315 4 13240 11323 = true := by decide +kernel
theorem part3858 : scan (.fork 59 deck) 1 7 6 f3858 3 240 1131 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73302
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73306
  · apply takeCell
    · decide +kernel
    · exact part73307
  · apply takeCell
    · decide +kernel
    · exact part73308
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73311
  · apply takeCell
    · decide +kernel
    · exact part73312
  · apply takeCell
    · decide +kernel
    · exact part73313
  · apply takeCell
    · decide +kernel
    · exact part73314
  · apply takeCell
    · decide +kernel
    · exact part73315
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73328 : scan (.fork 59 deck) 1 7 5 f73328 4 7340 11327 = true := by decide +kernel
theorem part73329 : scan (.fork 59 deck) 1 7 5 f73329 4 8340 11328 = true := by decide +kernel
theorem part73330 : scan (.fork 59 deck) 1 7 5 f73330 4 9340 11329 = true := by decide +kernel
theorem part73336 : scan (.fork 59 deck) 1 7 5 f73336 4 15340 11335 = true := by decide +kernel
theorem part73337 : scan (.fork 59 deck) 1 7 5 f73337 4 16340 11336 = true := by decide +kernel
theorem part73338 : scan (.fork 59 deck) 1 7 5 f73338 4 17340 11337 = true := by decide +kernel
theorem part73339 : scan (.fork 59 deck) 1 7 5 f73339 4 18340 11338 = true := by decide +kernel
theorem part3859 : scan (.fork 59 deck) 1 7 6 f3859 3 340 1132 = true := by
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
    · exact part73328
  · apply takeCell
    · decide +kernel
    · exact part73329
  · apply takeCell
    · decide +kernel
    · exact part73330
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73336
  · apply takeCell
    · decide +kernel
    · exact part73337
  · apply takeCell
    · decide +kernel
    · exact part73338
  · apply takeCell
    · decide +kernel
    · exact part73339

theorem part73343 : scan (.fork 59 deck) 1 7 5 f73343 4 3440 11333 = true := by decide +kernel
theorem part1393536 : scan (.fork 59 deck) 1 7 4 f1393536 5 4440 113340 = true := by decide +kernel
theorem part1393538 : scan (.fork 59 deck) 1 7 4 f1393538 5 24440 113342 = true := by decide +kernel
theorem part1393539 : scan (.fork 59 deck) 1 7 4 f1393539 5 34440 113343 = true := by decide +kernel
theorem part1393540 : scan (.fork 59 deck) 1 7 4 f1393540 5 44440 113344 = true := by decide +kernel
theorem part1393541 : scan (.fork 59 deck) 1 7 4 f1393541 5 54440 113345 = true := by decide +kernel
theorem part1393548 : scan (.fork 59 deck) 1 7 4 f1393548 5 124440 113352 = true := by decide +kernel
theorem part1393549 : scan (.fork 59 deck) 1 7 4 f1393549 5 134440 113353 = true := by decide +kernel
theorem part73344 : scan (.fork 59 deck) 1 7 5 f73344 4 4440 11334 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1393536
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1393538
  · apply takeCell
    · decide +kernel
    · exact part1393539
  · apply takeCell
    · decide +kernel
    · exact part1393540
  · apply takeCell
    · decide +kernel
    · exact part1393541
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1393548
  · apply takeCell
    · decide +kernel
    · exact part1393549
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1393556 : scan (.fork 59 deck) 1 7 4 f1393556 5 15440 113351 = true := by decide +kernel
theorem part1393557 : scan (.fork 59 deck) 1 7 4 f1393557 5 25440 113352 = true := by decide +kernel
theorem part1393563 : scan (.fork 59 deck) 1 7 4 f1393563 5 85440 113358 = true := by decide +kernel
theorem part1393566 : scan (.fork 59 deck) 1 7 4 f1393566 5 115440 113361 = true := by decide +kernel
theorem part1393572 : scan (.fork 59 deck) 1 7 4 f1393572 5 175440 113367 = true := by decide +kernel
theorem part1393573 : scan (.fork 59 deck) 1 7 4 f1393573 5 185440 113368 = true := by decide +kernel
theorem part73345 : scan (.fork 59 deck) 1 7 5 f73345 4 5440 11335 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1393556
  · apply takeCell
    · decide +kernel
    · exact part1393557
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1393563
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1393566
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1393572
  · apply takeCell
    · decide +kernel
    · exact part1393573

theorem part73346 : scan (.fork 59 deck) 1 7 5 f73346 4 6440 11336 = true := by decide +kernel
theorem part73351 : scan (.fork 59 deck) 1 7 5 f73351 4 11440 11341 = true := by decide +kernel
theorem part73352 : scan (.fork 59 deck) 1 7 5 f73352 4 12440 11342 = true := by decide +kernel
theorem part73353 : scan (.fork 59 deck) 1 7 5 f73353 4 13440 11343 = true := by decide +kernel
theorem part73354 : scan (.fork 59 deck) 1 7 5 f73354 4 14440 11344 = true := by decide +kernel
theorem part73355 : scan (.fork 59 deck) 1 7 5 f73355 4 15440 11345 = true := by decide +kernel
theorem part3860 : scan (.fork 59 deck) 1 7 6 f3860 3 440 1133 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73343
  · apply takeCell
    · decide +kernel
    · exact part73344
  · apply takeCell
    · decide +kernel
    · exact part73345
  · apply takeCell
    · decide +kernel
    · exact part73346
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73351
  · apply takeCell
    · decide +kernel
    · exact part73352
  · apply takeCell
    · decide +kernel
    · exact part73353
  · apply takeCell
    · decide +kernel
    · exact part73354
  · apply takeCell
    · decide +kernel
    · exact part73355
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73360 : scan (.fork 59 deck) 1 7 5 f73360 4 1540 11341 = true := by decide +kernel
theorem part73361 : scan (.fork 59 deck) 1 7 5 f73361 4 2540 11342 = true := by decide +kernel
theorem part73362 : scan (.fork 59 deck) 1 7 5 f73362 4 3540 11343 = true := by decide +kernel
theorem part73363 : scan (.fork 59 deck) 1 7 5 f73363 4 4540 11344 = true := by decide +kernel
theorem part73368 : scan (.fork 59 deck) 1 7 5 f73368 4 9540 11349 = true := by decide +kernel
theorem part73369 : scan (.fork 59 deck) 1 7 5 f73369 4 10540 11350 = true := by decide +kernel
theorem part73370 : scan (.fork 59 deck) 1 7 5 f73370 4 11540 11351 = true := by decide +kernel
theorem part73371 : scan (.fork 59 deck) 1 7 5 f73371 4 12540 11352 = true := by decide +kernel
theorem part73377 : scan (.fork 59 deck) 1 7 5 f73377 4 18540 11358 = true := by decide +kernel
theorem part3861 : scan (.fork 59 deck) 1 7 6 f3861 3 540 1134 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73360
  · apply takeCell
    · decide +kernel
    · exact part73361
  · apply takeCell
    · decide +kernel
    · exact part73362
  · apply takeCell
    · decide +kernel
    · exact part73363
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73368
  · apply takeCell
    · decide +kernel
    · exact part73369
  · apply takeCell
    · decide +kernel
    · exact part73370
  · apply takeCell
    · decide +kernel
    · exact part73371
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73377

theorem part73378 : scan (.fork 59 deck) 1 7 5 f73378 4 640 11350 = true := by decide +kernel
theorem part73379 : scan (.fork 59 deck) 1 7 5 f73379 4 1640 11351 = true := by decide +kernel
theorem part73380 : scan (.fork 59 deck) 1 7 5 f73380 4 2640 11352 = true := by decide +kernel
theorem part73381 : scan (.fork 59 deck) 1 7 5 f73381 4 3640 11353 = true := by decide +kernel
theorem part73382 : scan (.fork 59 deck) 1 7 5 f73382 4 4640 11354 = true := by decide +kernel
theorem part3862 : scan (.fork 59 deck) 1 7 6 f3862 3 640 1135 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73378
  · apply takeCell
    · decide +kernel
    · exact part73379
  · apply takeCell
    · decide +kernel
    · exact part73380
  · apply takeCell
    · decide +kernel
    · exact part73381
  · apply takeCell
    · decide +kernel
    · exact part73382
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

theorem part3864 : scan (.fork 59 deck) 1 7 6 f3864 3 840 1137 = true := by decide +kernel
theorem part73456 : scan (.fork 59 deck) 1 7 5 f73456 4 3040 11392 = true := by decide +kernel
theorem part73458 : scan (.fork 59 deck) 1 7 5 f73458 4 5040 11394 = true := by decide +kernel
theorem part73465 : scan (.fork 59 deck) 1 7 5 f73465 4 12040 11401 = true := by decide +kernel
theorem part73466 : scan (.fork 59 deck) 1 7 5 f73466 4 13040 11402 = true := by decide +kernel
theorem part73467 : scan (.fork 59 deck) 1 7 5 f73467 4 14040 11403 = true := by decide +kernel
theorem part73468 : scan (.fork 59 deck) 1 7 5 f73468 4 15040 11404 = true := by decide +kernel
theorem part73469 : scan (.fork 59 deck) 1 7 5 f73469 4 16040 11405 = true := by decide +kernel
theorem part73470 : scan (.fork 59 deck) 1 7 5 f73470 4 17040 11406 = true := by decide +kernel
theorem part73471 : scan (.fork 59 deck) 1 7 5 f73471 4 18040 11407 = true := by decide +kernel
theorem part3866 : scan (.fork 59 deck) 1 7 6 f3866 3 1040 1139 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73456
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73458
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73465
  · apply takeCell
    · decide +kernel
    · exact part73466
  · apply takeCell
    · decide +kernel
    · exact part73467
  · apply takeCell
    · decide +kernel
    · exact part73468
  · apply takeCell
    · decide +kernel
    · exact part73469
  · apply takeCell
    · decide +kernel
    · exact part73470
  · apply takeCell
    · decide +kernel
    · exact part73471
  · decide +kernel

theorem part73474 : scan (.fork 59 deck) 1 7 5 f73474 4 2140 11401 = true := by decide +kernel
theorem part73479 : scan (.fork 59 deck) 1 7 5 f73479 4 7140 11406 = true := by decide +kernel
theorem part73480 : scan (.fork 59 deck) 1 7 5 f73480 4 8140 11407 = true := by decide +kernel
theorem part73482 : scan (.fork 59 deck) 1 7 5 f73482 4 10140 11409 = true := by decide +kernel
theorem part73483 : scan (.fork 59 deck) 1 7 5 f73483 4 11140 11410 = true := by decide +kernel
theorem part73487 : scan (.fork 59 deck) 1 7 5 f73487 4 15140 11414 = true := by decide +kernel
theorem part73488 : scan (.fork 59 deck) 1 7 5 f73488 4 16140 11415 = true := by decide +kernel
theorem part73489 : scan (.fork 59 deck) 1 7 5 f73489 4 17140 11416 = true := by decide +kernel
theorem part3867 : scan (.fork 59 deck) 1 7 6 f3867 3 1140 1140 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73474
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73479
  · apply takeCell
    · decide +kernel
    · exact part73480
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73482
  · apply takeCell
    · decide +kernel
    · exact part73483
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73487
  · apply takeCell
    · decide +kernel
    · exact part73488
  · apply takeCell
    · decide +kernel
    · exact part73489
  · decide +kernel
  · decide +kernel

theorem part73494 : scan (.fork 59 deck) 1 7 5 f73494 4 3240 11412 = true := by decide +kernel
theorem part73495 : scan (.fork 59 deck) 1 7 5 f73495 4 4240 11413 = true := by decide +kernel
theorem part73496 : scan (.fork 59 deck) 1 7 5 f73496 4 5240 11414 = true := by decide +kernel
theorem part73497 : scan (.fork 59 deck) 1 7 5 f73497 4 6240 11415 = true := by decide +kernel
theorem part73498 : scan (.fork 59 deck) 1 7 5 f73498 4 7240 11416 = true := by decide +kernel
theorem part73503 : scan (.fork 59 deck) 1 7 5 f73503 4 12240 11421 = true := by decide +kernel
theorem part73504 : scan (.fork 59 deck) 1 7 5 f73504 4 13240 11422 = true := by decide +kernel
theorem part73505 : scan (.fork 59 deck) 1 7 5 f73505 4 14240 11423 = true := by decide +kernel
theorem part73506 : scan (.fork 59 deck) 1 7 5 f73506 4 15240 11424 = true := by decide +kernel
theorem part73507 : scan (.fork 59 deck) 1 7 5 f73507 4 16240 11425 = true := by decide +kernel
theorem part3868 : scan (.fork 59 deck) 1 7 6 f3868 3 1240 1141 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73494
  · apply takeCell
    · decide +kernel
    · exact part73495
  · apply takeCell
    · decide +kernel
    · exact part73496
  · apply takeCell
    · decide +kernel
    · exact part73497
  · apply takeCell
    · decide +kernel
    · exact part73498
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73503
  · apply takeCell
    · decide +kernel
    · exact part73504
  · apply takeCell
    · decide +kernel
    · exact part73505
  · apply takeCell
    · decide +kernel
    · exact part73506
  · apply takeCell
    · decide +kernel
    · exact part73507
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73513 : scan (.fork 59 deck) 1 7 5 f73513 4 3340 11422 = true := by decide +kernel
theorem part73514 : scan (.fork 59 deck) 1 7 5 f73514 4 4340 11423 = true := by decide +kernel
theorem part73520 : scan (.fork 59 deck) 1 7 5 f73520 4 10340 11429 = true := by decide +kernel
theorem part73521 : scan (.fork 59 deck) 1 7 5 f73521 4 11340 11430 = true := by decide +kernel
theorem part1396919 : scan (.fork 59 deck) 1 7 4 f1396919 5 22340 114311 = true := by decide +kernel
theorem part1396920 : scan (.fork 59 deck) 1 7 4 f1396920 5 32340 114312 = true := by decide +kernel
theorem part1396921 : scan (.fork 59 deck) 1 7 4 f1396921 5 42340 114313 = true := by decide +kernel
theorem part1396922 : scan (.fork 59 deck) 1 7 4 f1396922 5 52340 114314 = true := by decide +kernel
theorem part1396927 : scan (.fork 59 deck) 1 7 4 f1396927 5 102340 114319 = true := by decide +kernel
theorem part73522 : scan (.fork 59 deck) 1 7 5 f73522 4 12340 11431 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1396919
  · apply takeCell
    · decide +kernel
    · exact part1396920
  · apply takeCell
    · decide +kernel
    · exact part1396921
  · apply takeCell
    · decide +kernel
    · exact part1396922
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1396927
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73523 : scan (.fork 59 deck) 1 7 5 f73523 4 13340 11432 = true := by decide +kernel
theorem part3869 : scan (.fork 59 deck) 1 7 6 f3869 3 1340 1142 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73513
  · apply takeCell
    · decide +kernel
    · exact part73514
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73520
  · apply takeCell
    · decide +kernel
    · exact part73521
  · apply takeCell
    · decide +kernel
    · exact part73522
  · apply takeCell
    · decide +kernel
    · exact part73523
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3870 : scan (.fork 59 deck) 1 7 6 f3870 3 1440 1143 = true := by decide +kernel
theorem part203 : scan (.fork 59 deck) 1 7 7 f203 2 140 113 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3857
  · apply takeCell
    · decide +kernel
    · exact part3858
  · apply takeCell
    · decide +kernel
    · exact part3859
  · apply takeCell
    · decide +kernel
    · exact part3860
  · apply takeCell
    · decide +kernel
    · exact part3861
  · apply takeCell
    · decide +kernel
    · exact part3862
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3864
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3866
  · apply takeCell
    · decide +kernel
    · exact part3867
  · apply takeCell
    · decide +kernel
    · exact part3868
  · apply takeCell
    · decide +kernel
    · exact part3869
  · apply takeCell
    · decide +kernel
    · exact part3870
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1399236 : scan (.fork 59 deck) 1 7 4 f1399236 5 150 114000 = true := by decide +kernel
theorem part1399237 : scan (.fork 59 deck) 1 7 4 f1399237 5 10150 114001 = true := by decide +kernel
theorem part1399242 : scan (.fork 59 deck) 1 7 4 f1399242 5 60150 114006 = true := by decide +kernel
theorem part1399246 : scan (.fork 59 deck) 1 7 4 f1399246 5 100150 114010 = true := by decide +kernel
theorem part1399251 : scan (.fork 59 deck) 1 7 4 f1399251 5 150150 114015 = true := by decide +kernel
theorem part73644 : scan (.fork 59 deck) 1 7 5 f73644 4 150 11400 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1399236
  · apply takeCell
    · decide +kernel
    · exact part1399237
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1399242
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1399246
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1399251
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73645 : scan (.fork 59 deck) 1 7 5 f73645 4 1150 11401 = true := by decide +kernel
theorem part73646 : scan (.fork 59 deck) 1 7 5 f73646 4 2150 11402 = true := by decide +kernel
theorem part73647 : scan (.fork 59 deck) 1 7 5 f73647 4 3150 11403 = true := by decide +kernel
theorem part73648 : scan (.fork 59 deck) 1 7 5 f73648 4 4150 11404 = true := by decide +kernel
theorem part73653 : scan (.fork 59 deck) 1 7 5 f73653 4 9150 11409 = true := by decide +kernel
theorem part73654 : scan (.fork 59 deck) 1 7 5 f73654 4 10150 11410 = true := by decide +kernel
theorem part73655 : scan (.fork 59 deck) 1 7 5 f73655 4 11150 11411 = true := by decide +kernel
theorem part73656 : scan (.fork 59 deck) 1 7 5 f73656 4 12150 11412 = true := by decide +kernel
theorem part73659 : scan (.fork 59 deck) 1 7 5 f73659 4 15150 11415 = true := by decide +kernel
theorem part73660 : scan (.fork 59 deck) 1 7 5 f73660 4 16150 11416 = true := by decide +kernel
theorem part73662 : scan (.fork 59 deck) 1 7 5 f73662 4 18150 11418 = true := by decide +kernel
theorem part3876 : scan (.fork 59 deck) 1 7 6 f3876 3 150 1140 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73644
  · apply takeCell
    · decide +kernel
    · exact part73645
  · apply takeCell
    · decide +kernel
    · exact part73646
  · apply takeCell
    · decide +kernel
    · exact part73647
  · apply takeCell
    · decide +kernel
    · exact part73648
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73653
  · apply takeCell
    · decide +kernel
    · exact part73654
  · apply takeCell
    · decide +kernel
    · exact part73655
  · apply takeCell
    · decide +kernel
    · exact part73656
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73659
  · apply takeCell
    · decide +kernel
    · exact part73660
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73662

theorem part73663 : scan (.fork 59 deck) 1 7 5 f73663 4 250 11410 = true := by decide +kernel
theorem part73669 : scan (.fork 59 deck) 1 7 5 f73669 4 6250 11416 = true := by decide +kernel
theorem part73671 : scan (.fork 59 deck) 1 7 5 f73671 4 8250 11418 = true := by decide +kernel
theorem part73677 : scan (.fork 59 deck) 1 7 5 f73677 4 14250 11424 = true := by decide +kernel
theorem part73678 : scan (.fork 59 deck) 1 7 5 f73678 4 15250 11425 = true := by decide +kernel
theorem part73679 : scan (.fork 59 deck) 1 7 5 f73679 4 16250 11426 = true := by decide +kernel
theorem part73680 : scan (.fork 59 deck) 1 7 5 f73680 4 17250 11427 = true := by decide +kernel
theorem part3877 : scan (.fork 59 deck) 1 7 6 f3877 3 250 1141 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73663
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73669
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73671
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73677
  · apply takeCell
    · decide +kernel
    · exact part73678
  · apply takeCell
    · decide +kernel
    · exact part73679
  · apply takeCell
    · decide +kernel
    · exact part73680
  · decide +kernel

theorem part73688 : scan (.fork 59 deck) 1 7 5 f73688 4 6350 11426 = true := by decide +kernel
theorem part73689 : scan (.fork 59 deck) 1 7 5 f73689 4 7350 11427 = true := by decide +kernel
theorem part73690 : scan (.fork 59 deck) 1 7 5 f73690 4 8350 11428 = true := by decide +kernel
theorem part73692 : scan (.fork 59 deck) 1 7 5 f73692 4 10350 11430 = true := by decide +kernel
theorem part73696 : scan (.fork 59 deck) 1 7 5 f73696 4 14350 11434 = true := by decide +kernel
theorem part73698 : scan (.fork 59 deck) 1 7 5 f73698 4 16350 11436 = true := by decide +kernel
theorem part73700 : scan (.fork 59 deck) 1 7 5 f73700 4 18350 11438 = true := by decide +kernel
theorem part3878 : scan (.fork 59 deck) 1 7 6 f3878 3 350 1142 = true := by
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
    · exact part73688
  · apply takeCell
    · decide +kernel
    · exact part73689
  · apply takeCell
    · decide +kernel
    · exact part73690
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73692
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73696
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73698
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73700

theorem part73704 : scan (.fork 59 deck) 1 7 5 f73704 4 3450 11433 = true := by decide +kernel
theorem part73705 : scan (.fork 59 deck) 1 7 5 f73705 4 4450 11434 = true := by decide +kernel
theorem part73706 : scan (.fork 59 deck) 1 7 5 f73706 4 5450 11435 = true := by decide +kernel
theorem part73712 : scan (.fork 59 deck) 1 7 5 f73712 4 11450 11441 = true := by decide +kernel
theorem part73714 : scan (.fork 59 deck) 1 7 5 f73714 4 13450 11443 = true := by decide +kernel
theorem part73715 : scan (.fork 59 deck) 1 7 5 f73715 4 14450 11444 = true := by decide +kernel
theorem part73716 : scan (.fork 59 deck) 1 7 5 f73716 4 15450 11445 = true := by decide +kernel
theorem part3879 : scan (.fork 59 deck) 1 7 6 f3879 3 450 1143 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73704
  · apply takeCell
    · decide +kernel
    · exact part73705
  · apply takeCell
    · decide +kernel
    · exact part73706
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73712
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73714
  · apply takeCell
    · decide +kernel
    · exact part73715
  · apply takeCell
    · decide +kernel
    · exact part73716
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73720 : scan (.fork 59 deck) 1 7 5 f73720 4 550 11440 = true := by decide +kernel
theorem part73722 : scan (.fork 59 deck) 1 7 5 f73722 4 2550 11442 = true := by decide +kernel
theorem part73724 : scan (.fork 59 deck) 1 7 5 f73724 4 4550 11444 = true := by decide +kernel
theorem part73725 : scan (.fork 59 deck) 1 7 5 f73725 4 5550 11445 = true := by decide +kernel
theorem part73726 : scan (.fork 59 deck) 1 7 5 f73726 4 6550 11446 = true := by decide +kernel
theorem part73730 : scan (.fork 59 deck) 1 7 5 f73730 4 10550 11450 = true := by decide +kernel
theorem part73731 : scan (.fork 59 deck) 1 7 5 f73731 4 11550 11451 = true := by decide +kernel
theorem part73732 : scan (.fork 59 deck) 1 7 5 f73732 4 12550 11452 = true := by decide +kernel
theorem part73733 : scan (.fork 59 deck) 1 7 5 f73733 4 13550 11453 = true := by decide +kernel
theorem part73734 : scan (.fork 59 deck) 1 7 5 f73734 4 14550 11454 = true := by decide +kernel
theorem part73735 : scan (.fork 59 deck) 1 7 5 f73735 4 15550 11455 = true := by decide +kernel
theorem part73736 : scan (.fork 59 deck) 1 7 5 f73736 4 16550 11456 = true := by decide +kernel
theorem part73737 : scan (.fork 59 deck) 1 7 5 f73737 4 17550 11457 = true := by decide +kernel
theorem part73738 : scan (.fork 59 deck) 1 7 5 f73738 4 18550 11458 = true := by decide +kernel
theorem part3880 : scan (.fork 59 deck) 1 7 6 f3880 3 550 1144 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73722
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73724
  · apply takeCell
    · decide +kernel
    · exact part73725
  · apply takeCell
    · decide +kernel
    · exact part73726
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73730
  · apply takeCell
    · decide +kernel
    · exact part73731
  · apply takeCell
    · decide +kernel
    · exact part73732
  · apply takeCell
    · decide +kernel
    · exact part73733
  · apply takeCell
    · decide +kernel
    · exact part73734
  · apply takeCell
    · decide +kernel
    · exact part73735
  · apply takeCell
    · decide +kernel
    · exact part73736
  · apply takeCell
    · decide +kernel
    · exact part73737
  · apply takeCell
    · decide +kernel
    · exact part73738

theorem part3881 : scan (.fork 59 deck) 1 7 6 f3881 3 650 1145 = true := by decide +kernel
theorem part3882 : scan (.fork 59 deck) 1 7 6 f3882 3 750 1146 = true := by decide +kernel
theorem part73800 : scan (.fork 59 deck) 1 7 5 f73800 4 4950 11484 = true := by decide +kernel
theorem part73802 : scan (.fork 59 deck) 1 7 5 f73802 4 6950 11486 = true := by decide +kernel
theorem part73806 : scan (.fork 59 deck) 1 7 5 f73806 4 10950 11490 = true := by decide +kernel
theorem part73807 : scan (.fork 59 deck) 1 7 5 f73807 4 11950 11491 = true := by decide +kernel
theorem part73808 : scan (.fork 59 deck) 1 7 5 f73808 4 12950 11492 = true := by decide +kernel
theorem part73810 : scan (.fork 59 deck) 1 7 5 f73810 4 14950 11494 = true := by decide +kernel
theorem part73811 : scan (.fork 59 deck) 1 7 5 f73811 4 15950 11495 = true := by decide +kernel
theorem part73812 : scan (.fork 59 deck) 1 7 5 f73812 4 16950 11496 = true := by decide +kernel
theorem part73813 : scan (.fork 59 deck) 1 7 5 f73813 4 17950 11497 = true := by decide +kernel
theorem part73814 : scan (.fork 59 deck) 1 7 5 f73814 4 18950 11498 = true := by decide +kernel
theorem part3884 : scan (.fork 59 deck) 1 7 6 f3884 3 950 1148 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73802
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73806
  · apply takeCell
    · decide +kernel
    · exact part73807
  · apply takeCell
    · decide +kernel
    · exact part73808
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73810
  · apply takeCell
    · decide +kernel
    · exact part73811
  · apply takeCell
    · decide +kernel
    · exact part73812
  · apply takeCell
    · decide +kernel
    · exact part73813
  · apply takeCell
    · decide +kernel
    · exact part73814

theorem part3885 : scan (.fork 59 deck) 1 7 6 f3885 3 1050 1149 = true := by decide +kernel
theorem part73840 : scan (.fork 59 deck) 1 7 5 f73840 4 7150 11506 = true := by decide +kernel
theorem part73844 : scan (.fork 59 deck) 1 7 5 f73844 4 11150 11510 = true := by decide +kernel
theorem part73845 : scan (.fork 59 deck) 1 7 5 f73845 4 12150 11511 = true := by decide +kernel
theorem part73846 : scan (.fork 59 deck) 1 7 5 f73846 4 13150 11512 = true := by decide +kernel
theorem part73847 : scan (.fork 59 deck) 1 7 5 f73847 4 14150 11513 = true := by decide +kernel
theorem part73848 : scan (.fork 59 deck) 1 7 5 f73848 4 15150 11514 = true := by decide +kernel
theorem part73849 : scan (.fork 59 deck) 1 7 5 f73849 4 16150 11515 = true := by decide +kernel
theorem part73850 : scan (.fork 59 deck) 1 7 5 f73850 4 17150 11516 = true := by decide +kernel
theorem part73852 : scan (.fork 59 deck) 1 7 5 f73852 4 19150 11518 = true := by decide +kernel
theorem part3886 : scan (.fork 59 deck) 1 7 6 f3886 3 1150 1150 = true := by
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
    · exact part73840
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73844
  · apply takeCell
    · decide +kernel
    · exact part73845
  · apply takeCell
    · decide +kernel
    · exact part73846
  · apply takeCell
    · decide +kernel
    · exact part73847
  · apply takeCell
    · decide +kernel
    · exact part73848
  · apply takeCell
    · decide +kernel
    · exact part73849
  · apply takeCell
    · decide +kernel
    · exact part73850
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73852

theorem part73853 : scan (.fork 59 deck) 1 7 5 f73853 4 1250 11510 = true := by decide +kernel
theorem part73854 : scan (.fork 59 deck) 1 7 5 f73854 4 2250 11511 = true := by decide +kernel
theorem part73855 : scan (.fork 59 deck) 1 7 5 f73855 4 3250 11512 = true := by decide +kernel
theorem part73856 : scan (.fork 59 deck) 1 7 5 f73856 4 4250 11513 = true := by decide +kernel
theorem part73858 : scan (.fork 59 deck) 1 7 5 f73858 4 6250 11515 = true := by decide +kernel
theorem part73862 : scan (.fork 59 deck) 1 7 5 f73862 4 10250 11519 = true := by decide +kernel
theorem part3887 : scan (.fork 59 deck) 1 7 6 f3887 3 1250 1151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73853
  · apply takeCell
    · decide +kernel
    · exact part73854
  · apply takeCell
    · decide +kernel
    · exact part73855
  · apply takeCell
    · decide +kernel
    · exact part73856
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73858
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73862
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73880 : scan (.fork 59 deck) 1 7 5 f73880 4 9350 11528 = true := by decide +kernel
theorem part1403760 : scan (.fork 59 deck) 1 7 4 f1403760 5 31350 115302 = true := by decide +kernel
theorem part1403762 : scan (.fork 59 deck) 1 7 4 f1403762 5 51350 115304 = true := by decide +kernel
theorem part1403764 : scan (.fork 59 deck) 1 7 4 f1403764 5 71350 115306 = true := by decide +kernel
theorem part1403766 : scan (.fork 59 deck) 1 7 4 f1403766 5 91350 115308 = true := by decide +kernel
theorem part1403768 : scan (.fork 59 deck) 1 7 4 f1403768 5 111350 115310 = true := by decide +kernel
theorem part1403769 : scan (.fork 59 deck) 1 7 4 f1403769 5 121350 115311 = true := by decide +kernel
theorem part1403770 : scan (.fork 59 deck) 1 7 4 f1403770 5 131350 115312 = true := by decide +kernel
theorem part73882 : scan (.fork 59 deck) 1 7 5 f73882 4 11350 11530 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403760
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403762
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403764
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403766
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403768
  · apply takeCell
    · decide +kernel
    · exact part1403769
  · apply takeCell
    · decide +kernel
    · exact part1403770
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73883 : scan (.fork 59 deck) 1 7 5 f73883 4 12350 11531 = true := by decide +kernel
theorem part73884 : scan (.fork 59 deck) 1 7 5 f73884 4 13350 11532 = true := by decide +kernel
theorem part73885 : scan (.fork 59 deck) 1 7 5 f73885 4 14350 11533 = true := by decide +kernel
theorem part1403840 : scan (.fork 59 deck) 1 7 4 f1403840 5 75350 115346 = true := by decide +kernel
theorem part1403844 : scan (.fork 59 deck) 1 7 4 f1403844 5 115350 115350 = true := by decide +kernel
theorem part1403846 : scan (.fork 59 deck) 1 7 4 f1403846 5 135350 115352 = true := by decide +kernel
theorem part1403852 : scan (.fork 59 deck) 1 7 4 f1403852 5 195350 115358 = true := by decide +kernel
theorem part73886 : scan (.fork 59 deck) 1 7 5 f73886 4 15350 11534 = true := by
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
    · exact part1403840
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403844
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403846
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403852

theorem part73887 : scan (.fork 59 deck) 1 7 5 f73887 4 16350 11535 = true := by decide +kernel
theorem part1403880 : scan (.fork 59 deck) 1 7 4 f1403880 5 97350 115368 = true := by decide +kernel
theorem part1403884 : scan (.fork 59 deck) 1 7 4 f1403884 5 137350 115372 = true := by decide +kernel
theorem part1403888 : scan (.fork 59 deck) 1 7 4 f1403888 5 177350 115376 = true := by decide +kernel
theorem part1403889 : scan (.fork 59 deck) 1 7 4 f1403889 5 187350 115377 = true := by decide +kernel
theorem part73888 : scan (.fork 59 deck) 1 7 5 f73888 4 17350 11536 = true := by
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
    · exact part1403880
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403884
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1403888
  · apply takeCell
    · decide +kernel
    · exact part1403889
  · decide +kernel

theorem part73889 : scan (.fork 59 deck) 1 7 5 f73889 4 18350 11537 = true := by decide +kernel
theorem part73890 : scan (.fork 59 deck) 1 7 5 f73890 4 19350 11538 = true := by decide +kernel
theorem part3888 : scan (.fork 59 deck) 1 7 6 f3888 3 1350 1152 = true := by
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
    · exact part73880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73882
  · apply takeCell
    · decide +kernel
    · exact part73883
  · apply takeCell
    · decide +kernel
    · exact part73884
  · apply takeCell
    · decide +kernel
    · exact part73885
  · apply takeCell
    · decide +kernel
    · exact part73886
  · apply takeCell
    · decide +kernel
    · exact part73887
  · apply takeCell
    · decide +kernel
    · exact part73888
  · apply takeCell
    · decide +kernel
    · exact part73889
  · apply takeCell
    · decide +kernel
    · exact part73890

theorem part73892 : scan (.fork 59 deck) 1 7 5 f73892 4 2450 11531 = true := by decide +kernel
theorem part73894 : scan (.fork 59 deck) 1 7 5 f73894 4 4450 11533 = true := by decide +kernel
theorem part73896 : scan (.fork 59 deck) 1 7 5 f73896 4 6450 11535 = true := by decide +kernel
theorem part73898 : scan (.fork 59 deck) 1 7 5 f73898 4 8450 11537 = true := by decide +kernel
theorem part73900 : scan (.fork 59 deck) 1 7 5 f73900 4 10450 11539 = true := by decide +kernel
theorem part3889 : scan (.fork 59 deck) 1 7 6 f3889 3 1450 1153 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73892
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73894
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73896
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73898
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73900
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3890 : scan (.fork 59 deck) 1 7 6 f3890 3 1550 1154 = true := by decide +kernel
theorem part73932 : scan (.fork 59 deck) 1 7 5 f73932 4 4650 11553 = true := by decide +kernel
theorem part1404831 : scan (.fork 59 deck) 1 7 4 f1404831 5 100650 115599 = true := by decide +kernel
theorem part1404832 : scan (.fork 59 deck) 1 7 4 f1404832 5 110650 115600 = true := by decide +kernel
theorem part1404840 : scan (.fork 59 deck) 1 7 4 f1404840 5 190650 115608 = true := by decide +kernel
theorem part73938 : scan (.fork 59 deck) 1 7 5 f73938 4 10650 11559 = true := by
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
    · exact part1404831
  · apply takeCell
    · decide +kernel
    · exact part1404832
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1404840

theorem part3891 : scan (.fork 59 deck) 1 7 6 f3891 3 1650 1155 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73932
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73938
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73959 : scan (.fork 59 deck) 1 7 5 f73959 4 12750 11571 = true := by decide +kernel
theorem part73960 : scan (.fork 59 deck) 1 7 5 f73960 4 13750 11572 = true := by decide +kernel
theorem part1405280 : scan (.fork 59 deck) 1 7 4 f1405280 5 35750 115742 = true := by decide +kernel
theorem part1405282 : scan (.fork 59 deck) 1 7 4 f1405282 5 55750 115744 = true := by decide +kernel
theorem part1405284 : scan (.fork 59 deck) 1 7 4 f1405284 5 75750 115746 = true := by decide +kernel
theorem part1405290 : scan (.fork 59 deck) 1 7 4 f1405290 5 135750 115752 = true := by decide +kernel
theorem part73962 : scan (.fork 59 deck) 1 7 5 f73962 4 15750 11574 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405284
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73963 : scan (.fork 59 deck) 1 7 5 f73963 4 16750 11575 = true := by decide +kernel
theorem part73964 : scan (.fork 59 deck) 1 7 5 f73964 4 17750 11576 = true := by decide +kernel
theorem part73966 : scan (.fork 59 deck) 1 7 5 f73966 4 19750 11578 = true := by decide +kernel
theorem part3892 : scan (.fork 59 deck) 1 7 6 f3892 3 1750 1156 = true := by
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
    · exact part73959
  · apply takeCell
    · decide +kernel
    · exact part73960
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73962
  · apply takeCell
    · decide +kernel
    · exact part73963
  · apply takeCell
    · decide +kernel
    · exact part73964
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73966

theorem part73967 : scan (.fork 59 deck) 1 7 5 f73967 4 1850 11570 = true := by decide +kernel
theorem part73968 : scan (.fork 59 deck) 1 7 5 f73968 4 2850 11571 = true := by decide +kernel
theorem part73969 : scan (.fork 59 deck) 1 7 5 f73969 4 3850 11572 = true := by decide +kernel
theorem part73970 : scan (.fork 59 deck) 1 7 5 f73970 4 4850 11573 = true := by decide +kernel
theorem part73971 : scan (.fork 59 deck) 1 7 5 f73971 4 5850 11574 = true := by decide +kernel
theorem part1405470 : scan (.fork 59 deck) 1 7 4 f1405470 5 26850 115752 = true := by decide +kernel
theorem part1405471 : scan (.fork 59 deck) 1 7 4 f1405471 5 36850 115753 = true := by decide +kernel
theorem part1405472 : scan (.fork 59 deck) 1 7 4 f1405472 5 46850 115754 = true := by decide +kernel
theorem part1405473 : scan (.fork 59 deck) 1 7 4 f1405473 5 56850 115755 = true := by decide +kernel
theorem part1405479 : scan (.fork 59 deck) 1 7 4 f1405479 5 116850 115761 = true := by decide +kernel
theorem part1405480 : scan (.fork 59 deck) 1 7 4 f1405480 5 126850 115762 = true := by decide +kernel
theorem part1405481 : scan (.fork 59 deck) 1 7 4 f1405481 5 136850 115763 = true := by decide +kernel
theorem part73972 : scan (.fork 59 deck) 1 7 5 f73972 4 6850 11575 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405470
  · apply takeCell
    · decide +kernel
    · exact part1405471
  · apply takeCell
    · decide +kernel
    · exact part1405472
  · apply takeCell
    · decide +kernel
    · exact part1405473
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405479
  · apply takeCell
    · decide +kernel
    · exact part1405480
  · apply takeCell
    · decide +kernel
    · exact part1405481
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73973 : scan (.fork 59 deck) 1 7 5 f73973 4 7850 11576 = true := by decide +kernel
theorem part73974 : scan (.fork 59 deck) 1 7 5 f73974 4 8850 11577 = true := by decide +kernel
theorem part73977 : scan (.fork 59 deck) 1 7 5 f73977 4 11850 11580 = true := by decide +kernel
theorem part1405582 : scan (.fork 59 deck) 1 7 4 f1405582 5 12850 115810 = true := by decide +kernel
theorem part1405583 : scan (.fork 59 deck) 1 7 4 f1405583 5 22850 115811 = true := by decide +kernel
theorem part1405589 : scan (.fork 59 deck) 1 7 4 f1405589 5 82850 115817 = true := by decide +kernel
theorem part1405590 : scan (.fork 59 deck) 1 7 4 f1405590 5 92850 115818 = true := by decide +kernel
theorem part1405591 : scan (.fork 59 deck) 1 7 4 f1405591 5 102850 115819 = true := by decide +kernel
theorem part1405593 : scan (.fork 59 deck) 1 7 4 f1405593 5 122850 115821 = true := by decide +kernel
theorem part1405594 : scan (.fork 59 deck) 1 7 4 f1405594 5 132850 115822 = true := by decide +kernel
theorem part1405598 : scan (.fork 59 deck) 1 7 4 f1405598 5 172850 115826 = true := by decide +kernel
theorem part1405600 : scan (.fork 59 deck) 1 7 4 f1405600 5 192850 115828 = true := by decide +kernel
theorem part73978 : scan (.fork 59 deck) 1 7 5 f73978 4 12850 11581 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1405582
  · apply takeCell
    · decide +kernel
    · exact part1405583
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405589
  · apply takeCell
    · decide +kernel
    · exact part1405590
  · apply takeCell
    · decide +kernel
    · exact part1405591
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405593
  · apply takeCell
    · decide +kernel
    · exact part1405594
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405598
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1405600

theorem part3893 : scan (.fork 59 deck) 1 7 6 f3893 3 1850 1157 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part73967
  · apply takeCell
    · decide +kernel
    · exact part73968
  · apply takeCell
    · decide +kernel
    · exact part73969
  · apply takeCell
    · decide +kernel
    · exact part73970
  · apply takeCell
    · decide +kernel
    · exact part73971
  · apply takeCell
    · decide +kernel
    · exact part73972
  · apply takeCell
    · decide +kernel
    · exact part73973
  · apply takeCell
    · decide +kernel
    · exact part73974
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73977
  · apply takeCell
    · decide +kernel
    · exact part73978
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part73999 : scan (.fork 59 deck) 1 7 5 f73999 4 14950 11593 = true := by decide +kernel
theorem part1406000 : scan (.fork 59 deck) 1 7 4 f1406000 5 15950 115940 = true := by decide +kernel
theorem part1406006 : scan (.fork 59 deck) 1 7 4 f1406006 5 75950 115946 = true := by decide +kernel
theorem part1406008 : scan (.fork 59 deck) 1 7 4 f1406008 5 95950 115948 = true := by decide +kernel
theorem part1406009 : scan (.fork 59 deck) 1 7 4 f1406009 5 105950 115949 = true := by decide +kernel
theorem part1406010 : scan (.fork 59 deck) 1 7 4 f1406010 5 115950 115950 = true := by decide +kernel
theorem part1406013 : scan (.fork 59 deck) 1 7 4 f1406013 5 145950 115953 = true := by decide +kernel
theorem part74000 : scan (.fork 59 deck) 1 7 5 f74000 4 15950 11594 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1406000
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1406006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1406008
  · apply takeCell
    · decide +kernel
    · exact part1406009
  · apply takeCell
    · decide +kernel
    · exact part1406010
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1406013
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part74001 : scan (.fork 59 deck) 1 7 5 f74001 4 16950 11595 = true := by decide +kernel
theorem part74002 : scan (.fork 59 deck) 1 7 5 f74002 4 17950 11596 = true := by decide +kernel
theorem part74003 : scan (.fork 59 deck) 1 7 5 f74003 4 18950 11597 = true := by decide +kernel
theorem part74004 : scan (.fork 59 deck) 1 7 5 f74004 4 19950 11598 = true := by decide +kernel
theorem part3894 : scan (.fork 59 deck) 1 7 6 f3894 3 1950 1158 = true := by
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
    · exact part73999
  · apply takeCell
    · decide +kernel
    · exact part74000
  · apply takeCell
    · decide +kernel
    · exact part74001
  · apply takeCell
    · decide +kernel
    · exact part74002
  · apply takeCell
    · decide +kernel
    · exact part74003
  · apply takeCell
    · decide +kernel
    · exact part74004

theorem part204 : scan (.fork 59 deck) 1 7 7 f204 2 150 114 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3876
  · apply takeCell
    · decide +kernel
    · exact part3877
  · apply takeCell
    · decide +kernel
    · exact part3878
  · apply takeCell
    · decide +kernel
    · exact part3879
  · apply takeCell
    · decide +kernel
    · exact part3880
  · apply takeCell
    · decide +kernel
    · exact part3881
  · apply takeCell
    · decide +kernel
    · exact part3882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3884
  · apply takeCell
    · decide +kernel
    · exact part3885
  · apply takeCell
    · decide +kernel
    · exact part3886
  · apply takeCell
    · decide +kernel
    · exact part3887
  · apply takeCell
    · decide +kernel
    · exact part3888
  · apply takeCell
    · decide +kernel
    · exact part3889
  · apply takeCell
    · decide +kernel
    · exact part3890
  · apply takeCell
    · decide +kernel
    · exact part3891
  · apply takeCell
    · decide +kernel
    · exact part3892
  · apply takeCell
    · decide +kernel
    · exact part3893
  · apply takeCell
    · decide +kernel
    · exact part3894

theorem part74014 : scan (.fork 59 deck) 1 7 5 f74014 4 9160 11509 = true := by decide +kernel
theorem part74022 : scan (.fork 59 deck) 1 7 5 f74022 4 17160 11517 = true := by decide +kernel
theorem part74023 : scan (.fork 59 deck) 1 7 5 f74023 4 18160 11518 = true := by decide +kernel
theorem part3895 : scan (.fork 59 deck) 1 7 6 f3895 3 160 1150 = true := by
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
    · exact part74014
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74022
  · apply takeCell
    · decide +kernel
    · exact part74023

theorem part1406456 : scan (.fork 59 deck) 1 7 4 f1406456 5 260 115100 = true := by decide +kernel
theorem part1406458 : scan (.fork 59 deck) 1 7 4 f1406458 5 20260 115102 = true := by decide +kernel
theorem part1406459 : scan (.fork 59 deck) 1 7 4 f1406459 5 30260 115103 = true := by decide +kernel
theorem part74024 : scan (.fork 59 deck) 1 7 5 f74024 4 260 11510 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1406456
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1406458
  · apply takeCell
    · decide +kernel
    · exact part1406459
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

theorem part74025 : scan (.fork 59 deck) 1 7 5 f74025 4 1260 11511 = true := by decide +kernel
theorem part74027 : scan (.fork 59 deck) 1 7 5 f74027 4 3260 11513 = true := by decide +kernel
theorem part74028 : scan (.fork 59 deck) 1 7 5 f74028 4 4260 11514 = true := by decide +kernel
theorem part74029 : scan (.fork 59 deck) 1 7 5 f74029 4 5260 11515 = true := by decide +kernel
theorem part74030 : scan (.fork 59 deck) 1 7 5 f74030 4 6260 11516 = true := by decide +kernel
theorem part74031 : scan (.fork 59 deck) 1 7 5 f74031 4 7260 11517 = true := by decide +kernel
theorem part74032 : scan (.fork 59 deck) 1 7 5 f74032 4 8260 11518 = true := by decide +kernel
theorem part74034 : scan (.fork 59 deck) 1 7 5 f74034 4 10260 11520 = true := by decide +kernel
theorem part74035 : scan (.fork 59 deck) 1 7 5 f74035 4 11260 11521 = true := by decide +kernel
theorem part74036 : scan (.fork 59 deck) 1 7 5 f74036 4 12260 11522 = true := by decide +kernel
theorem part74037 : scan (.fork 59 deck) 1 7 5 f74037 4 13260 11523 = true := by decide +kernel
theorem part1406725 : scan (.fork 59 deck) 1 7 4 f1406725 5 44260 115243 = true := by decide +kernel
theorem part1406726 : scan (.fork 59 deck) 1 7 4 f1406726 5 54260 115244 = true := by decide +kernel
theorem part1406727 : scan (.fork 59 deck) 1 7 4 f1406727 5 64260 115245 = true := by decide +kernel
theorem part1406731 : scan (.fork 59 deck) 1 7 4 f1406731 5 104260 115249 = true := by decide +kernel
theorem part1406734 : scan (.fork 59 deck) 1 7 4 f1406734 5 134260 115252 = true := by decide +kernel
theorem part74038 : scan (.fork 59 deck) 1 7 5 f74038 4 14260 11524 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1406725
  · apply takeCell
    · decide +kernel
    · exact part1406726
  · apply takeCell
    · decide +kernel
    · exact part1406727
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1406731
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1406734
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part74040 : scan (.fork 59 deck) 1 7 5 f74040 4 16260 11526 = true := by decide +kernel
theorem part74041 : scan (.fork 59 deck) 1 7 5 f74041 4 17260 11527 = true := by decide +kernel
theorem part3896 : scan (.fork 59 deck) 1 7 6 f3896 3 260 1151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part74024
  · apply takeCell
    · decide +kernel
    · exact part74025
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74027
  · apply takeCell
    · decide +kernel
    · exact part74028
  · apply takeCell
    · decide +kernel
    · exact part74029
  · apply takeCell
    · decide +kernel
    · exact part74030
  · apply takeCell
    · decide +kernel
    · exact part74031
  · apply takeCell
    · decide +kernel
    · exact part74032
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74034
  · apply takeCell
    · decide +kernel
    · exact part74035
  · apply takeCell
    · decide +kernel
    · exact part74036
  · apply takeCell
    · decide +kernel
    · exact part74037
  · apply takeCell
    · decide +kernel
    · exact part74038
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74040
  · apply takeCell
    · decide +kernel
    · exact part74041
  · decide +kernel

theorem part1409351 : scan (.fork 59 deck) 1 7 4 f1409351 5 71060 115907 = true := by decide +kernel
theorem part1409354 : scan (.fork 59 deck) 1 7 4 f1409354 5 101060 115910 = true := by decide +kernel
theorem part1409357 : scan (.fork 59 deck) 1 7 4 f1409357 5 131060 115913 = true := by decide +kernel
theorem part1409358 : scan (.fork 59 deck) 1 7 4 f1409358 5 141060 115914 = true := by decide +kernel
theorem part1409359 : scan (.fork 59 deck) 1 7 4 f1409359 5 151060 115915 = true := by decide +kernel
theorem part74176 : scan (.fork 59 deck) 1 7 5 f74176 4 1060 11590 = true := by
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
    · exact part1409351
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1409354
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1409357
  · apply takeCell
    · decide +kernel
    · exact part1409358
  · apply takeCell
    · decide +kernel
    · exact part1409359
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part74177 : scan (.fork 59 deck) 1 7 5 f74177 4 2060 11591 = true := by decide +kernel
theorem part74178 : scan (.fork 59 deck) 1 7 5 f74178 4 3060 11592 = true := by decide +kernel
theorem part74179 : scan (.fork 59 deck) 1 7 5 f74179 4 4060 11593 = true := by decide +kernel
theorem part74181 : scan (.fork 59 deck) 1 7 5 f74181 4 6060 11595 = true := by decide +kernel
theorem part74182 : scan (.fork 59 deck) 1 7 5 f74182 4 7060 11596 = true := by decide +kernel
theorem part74183 : scan (.fork 59 deck) 1 7 5 f74183 4 8060 11597 = true := by decide +kernel
theorem part74184 : scan (.fork 59 deck) 1 7 5 f74184 4 9060 11598 = true := by decide +kernel
theorem part1409515 : scan (.fork 59 deck) 1 7 4 f1409515 5 10060 115990 = true := by decide +kernel
theorem part1409516 : scan (.fork 59 deck) 1 7 4 f1409516 5 20060 115991 = true := by decide +kernel
theorem part1409524 : scan (.fork 59 deck) 1 7 4 f1409524 5 100060 115999 = true := by decide +kernel
theorem part1409525 : scan (.fork 59 deck) 1 7 4 f1409525 5 110060 116000 = true := by decide +kernel
theorem part1409526 : scan (.fork 59 deck) 1 7 4 f1409526 5 120060 116001 = true := by decide +kernel
theorem part1409527 : scan (.fork 59 deck) 1 7 4 f1409527 5 130060 116002 = true := by decide +kernel
theorem part1409529 : scan (.fork 59 deck) 1 7 4 f1409529 5 150060 116004 = true := by decide +kernel
theorem part74185 : scan (.fork 59 deck) 1 7 5 f74185 4 10060 11599 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1409515
  · apply takeCell
    · decide +kernel
    · exact part1409516
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1409524
  · apply takeCell
    · decide +kernel
    · exact part1409525
  · apply takeCell
    · decide +kernel
    · exact part1409526
  · apply takeCell
    · decide +kernel
    · exact part1409527
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1409529
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part74186 : scan (.fork 59 deck) 1 7 5 f74186 4 11060 11600 = true := by decide +kernel
theorem part1409553 : scan (.fork 59 deck) 1 7 4 f1409553 5 12060 116010 = true := by decide +kernel
theorem part1409555 : scan (.fork 59 deck) 1 7 4 f1409555 5 32060 116012 = true := by decide +kernel
theorem part1409556 : scan (.fork 59 deck) 1 7 4 f1409556 5 42060 116013 = true := by decide +kernel
theorem part1409557 : scan (.fork 59 deck) 1 7 4 f1409557 5 52060 116014 = true := by decide +kernel
theorem part1409558 : scan (.fork 59 deck) 1 7 4 f1409558 5 62060 116015 = true := by decide +kernel
theorem part1409559 : scan (.fork 59 deck) 1 7 4 f1409559 5 72060 116016 = true := by decide +kernel
theorem part1409564 : scan (.fork 59 deck) 1 7 4 f1409564 5 122060 116021 = true := by decide +kernel
theorem part1409565 : scan (.fork 59 deck) 1 7 4 f1409565 5 132060 116022 = true := by decide +kernel
theorem part1409567 : scan (.fork 59 deck) 1 7 4 f1409567 5 152060 116024 = true := by decide +kernel
theorem part74187 : scan (.fork 59 deck) 1 7 5 f74187 4 12060 11601 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1409553
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1409555
  · apply takeCell
    · decide +kernel
    · exact part1409556
  · apply takeCell
    · decide +kernel
    · exact part1409557
  · apply takeCell
    · decide +kernel
    · exact part1409558
  · apply takeCell
    · decide +kernel
    · exact part1409559
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1409564
  · apply takeCell
    · decide +kernel
    · exact part1409565
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1409567
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part74189 : scan (.fork 59 deck) 1 7 5 f74189 4 14060 11603 = true := by decide +kernel
theorem part74190 : scan (.fork 59 deck) 1 7 5 f74190 4 15060 11604 = true := by decide +kernel
theorem part3904 : scan (.fork 59 deck) 1 7 6 f3904 3 1060 1159 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part74176
  · apply takeCell
    · decide +kernel
    · exact part74177
  · apply takeCell
    · decide +kernel
    · exact part74178
  · apply takeCell
    · decide +kernel
    · exact part74179
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74181
  · apply takeCell
    · decide +kernel
    · exact part74182
  · apply takeCell
    · decide +kernel
    · exact part74183
  · apply takeCell
    · decide +kernel
    · exact part74184
  · apply takeCell
    · decide +kernel
    · exact part74185
  · apply takeCell
    · decide +kernel
    · exact part74186
  · apply takeCell
    · decide +kernel
    · exact part74187
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74189
  · apply takeCell
    · decide +kernel
    · exact part74190
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part205 : scan (.fork 59 deck) 1 7 7 f205 2 160 115 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3895
  · apply takeCell
    · decide +kernel
    · exact part3896
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3904
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part74482 : scan (.fork 59 deck) 1 7 5 f74482 4 2770 11662 = true := by decide +kernel
theorem part74486 : scan (.fork 59 deck) 1 7 5 f74486 4 6770 11666 = true := by decide +kernel
theorem part74487 : scan (.fork 59 deck) 1 7 5 f74487 4 7770 11667 = true := by decide +kernel
theorem part74488 : scan (.fork 59 deck) 1 7 5 f74488 4 8770 11668 = true := by decide +kernel
theorem part74489 : scan (.fork 59 deck) 1 7 5 f74489 4 9770 11669 = true := by decide +kernel
theorem part74490 : scan (.fork 59 deck) 1 7 5 f74490 4 10770 11670 = true := by decide +kernel
theorem part74491 : scan (.fork 59 deck) 1 7 5 f74491 4 11770 11671 = true := by decide +kernel
theorem part74494 : scan (.fork 59 deck) 1 7 5 f74494 4 14770 11674 = true := by decide +kernel
theorem part74495 : scan (.fork 59 deck) 1 7 5 f74495 4 15770 11675 = true := by decide +kernel
theorem part3920 : scan (.fork 59 deck) 1 7 6 f3920 3 770 1166 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74482
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74486
  · apply takeCell
    · decide +kernel
    · exact part74487
  · apply takeCell
    · decide +kernel
    · exact part74488
  · apply takeCell
    · decide +kernel
    · exact part74489
  · apply takeCell
    · decide +kernel
    · exact part74490
  · apply takeCell
    · decide +kernel
    · exact part74491
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74494
  · apply takeCell
    · decide +kernel
    · exact part74495
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part74520 : scan (.fork 59 deck) 1 7 5 f74520 4 2970 11682 = true := by decide +kernel
theorem part74522 : scan (.fork 59 deck) 1 7 5 f74522 4 4970 11684 = true := by decide +kernel
theorem part74523 : scan (.fork 59 deck) 1 7 5 f74523 4 5970 11685 = true := by decide +kernel
theorem part74526 : scan (.fork 59 deck) 1 7 5 f74526 4 8970 11688 = true := by decide +kernel
theorem part3922 : scan (.fork 59 deck) 1 7 6 f3922 3 970 1168 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74522
  · apply takeCell
    · decide +kernel
    · exact part74523
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74526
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

theorem part3923 : scan (.fork 59 deck) 1 7 6 f3923 3 1070 1169 = true := by decide +kernel
theorem part3925 : scan (.fork 59 deck) 1 7 6 f3925 3 1270 1171 = true := by decide +kernel
theorem part3926 : scan (.fork 59 deck) 1 7 6 f3926 3 1370 1172 = true := by decide +kernel
theorem part3927 : scan (.fork 59 deck) 1 7 6 f3927 3 1470 1173 = true := by decide +kernel
theorem part74646 : scan (.fork 59 deck) 1 7 5 f74646 4 15570 11754 = true := by decide +kernel
theorem part74647 : scan (.fork 59 deck) 1 7 5 f74647 4 16570 11755 = true := by decide +kernel
theorem part74648 : scan (.fork 59 deck) 1 7 5 f74648 4 17570 11756 = true := by decide +kernel
theorem part3928 : scan (.fork 59 deck) 1 7 6 f3928 3 1570 1174 = true := by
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
    · exact part74646
  · apply takeCell
    · decide +kernel
    · exact part74647
  · apply takeCell
    · decide +kernel
    · exact part74648
  · decide +kernel
  · decide +kernel

theorem part74654 : scan (.fork 59 deck) 1 7 5 f74654 4 4670 11753 = true := by decide +kernel
theorem part74655 : scan (.fork 59 deck) 1 7 5 f74655 4 5670 11754 = true := by decide +kernel
theorem part74656 : scan (.fork 59 deck) 1 7 5 f74656 4 6670 11755 = true := by decide +kernel
theorem part74658 : scan (.fork 59 deck) 1 7 5 f74658 4 8670 11757 = true := by decide +kernel
theorem part74659 : scan (.fork 59 deck) 1 7 5 f74659 4 9670 11758 = true := by decide +kernel
theorem part74660 : scan (.fork 59 deck) 1 7 5 f74660 4 10670 11759 = true := by decide +kernel
theorem part3929 : scan (.fork 59 deck) 1 7 6 f3929 3 1670 1175 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74654
  · apply takeCell
    · decide +kernel
    · exact part74655
  · apply takeCell
    · decide +kernel
    · exact part74656
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74658
  · apply takeCell
    · decide +kernel
    · exact part74659
  · apply takeCell
    · decide +kernel
    · exact part74660
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3930 : scan (.fork 59 deck) 1 7 6 f3930 3 1770 1176 = true := by decide +kernel
theorem part3931 : scan (.fork 59 deck) 1 7 6 f3931 3 1870 1177 = true := by decide +kernel
theorem part206 : scan (.fork 59 deck) 1 7 7 f206 2 170 116 = true := by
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
    · exact part3920
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3922
  · apply takeCell
    · decide +kernel
    · exact part3923
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3925
  · apply takeCell
    · decide +kernel
    · exact part3926
  · apply takeCell
    · decide +kernel
    · exact part3927
  · apply takeCell
    · decide +kernel
    · exact part3928
  · apply takeCell
    · decide +kernel
    · exact part3929
  · apply takeCell
    · decide +kernel
    · exact part3930
  · apply takeCell
    · decide +kernel
    · exact part3931
  · decide +kernel

theorem part3933 : scan (.fork 59 deck) 1 7 6 f3933 3 180 1170 = true := by decide +kernel
theorem part3936 : scan (.fork 59 deck) 1 7 6 f3936 3 480 1173 = true := by decide +kernel
theorem part3937 : scan (.fork 59 deck) 1 7 6 f3937 3 580 1174 = true := by decide +kernel
theorem part3938 : scan (.fork 59 deck) 1 7 6 f3938 3 680 1175 = true := by decide +kernel
theorem part3939 : scan (.fork 59 deck) 1 7 6 f3939 3 780 1176 = true := by decide +kernel
theorem part207 : scan (.fork 59 deck) 1 7 7 f207 2 180 117 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3933
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3936
  · apply takeCell
    · decide +kernel
    · exact part3937
  · apply takeCell
    · decide +kernel
    · exact part3938
  · apply takeCell
    · decide +kernel
    · exact part3939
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

theorem part3957 : scan (.fork 59 deck) 1 7 6 f3957 3 690 1185 = true := by decide +kernel
theorem part75204 : scan (.fork 59 deck) 1 7 5 f75204 4 2790 11862 = true := by decide +kernel
theorem part75206 : scan (.fork 59 deck) 1 7 5 f75206 4 4790 11864 = true := by decide +kernel
theorem part75207 : scan (.fork 59 deck) 1 7 5 f75207 4 5790 11865 = true := by decide +kernel
theorem part75212 : scan (.fork 59 deck) 1 7 5 f75212 4 10790 11870 = true := by decide +kernel
theorem part75213 : scan (.fork 59 deck) 1 7 5 f75213 4 11790 11871 = true := by decide +kernel
theorem part75214 : scan (.fork 59 deck) 1 7 5 f75214 4 12790 11872 = true := by decide +kernel
theorem part75215 : scan (.fork 59 deck) 1 7 5 f75215 4 13790 11873 = true := by decide +kernel
theorem part75220 : scan (.fork 59 deck) 1 7 5 f75220 4 18790 11878 = true := by decide +kernel
theorem part3958 : scan (.fork 59 deck) 1 7 6 f3958 3 790 1186 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75204
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75206
  · apply takeCell
    · decide +kernel
    · exact part75207
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75212
  · apply takeCell
    · decide +kernel
    · exact part75213
  · apply takeCell
    · decide +kernel
    · exact part75214
  · apply takeCell
    · decide +kernel
    · exact part75215
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75220

theorem part75221 : scan (.fork 59 deck) 1 7 5 f75221 4 890 11870 = true := by decide +kernel
theorem part75222 : scan (.fork 59 deck) 1 7 5 f75222 4 1890 11871 = true := by decide +kernel
theorem part75223 : scan (.fork 59 deck) 1 7 5 f75223 4 2890 11872 = true := by decide +kernel
theorem part75224 : scan (.fork 59 deck) 1 7 5 f75224 4 3890 11873 = true := by decide +kernel
theorem part75228 : scan (.fork 59 deck) 1 7 5 f75228 4 7890 11877 = true := by decide +kernel
theorem part75229 : scan (.fork 59 deck) 1 7 5 f75229 4 8890 11878 = true := by decide +kernel
theorem part75231 : scan (.fork 59 deck) 1 7 5 f75231 4 10890 11880 = true := by decide +kernel
theorem part75232 : scan (.fork 59 deck) 1 7 5 f75232 4 11890 11881 = true := by decide +kernel
theorem part3959 : scan (.fork 59 deck) 1 7 6 f3959 3 890 1187 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part75221
  · apply takeCell
    · decide +kernel
    · exact part75222
  · apply takeCell
    · decide +kernel
    · exact part75223
  · apply takeCell
    · decide +kernel
    · exact part75224
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75228
  · apply takeCell
    · decide +kernel
    · exact part75229
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75231
  · apply takeCell
    · decide +kernel
    · exact part75232
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part75240 : scan (.fork 59 deck) 1 7 5 f75240 4 990 11880 = true := by decide +kernel
theorem part75241 : scan (.fork 59 deck) 1 7 5 f75241 4 1990 11881 = true := by decide +kernel
theorem part75244 : scan (.fork 59 deck) 1 7 5 f75244 4 4990 11884 = true := by decide +kernel
theorem part75254 : scan (.fork 59 deck) 1 7 5 f75254 4 14990 11894 = true := by decide +kernel
theorem part75255 : scan (.fork 59 deck) 1 7 5 f75255 4 15990 11895 = true := by decide +kernel
theorem part75256 : scan (.fork 59 deck) 1 7 5 f75256 4 16990 11896 = true := by decide +kernel
theorem part3960 : scan (.fork 59 deck) 1 7 6 f3960 3 990 1188 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part75240
  · apply takeCell
    · decide +kernel
    · exact part75241
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75244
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
    · exact part75254
  · apply takeCell
    · decide +kernel
    · exact part75255
  · apply takeCell
    · decide +kernel
    · exact part75256
  · decide +kernel
  · decide +kernel

theorem part3961 : scan (.fork 59 deck) 1 7 6 f3961 3 1090 1189 = true := by decide +kernel
theorem part1430320 : scan (.fork 59 deck) 1 7 4 f1430320 5 3190 119020 = true := by decide +kernel
theorem part1430322 : scan (.fork 59 deck) 1 7 4 f1430322 5 23190 119022 = true := by decide +kernel
theorem part1430328 : scan (.fork 59 deck) 1 7 4 f1430328 5 83190 119028 = true := by decide +kernel
theorem part1430336 : scan (.fork 59 deck) 1 7 4 f1430336 5 163190 119036 = true := by decide +kernel
theorem part75280 : scan (.fork 59 deck) 1 7 5 f75280 4 3190 11902 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1430320
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1430322
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1430328
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1430336
  · decide +kernel
  · decide +kernel

theorem part75281 : scan (.fork 59 deck) 1 7 5 f75281 4 4190 11903 = true := by decide +kernel
theorem part75282 : scan (.fork 59 deck) 1 7 5 f75282 4 5190 11904 = true := by decide +kernel
theorem part75288 : scan (.fork 59 deck) 1 7 5 f75288 4 11190 11910 = true := by decide +kernel
theorem part75289 : scan (.fork 59 deck) 1 7 5 f75289 4 12190 11911 = true := by decide +kernel
theorem part75290 : scan (.fork 59 deck) 1 7 5 f75290 4 13190 11912 = true := by decide +kernel
theorem part75291 : scan (.fork 59 deck) 1 7 5 f75291 4 14190 11913 = true := by decide +kernel
theorem part75296 : scan (.fork 59 deck) 1 7 5 f75296 4 19190 11918 = true := by decide +kernel
theorem part3962 : scan (.fork 59 deck) 1 7 6 f3962 3 1190 1190 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75280
  · apply takeCell
    · decide +kernel
    · exact part75281
  · apply takeCell
    · decide +kernel
    · exact part75282
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75288
  · apply takeCell
    · decide +kernel
    · exact part75289
  · apply takeCell
    · decide +kernel
    · exact part75290
  · apply takeCell
    · decide +kernel
    · exact part75291
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75296

theorem part75297 : scan (.fork 59 deck) 1 7 5 f75297 4 1290 11910 = true := by decide +kernel
theorem part75298 : scan (.fork 59 deck) 1 7 5 f75298 4 2290 11911 = true := by decide +kernel
theorem part75299 : scan (.fork 59 deck) 1 7 5 f75299 4 3290 11912 = true := by decide +kernel
theorem part75306 : scan (.fork 59 deck) 1 7 5 f75306 4 10290 11919 = true := by decide +kernel
theorem part75313 : scan (.fork 59 deck) 1 7 5 f75313 4 17290 11926 = true := by decide +kernel
theorem part75314 : scan (.fork 59 deck) 1 7 5 f75314 4 18290 11927 = true := by decide +kernel
theorem part3963 : scan (.fork 59 deck) 1 7 6 f3963 3 1290 1191 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part75297
  · apply takeCell
    · decide +kernel
    · exact part75298
  · apply takeCell
    · decide +kernel
    · exact part75299
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75306
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75313
  · apply takeCell
    · decide +kernel
    · exact part75314
  · decide +kernel

theorem part3964 : scan (.fork 59 deck) 1 7 6 f3964 3 1390 1192 = true := by decide +kernel
theorem part3965 : scan (.fork 59 deck) 1 7 6 f3965 3 1490 1193 = true := by decide +kernel
theorem part3966 : scan (.fork 59 deck) 1 7 6 f3966 3 1590 1194 = true := by decide +kernel
theorem part3967 : scan (.fork 59 deck) 1 7 6 f3967 3 1690 1195 = true := by decide +kernel
theorem part3968 : scan (.fork 59 deck) 1 7 6 f3968 3 1790 1196 = true := by decide +kernel
theorem part3969 : scan (.fork 59 deck) 1 7 6 f3969 3 1890 1197 = true := by decide +kernel
theorem part75430 : scan (.fork 59 deck) 1 7 5 f75430 4 1990 11980 = true := by decide +kernel
theorem part75432 : scan (.fork 59 deck) 1 7 5 f75432 4 3990 11982 = true := by decide +kernel
theorem part75434 : scan (.fork 59 deck) 1 7 5 f75434 4 5990 11984 = true := by decide +kernel
theorem part75436 : scan (.fork 59 deck) 1 7 5 f75436 4 7990 11986 = true := by decide +kernel
theorem part75438 : scan (.fork 59 deck) 1 7 5 f75438 4 9990 11988 = true := by decide +kernel
theorem part1433360 : scan (.fork 59 deck) 1 7 4 f1433360 5 11990 119900 = true := by decide +kernel
theorem part1433361 : scan (.fork 59 deck) 1 7 4 f1433361 5 21990 119901 = true := by decide +kernel
theorem part1433370 : scan (.fork 59 deck) 1 7 4 f1433370 5 111990 119910 = true := by decide +kernel
theorem part1433376 : scan (.fork 59 deck) 1 7 4 f1433376 5 171990 119916 = true := by decide +kernel
theorem part1433377 : scan (.fork 59 deck) 1 7 4 f1433377 5 181990 119917 = true := by decide +kernel
theorem part1433378 : scan (.fork 59 deck) 1 7 4 f1433378 5 191990 119918 = true := by decide +kernel
theorem part75440 : scan (.fork 59 deck) 1 7 5 f75440 4 11990 11990 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1433360
  · apply takeCell
    · decide +kernel
    · exact part1433361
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
    · exact part1433370
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1433376
  · apply takeCell
    · decide +kernel
    · exact part1433377
  · apply takeCell
    · decide +kernel
    · exact part1433378

theorem part1433379 : scan (.fork 59 deck) 1 7 4 f1433379 5 12990 119910 = true := by decide +kernel
theorem part1433384 : scan (.fork 59 deck) 1 7 4 f1433384 5 62990 119915 = true := by decide +kernel
theorem part1433385 : scan (.fork 59 deck) 1 7 4 f1433385 5 72990 119916 = true := by decide +kernel
theorem part1433386 : scan (.fork 59 deck) 1 7 4 f1433386 5 82990 119917 = true := by decide +kernel
theorem part1433387 : scan (.fork 59 deck) 1 7 4 f1433387 5 92990 119918 = true := by decide +kernel
theorem part1433388 : scan (.fork 59 deck) 1 7 4 f1433388 5 102990 119919 = true := by decide +kernel
theorem part1433393 : scan (.fork 59 deck) 1 7 4 f1433393 5 152990 119924 = true := by decide +kernel
theorem part75441 : scan (.fork 59 deck) 1 7 5 f75441 4 12990 11991 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1433379
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1433384
  · apply takeCell
    · decide +kernel
    · exact part1433385
  · apply takeCell
    · decide +kernel
    · exact part1433386
  · apply takeCell
    · decide +kernel
    · exact part1433387
  · apply takeCell
    · decide +kernel
    · exact part1433388
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1433393
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part75442 : scan (.fork 59 deck) 1 7 5 f75442 4 13990 11992 = true := by decide +kernel
theorem part75446 : scan (.fork 59 deck) 1 7 5 f75446 4 17990 11996 = true := by decide +kernel
theorem part75448 : scan (.fork 59 deck) 1 7 5 f75448 4 19990 11998 = true := by decide +kernel
theorem part3970 : scan (.fork 59 deck) 1 7 6 f3970 3 1990 1198 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part75430
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75432
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75434
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75436
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75438
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75440
  · apply takeCell
    · decide +kernel
    · exact part75441
  · apply takeCell
    · decide +kernel
    · exact part75442
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75446
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75448

theorem part208 : scan (.fork 59 deck) 1 7 7 f208 2 190 118 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3957
  · apply takeCell
    · decide +kernel
    · exact part3958
  · apply takeCell
    · decide +kernel
    · exact part3959
  · apply takeCell
    · decide +kernel
    · exact part3960
  · apply takeCell
    · decide +kernel
    · exact part3961
  · apply takeCell
    · decide +kernel
    · exact part3962
  · apply takeCell
    · decide +kernel
    · exact part3963
  · apply takeCell
    · decide +kernel
    · exact part3964
  · apply takeCell
    · decide +kernel
    · exact part3965
  · apply takeCell
    · decide +kernel
    · exact part3966
  · apply takeCell
    · decide +kernel
    · exact part3967
  · apply takeCell
    · decide +kernel
    · exact part3968
  · apply takeCell
    · decide +kernel
    · exact part3969
  · apply takeCell
    · decide +kernel
    · exact part3970

theorem part10 : scan (.fork 59 deck) 1 7 8 f10 1 10 10 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part190
  · apply takeCell
    · decide +kernel
    · exact part191
  · apply takeCell
    · decide +kernel
    · exact part192
  · apply takeCell
    · decide +kernel
    · exact part193
  · apply takeCell
    · decide +kernel
    · exact part194
  · apply takeCell
    · decide +kernel
    · exact part195
  · apply takeCell
    · decide +kernel
    · exact part196
  · apply takeCell
    · decide +kernel
    · exact part197
  · apply takeCell
    · decide +kernel
    · exact part198
  · apply takeCell
    · decide +kernel
    · exact part199
  · apply takeCell
    · decide +kernel
    · exact part200
  · apply takeCell
    · decide +kernel
    · exact part201
  · apply takeCell
    · decide +kernel
    · exact part202
  · apply takeCell
    · decide +kernel
    · exact part203
  · apply takeCell
    · decide +kernel
    · exact part204
  · apply takeCell
    · decide +kernel
    · exact part205
  · apply takeCell
    · decide +kernel
    · exact part206
  · apply takeCell
    · decide +kernel
    · exact part207
  · apply takeCell
    · decide +kernel
    · exact part208

end FourPhase.Prefix.Numeric.CardsSeven
