import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part75538 : scan (.fork 59 deck) 1 7 5 f75538 4 13411 11053 = true := by decide +kernel
theorem part75539 : scan (.fork 59 deck) 1 7 5 f75539 4 14411 11054 = true := by decide +kernel
theorem part75540 : scan (.fork 59 deck) 1 7 5 f75540 4 15411 11055 = true := by decide +kernel
theorem part75542 : scan (.fork 59 deck) 1 7 5 f75542 4 17411 11057 = true := by decide +kernel
theorem part3975 : scan (.fork 59 deck) 1 7 6 f3975 3 411 1104 = true := by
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
    · exact part75538
  · apply takeCell
    · decide +kernel
    · exact part75539
  · apply takeCell
    · decide +kernel
    · exact part75540
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75542
  · decide +kernel

theorem part3976 : scan (.fork 59 deck) 1 7 6 f3976 3 511 1105 = true := by decide +kernel
theorem part3977 : scan (.fork 59 deck) 1 7 6 f3977 3 611 1106 = true := by decide +kernel
theorem part3978 : scan (.fork 59 deck) 1 7 6 f3978 3 711 1107 = true := by decide +kernel
theorem part3979 : scan (.fork 59 deck) 1 7 6 f3979 3 811 1108 = true := by decide +kernel
theorem part75629 : scan (.fork 59 deck) 1 7 5 f75629 4 9911 11099 = true := by decide +kernel
theorem part75631 : scan (.fork 59 deck) 1 7 5 f75631 4 11911 11101 = true := by decide +kernel
theorem part75632 : scan (.fork 59 deck) 1 7 5 f75632 4 12911 11102 = true := by decide +kernel
theorem part75633 : scan (.fork 59 deck) 1 7 5 f75633 4 13911 11103 = true := by decide +kernel
theorem part75635 : scan (.fork 59 deck) 1 7 5 f75635 4 15911 11105 = true := by decide +kernel
theorem part75636 : scan (.fork 59 deck) 1 7 5 f75636 4 16911 11106 = true := by decide +kernel
theorem part75637 : scan (.fork 59 deck) 1 7 5 f75637 4 17911 11107 = true := by decide +kernel
theorem part75638 : scan (.fork 59 deck) 1 7 5 f75638 4 18911 11108 = true := by decide +kernel
theorem part3980 : scan (.fork 59 deck) 1 7 6 f3980 3 911 1109 = true := by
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
    · exact part75629
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75631
  · apply takeCell
    · decide +kernel
    · exact part75632
  · apply takeCell
    · decide +kernel
    · exact part75633
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75635
  · apply takeCell
    · decide +kernel
    · exact part75636
  · apply takeCell
    · decide +kernel
    · exact part75637
  · apply takeCell
    · decide +kernel
    · exact part75638

theorem part3982 : scan (.fork 59 deck) 1 7 6 f3982 3 1111 1111 = true := by decide +kernel
theorem part3984 : scan (.fork 59 deck) 1 7 6 f3984 3 1311 1113 = true := by decide +kernel
theorem part3985 : scan (.fork 59 deck) 1 7 6 f3985 3 1411 1114 = true := by decide +kernel
theorem part3986 : scan (.fork 59 deck) 1 7 6 f3986 3 1511 1115 = true := by decide +kernel
theorem part3987 : scan (.fork 59 deck) 1 7 6 f3987 3 1611 1116 = true := by decide +kernel
theorem part3988 : scan (.fork 59 deck) 1 7 6 f3988 3 1711 1117 = true := by decide +kernel
theorem part3989 : scan (.fork 59 deck) 1 7 6 f3989 3 1811 1118 = true := by decide +kernel
theorem part209 : scan (.fork 59 deck) 1 7 7 f209 2 11 110 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3975
  · apply takeCell
    · decide +kernel
    · exact part3976
  · apply takeCell
    · decide +kernel
    · exact part3977
  · apply takeCell
    · decide +kernel
    · exact part3978
  · apply takeCell
    · decide +kernel
    · exact part3979
  · apply takeCell
    · decide +kernel
    · exact part3980
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3982
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3984
  · apply takeCell
    · decide +kernel
    · exact part3985
  · apply takeCell
    · decide +kernel
    · exact part3986
  · apply takeCell
    · decide +kernel
    · exact part3987
  · apply takeCell
    · decide +kernel
    · exact part3988
  · apply takeCell
    · decide +kernel
    · exact part3989

theorem part3990 : scan (.fork 59 deck) 1 7 6 f3990 3 21 1110 = true := by decide +kernel
theorem part3991 : scan (.fork 59 deck) 1 7 6 f3991 3 121 1111 = true := by decide +kernel
theorem part75848 : scan (.fork 59 deck) 1 7 5 f75848 4 221 11120 = true := by decide +kernel
theorem part75849 : scan (.fork 59 deck) 1 7 5 f75849 4 1221 11121 = true := by decide +kernel
theorem part75850 : scan (.fork 59 deck) 1 7 5 f75850 4 2221 11122 = true := by decide +kernel
theorem part75858 : scan (.fork 59 deck) 1 7 5 f75858 4 10221 11130 = true := by decide +kernel
theorem part75859 : scan (.fork 59 deck) 1 7 5 f75859 4 11221 11131 = true := by decide +kernel
theorem part3992 : scan (.fork 59 deck) 1 7 6 f3992 3 221 1112 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part75848
  · apply takeCell
    · decide +kernel
    · exact part75849
  · apply takeCell
    · decide +kernel
    · exact part75850
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75858
  · apply takeCell
    · decide +kernel
    · exact part75859
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3993 : scan (.fork 59 deck) 1 7 6 f3993 3 321 1113 = true := by decide +kernel
theorem part3994 : scan (.fork 59 deck) 1 7 6 f3994 3 421 1114 = true := by decide +kernel
theorem part3996 : scan (.fork 59 deck) 1 7 6 f3996 3 621 1116 = true := by decide +kernel
theorem part4000 : scan (.fork 59 deck) 1 7 6 f4000 3 1021 1120 = true := by decide +kernel
theorem part4001 : scan (.fork 59 deck) 1 7 6 f4001 3 1121 1121 = true := by decide +kernel
theorem part4003 : scan (.fork 59 deck) 1 7 6 f4003 3 1321 1123 = true := by decide +kernel
theorem part210 : scan (.fork 59 deck) 1 7 7 f210 2 21 111 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3990
  · apply takeCell
    · decide +kernel
    · exact part3991
  · apply takeCell
    · decide +kernel
    · exact part3992
  · apply takeCell
    · decide +kernel
    · exact part3993
  · apply takeCell
    · decide +kernel
    · exact part3994
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3996
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4000
  · apply takeCell
    · decide +kernel
    · exact part4001
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4003
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4010 : scan (.fork 59 deck) 1 7 6 f4010 3 131 1121 = true := by decide +kernel
theorem part4011 : scan (.fork 59 deck) 1 7 6 f4011 3 231 1122 = true := by decide +kernel
theorem part4016 : scan (.fork 59 deck) 1 7 6 f4016 3 731 1127 = true := by decide +kernel
theorem part4017 : scan (.fork 59 deck) 1 7 6 f4017 3 831 1128 = true := by decide +kernel
theorem part4018 : scan (.fork 59 deck) 1 7 6 f4018 3 931 1129 = true := by decide +kernel
theorem part4020 : scan (.fork 59 deck) 1 7 6 f4020 3 1131 1131 = true := by decide +kernel
theorem part4022 : scan (.fork 59 deck) 1 7 6 f4022 3 1331 1133 = true := by decide +kernel
theorem part211 : scan (.fork 59 deck) 1 7 7 f211 2 31 112 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4010
  · apply takeCell
    · decide +kernel
    · exact part4011
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4016
  · apply takeCell
    · decide +kernel
    · exact part4017
  · apply takeCell
    · decide +kernel
    · exact part4018
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4020
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4022
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4028 : scan (.fork 59 deck) 1 7 6 f4028 3 41 1130 = true := by decide +kernel
theorem part4030 : scan (.fork 59 deck) 1 7 6 f4030 3 241 1132 = true := by decide +kernel
theorem part4034 : scan (.fork 59 deck) 1 7 6 f4034 3 641 1136 = true := by decide +kernel
theorem part4036 : scan (.fork 59 deck) 1 7 6 f4036 3 841 1138 = true := by decide +kernel
theorem part4037 : scan (.fork 59 deck) 1 7 6 f4037 3 941 1139 = true := by decide +kernel
theorem part4038 : scan (.fork 59 deck) 1 7 6 f4038 3 1041 1140 = true := by decide +kernel
theorem part212 : scan (.fork 59 deck) 1 7 7 f212 2 41 113 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4028
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4030
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4034
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4036
  · apply takeCell
    · decide +kernel
    · exact part4037
  · apply takeCell
    · decide +kernel
    · exact part4038
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part214 : scan (.fork 59 deck) 1 7 7 f214 2 61 115 = true := by decide +kernel
theorem part215 : scan (.fork 59 deck) 1 7 7 f215 2 71 116 = true := by decide +kernel
theorem part4111 : scan (.fork 59 deck) 1 7 6 f4111 3 781 1177 = true := by decide +kernel
theorem part4112 : scan (.fork 59 deck) 1 7 6 f4112 3 881 1178 = true := by decide +kernel
theorem part4113 : scan (.fork 59 deck) 1 7 6 f4113 3 981 1179 = true := by decide +kernel
theorem part78168 : scan (.fork 59 deck) 1 7 5 f78168 4 3081 11802 = true := by decide +kernel
theorem part78169 : scan (.fork 59 deck) 1 7 5 f78169 4 4081 11803 = true := by decide +kernel
theorem part78170 : scan (.fork 59 deck) 1 7 5 f78170 4 5081 11804 = true := by decide +kernel
theorem part78176 : scan (.fork 59 deck) 1 7 5 f78176 4 11081 11810 = true := by decide +kernel
theorem part78177 : scan (.fork 59 deck) 1 7 5 f78177 4 12081 11811 = true := by decide +kernel
theorem part78178 : scan (.fork 59 deck) 1 7 5 f78178 4 13081 11812 = true := by decide +kernel
theorem part78179 : scan (.fork 59 deck) 1 7 5 f78179 4 14081 11813 = true := by decide +kernel
theorem part4114 : scan (.fork 59 deck) 1 7 6 f4114 3 1081 1180 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78168
  · apply takeCell
    · decide +kernel
    · exact part78169
  · apply takeCell
    · decide +kernel
    · exact part78170
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78176
  · apply takeCell
    · decide +kernel
    · exact part78177
  · apply takeCell
    · decide +kernel
    · exact part78178
  · apply takeCell
    · decide +kernel
    · exact part78179
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4115 : scan (.fork 59 deck) 1 7 6 f4115 3 1181 1181 = true := by decide +kernel
theorem part4117 : scan (.fork 59 deck) 1 7 6 f4117 3 1381 1183 = true := by decide +kernel
theorem part4119 : scan (.fork 59 deck) 1 7 6 f4119 3 1581 1185 = true := by decide +kernel
theorem part78280 : scan (.fork 59 deck) 1 7 5 f78280 4 1681 11860 = true := by decide +kernel
theorem part78281 : scan (.fork 59 deck) 1 7 5 f78281 4 2681 11861 = true := by decide +kernel
theorem part78282 : scan (.fork 59 deck) 1 7 5 f78282 4 3681 11862 = true := by decide +kernel
theorem part78287 : scan (.fork 59 deck) 1 7 5 f78287 4 8681 11867 = true := by decide +kernel
theorem part78288 : scan (.fork 59 deck) 1 7 5 f78288 4 9681 11868 = true := by decide +kernel
theorem part78289 : scan (.fork 59 deck) 1 7 5 f78289 4 10681 11869 = true := by decide +kernel
theorem part78290 : scan (.fork 59 deck) 1 7 5 f78290 4 11681 11870 = true := by decide +kernel
theorem part78295 : scan (.fork 59 deck) 1 7 5 f78295 4 16681 11875 = true := by decide +kernel
theorem part78296 : scan (.fork 59 deck) 1 7 5 f78296 4 17681 11876 = true := by decide +kernel
theorem part78297 : scan (.fork 59 deck) 1 7 5 f78297 4 18681 11877 = true := by decide +kernel
theorem part78298 : scan (.fork 59 deck) 1 7 5 f78298 4 19681 11878 = true := by decide +kernel
theorem part4120 : scan (.fork 59 deck) 1 7 6 f4120 3 1681 1186 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78280
  · apply takeCell
    · decide +kernel
    · exact part78281
  · apply takeCell
    · decide +kernel
    · exact part78282
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78287
  · apply takeCell
    · decide +kernel
    · exact part78288
  · apply takeCell
    · decide +kernel
    · exact part78289
  · apply takeCell
    · decide +kernel
    · exact part78290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78295
  · apply takeCell
    · decide +kernel
    · exact part78296
  · apply takeCell
    · decide +kernel
    · exact part78297
  · apply takeCell
    · decide +kernel
    · exact part78298

theorem part78304 : scan (.fork 59 deck) 1 7 5 f78304 4 6781 11875 = true := by decide +kernel
theorem part78305 : scan (.fork 59 deck) 1 7 5 f78305 4 7781 11876 = true := by decide +kernel
theorem part78306 : scan (.fork 59 deck) 1 7 5 f78306 4 8781 11877 = true := by decide +kernel
theorem part78311 : scan (.fork 59 deck) 1 7 5 f78311 4 13781 11882 = true := by decide +kernel
theorem part78312 : scan (.fork 59 deck) 1 7 5 f78312 4 14781 11883 = true := by decide +kernel
theorem part78313 : scan (.fork 59 deck) 1 7 5 f78313 4 15781 11884 = true := by decide +kernel
theorem part78315 : scan (.fork 59 deck) 1 7 5 f78315 4 17781 11886 = true := by decide +kernel
theorem part4121 : scan (.fork 59 deck) 1 7 6 f4121 3 1781 1187 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78304
  · apply takeCell
    · decide +kernel
    · exact part78305
  · apply takeCell
    · decide +kernel
    · exact part78306
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78311
  · apply takeCell
    · decide +kernel
    · exact part78312
  · apply takeCell
    · decide +kernel
    · exact part78313
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78315
  · decide +kernel
  · decide +kernel

theorem part4122 : scan (.fork 59 deck) 1 7 6 f4122 3 1881 1188 = true := by decide +kernel
theorem part216 : scan (.fork 59 deck) 1 7 7 f216 2 81 117 = true := by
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
    · exact part4111
  · apply takeCell
    · decide +kernel
    · exact part4112
  · apply takeCell
    · decide +kernel
    · exact part4113
  · apply takeCell
    · decide +kernel
    · exact part4114
  · apply takeCell
    · decide +kernel
    · exact part4115
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4117
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4119
  · apply takeCell
    · decide +kernel
    · exact part4120
  · apply takeCell
    · decide +kernel
    · exact part4121
  · apply takeCell
    · decide +kernel
    · exact part4122

theorem part78418 : scan (.fork 59 deck) 1 7 5 f78418 4 5491 11845 = true := by decide +kernel
theorem part78419 : scan (.fork 59 deck) 1 7 5 f78419 4 6491 11846 = true := by decide +kernel
theorem part78421 : scan (.fork 59 deck) 1 7 5 f78421 4 8491 11848 = true := by decide +kernel
theorem part78422 : scan (.fork 59 deck) 1 7 5 f78422 4 9491 11849 = true := by decide +kernel
theorem part78430 : scan (.fork 59 deck) 1 7 5 f78430 4 17491 11857 = true := by decide +kernel
theorem part4127 : scan (.fork 59 deck) 1 7 6 f4127 3 491 1184 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78418
  · apply takeCell
    · decide +kernel
    · exact part78419
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78421
  · apply takeCell
    · decide +kernel
    · exact part78422
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78430
  · decide +kernel

theorem part78436 : scan (.fork 59 deck) 1 7 5 f78436 4 4591 11854 = true := by decide +kernel
theorem part78437 : scan (.fork 59 deck) 1 7 5 f78437 4 5591 11855 = true := by decide +kernel
theorem part78438 : scan (.fork 59 deck) 1 7 5 f78438 4 6591 11856 = true := by decide +kernel
theorem part78439 : scan (.fork 59 deck) 1 7 5 f78439 4 7591 11857 = true := by decide +kernel
theorem part78440 : scan (.fork 59 deck) 1 7 5 f78440 4 8591 11858 = true := by decide +kernel
theorem part78445 : scan (.fork 59 deck) 1 7 5 f78445 4 13591 11863 = true := by decide +kernel
theorem part78446 : scan (.fork 59 deck) 1 7 5 f78446 4 14591 11864 = true := by decide +kernel
theorem part78447 : scan (.fork 59 deck) 1 7 5 f78447 4 15591 11865 = true := by decide +kernel
theorem part78448 : scan (.fork 59 deck) 1 7 5 f78448 4 16591 11866 = true := by decide +kernel
theorem part78449 : scan (.fork 59 deck) 1 7 5 f78449 4 17591 11867 = true := by decide +kernel
theorem part4128 : scan (.fork 59 deck) 1 7 6 f4128 3 591 1185 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78436
  · apply takeCell
    · decide +kernel
    · exact part78437
  · apply takeCell
    · decide +kernel
    · exact part78438
  · apply takeCell
    · decide +kernel
    · exact part78439
  · apply takeCell
    · decide +kernel
    · exact part78440
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78445
  · apply takeCell
    · decide +kernel
    · exact part78446
  · apply takeCell
    · decide +kernel
    · exact part78447
  · apply takeCell
    · decide +kernel
    · exact part78448
  · apply takeCell
    · decide +kernel
    · exact part78449
  · decide +kernel

theorem part78452 : scan (.fork 59 deck) 1 7 5 f78452 4 1691 11861 = true := by decide +kernel
theorem part78454 : scan (.fork 59 deck) 1 7 5 f78454 4 3691 11863 = true := by decide +kernel
theorem part78456 : scan (.fork 59 deck) 1 7 5 f78456 4 5691 11865 = true := by decide +kernel
theorem part78460 : scan (.fork 59 deck) 1 7 5 f78460 4 9691 11869 = true := by decide +kernel
theorem part78461 : scan (.fork 59 deck) 1 7 5 f78461 4 10691 11870 = true := by decide +kernel
theorem part78463 : scan (.fork 59 deck) 1 7 5 f78463 4 12691 11872 = true := by decide +kernel
theorem part78464 : scan (.fork 59 deck) 1 7 5 f78464 4 13691 11873 = true := by decide +kernel
theorem part78465 : scan (.fork 59 deck) 1 7 5 f78465 4 14691 11874 = true := by decide +kernel
theorem part4129 : scan (.fork 59 deck) 1 7 6 f4129 3 691 1186 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78452
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78454
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78456
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78460
  · apply takeCell
    · decide +kernel
    · exact part78461
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78463
  · apply takeCell
    · decide +kernel
    · exact part78464
  · apply takeCell
    · decide +kernel
    · exact part78465
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4130 : scan (.fork 59 deck) 1 7 6 f4130 3 791 1187 = true := by decide +kernel
theorem part4131 : scan (.fork 59 deck) 1 7 6 f4131 3 891 1188 = true := by decide +kernel
theorem part78511 : scan (.fork 59 deck) 1 7 5 f78511 4 3991 11893 = true := by decide +kernel
theorem part78516 : scan (.fork 59 deck) 1 7 5 f78516 4 8991 11898 = true := by decide +kernel
theorem part78517 : scan (.fork 59 deck) 1 7 5 f78517 4 9991 11899 = true := by decide +kernel
theorem part78518 : scan (.fork 59 deck) 1 7 5 f78518 4 10991 11900 = true := by decide +kernel
theorem part78519 : scan (.fork 59 deck) 1 7 5 f78519 4 11991 11901 = true := by decide +kernel
theorem part78520 : scan (.fork 59 deck) 1 7 5 f78520 4 12991 11902 = true := by decide +kernel
theorem part78524 : scan (.fork 59 deck) 1 7 5 f78524 4 16991 11906 = true := by decide +kernel
theorem part78526 : scan (.fork 59 deck) 1 7 5 f78526 4 18991 11908 = true := by decide +kernel
theorem part4132 : scan (.fork 59 deck) 1 7 6 f4132 3 991 1189 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78511
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78516
  · apply takeCell
    · decide +kernel
    · exact part78517
  · apply takeCell
    · decide +kernel
    · exact part78518
  · apply takeCell
    · decide +kernel
    · exact part78519
  · apply takeCell
    · decide +kernel
    · exact part78520
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78524
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78526

theorem part4135 : scan (.fork 59 deck) 1 7 6 f4135 3 1291 1192 = true := by decide +kernel
theorem part78584 : scan (.fork 59 deck) 1 7 5 f78584 4 1391 11930 = true := by decide +kernel
theorem part78588 : scan (.fork 59 deck) 1 7 5 f78588 4 5391 11934 = true := by decide +kernel
theorem part1493198 : scan (.fork 59 deck) 1 7 4 f1493198 5 76391 119357 = true := by decide +kernel
theorem part1493199 : scan (.fork 59 deck) 1 7 4 f1493199 5 86391 119358 = true := by decide +kernel
theorem part1493200 : scan (.fork 59 deck) 1 7 4 f1493200 5 96391 119359 = true := by decide +kernel
theorem part1493206 : scan (.fork 59 deck) 1 7 4 f1493206 5 156391 119365 = true := by decide +kernel
theorem part1493207 : scan (.fork 59 deck) 1 7 4 f1493207 5 166391 119366 = true := by decide +kernel
theorem part1493208 : scan (.fork 59 deck) 1 7 4 f1493208 5 176391 119367 = true := by decide +kernel
theorem part78589 : scan (.fork 59 deck) 1 7 5 f78589 4 6391 11935 = true := by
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
    · exact part1493198
  · apply takeCell
    · decide +kernel
    · exact part1493199
  · apply takeCell
    · decide +kernel
    · exact part1493200
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1493206
  · apply takeCell
    · decide +kernel
    · exact part1493207
  · apply takeCell
    · decide +kernel
    · exact part1493208
  · decide +kernel

theorem part1493213 : scan (.fork 59 deck) 1 7 4 f1493213 5 37391 119363 = true := by decide +kernel
theorem part1493214 : scan (.fork 59 deck) 1 7 4 f1493214 5 47391 119364 = true := by decide +kernel
theorem part1493215 : scan (.fork 59 deck) 1 7 4 f1493215 5 57391 119365 = true := by decide +kernel
theorem part1493216 : scan (.fork 59 deck) 1 7 4 f1493216 5 67391 119366 = true := by decide +kernel
theorem part1493223 : scan (.fork 59 deck) 1 7 4 f1493223 5 137391 119373 = true := by decide +kernel
theorem part1493225 : scan (.fork 59 deck) 1 7 4 f1493225 5 157391 119375 = true := by decide +kernel
theorem part78590 : scan (.fork 59 deck) 1 7 5 f78590 4 7391 11936 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1493213
  · apply takeCell
    · decide +kernel
    · exact part1493214
  · apply takeCell
    · decide +kernel
    · exact part1493215
  · apply takeCell
    · decide +kernel
    · exact part1493216
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1493223
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1493225
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part78591 : scan (.fork 59 deck) 1 7 5 f78591 4 8391 11937 = true := by decide +kernel
theorem part78592 : scan (.fork 59 deck) 1 7 5 f78592 4 9391 11938 = true := by decide +kernel
theorem part78597 : scan (.fork 59 deck) 1 7 5 f78597 4 14391 11943 = true := by decide +kernel
theorem part78598 : scan (.fork 59 deck) 1 7 5 f78598 4 15391 11944 = true := by decide +kernel
theorem part78599 : scan (.fork 59 deck) 1 7 5 f78599 4 16391 11945 = true := by decide +kernel
theorem part78600 : scan (.fork 59 deck) 1 7 5 f78600 4 17391 11946 = true := by decide +kernel
theorem part78602 : scan (.fork 59 deck) 1 7 5 f78602 4 19391 11948 = true := by decide +kernel
theorem part4136 : scan (.fork 59 deck) 1 7 6 f4136 3 1391 1193 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78584
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78588
  · apply takeCell
    · decide +kernel
    · exact part78589
  · apply takeCell
    · decide +kernel
    · exact part78590
  · apply takeCell
    · decide +kernel
    · exact part78591
  · apply takeCell
    · decide +kernel
    · exact part78592
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78597
  · apply takeCell
    · decide +kernel
    · exact part78598
  · apply takeCell
    · decide +kernel
    · exact part78599
  · apply takeCell
    · decide +kernel
    · exact part78600
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78602

theorem part4137 : scan (.fork 59 deck) 1 7 6 f4137 3 1491 1194 = true := by decide +kernel
theorem part78623 : scan (.fork 59 deck) 1 7 5 f78623 4 2591 11951 = true := by decide +kernel
theorem part78628 : scan (.fork 59 deck) 1 7 5 f78628 4 7591 11956 = true := by decide +kernel
theorem part78632 : scan (.fork 59 deck) 1 7 5 f78632 4 11591 11960 = true := by decide +kernel
theorem part78640 : scan (.fork 59 deck) 1 7 5 f78640 4 19591 11968 = true := by decide +kernel
theorem part4138 : scan (.fork 59 deck) 1 7 6 f4138 3 1591 1195 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78623
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78628
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78632
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78640

theorem part4141 : scan (.fork 59 deck) 1 7 6 f4141 3 1891 1198 = true := by decide +kernel
theorem part217 : scan (.fork 59 deck) 1 7 7 f217 2 91 118 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4127
  · apply takeCell
    · decide +kernel
    · exact part4128
  · apply takeCell
    · decide +kernel
    · exact part4129
  · apply takeCell
    · decide +kernel
    · exact part4130
  · apply takeCell
    · decide +kernel
    · exact part4131
  · apply takeCell
    · decide +kernel
    · exact part4132
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4135
  · apply takeCell
    · decide +kernel
    · exact part4136
  · apply takeCell
    · decide +kernel
    · exact part4137
  · apply takeCell
    · decide +kernel
    · exact part4138
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4141

theorem part78698 : scan (.fork 59 deck) 1 7 5 f78698 4 101 11900 = true := by decide +kernel
theorem part78702 : scan (.fork 59 deck) 1 7 5 f78702 4 4101 11904 = true := by decide +kernel
theorem part78703 : scan (.fork 59 deck) 1 7 5 f78703 4 5101 11905 = true := by decide +kernel
theorem part78704 : scan (.fork 59 deck) 1 7 5 f78704 4 6101 11906 = true := by decide +kernel
theorem part78706 : scan (.fork 59 deck) 1 7 5 f78706 4 8101 11908 = true := by decide +kernel
theorem part78711 : scan (.fork 59 deck) 1 7 5 f78711 4 13101 11913 = true := by decide +kernel
theorem part78712 : scan (.fork 59 deck) 1 7 5 f78712 4 14101 11914 = true := by decide +kernel
theorem part78713 : scan (.fork 59 deck) 1 7 5 f78713 4 15101 11915 = true := by decide +kernel
theorem part4142 : scan (.fork 59 deck) 1 7 6 f4142 3 101 1190 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78698
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78702
  · apply takeCell
    · decide +kernel
    · exact part78703
  · apply takeCell
    · decide +kernel
    · exact part78704
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78706
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78711
  · apply takeCell
    · decide +kernel
    · exact part78712
  · apply takeCell
    · decide +kernel
    · exact part78713
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part78718 : scan (.fork 59 deck) 1 7 5 f78718 4 1201 11911 = true := by decide +kernel
theorem part78719 : scan (.fork 59 deck) 1 7 5 f78719 4 2201 11912 = true := by decide +kernel
theorem part78720 : scan (.fork 59 deck) 1 7 5 f78720 4 3201 11913 = true := by decide +kernel
theorem part78721 : scan (.fork 59 deck) 1 7 5 f78721 4 4201 11914 = true := by decide +kernel
theorem part78722 : scan (.fork 59 deck) 1 7 5 f78722 4 5201 11915 = true := by decide +kernel
theorem part78726 : scan (.fork 59 deck) 1 7 5 f78726 4 9201 11919 = true := by decide +kernel
theorem part78727 : scan (.fork 59 deck) 1 7 5 f78727 4 10201 11920 = true := by decide +kernel
theorem part78728 : scan (.fork 59 deck) 1 7 5 f78728 4 11201 11921 = true := by decide +kernel
theorem part78729 : scan (.fork 59 deck) 1 7 5 f78729 4 12201 11922 = true := by decide +kernel
theorem part78730 : scan (.fork 59 deck) 1 7 5 f78730 4 13201 11923 = true := by decide +kernel
theorem part78731 : scan (.fork 59 deck) 1 7 5 f78731 4 14201 11924 = true := by decide +kernel
theorem part78735 : scan (.fork 59 deck) 1 7 5 f78735 4 18201 11928 = true := by decide +kernel
theorem part4143 : scan (.fork 59 deck) 1 7 6 f4143 3 201 1191 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78718
  · apply takeCell
    · decide +kernel
    · exact part78719
  · apply takeCell
    · decide +kernel
    · exact part78720
  · apply takeCell
    · decide +kernel
    · exact part78721
  · apply takeCell
    · decide +kernel
    · exact part78722
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78726
  · apply takeCell
    · decide +kernel
    · exact part78727
  · apply takeCell
    · decide +kernel
    · exact part78728
  · apply takeCell
    · decide +kernel
    · exact part78729
  · apply takeCell
    · decide +kernel
    · exact part78730
  · apply takeCell
    · decide +kernel
    · exact part78731
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78735

theorem part78736 : scan (.fork 59 deck) 1 7 5 f78736 4 301 11920 = true := by decide +kernel
theorem part78738 : scan (.fork 59 deck) 1 7 5 f78738 4 2301 11922 = true := by decide +kernel
theorem part78745 : scan (.fork 59 deck) 1 7 5 f78745 4 9301 11929 = true := by decide +kernel
theorem part78748 : scan (.fork 59 deck) 1 7 5 f78748 4 12301 11932 = true := by decide +kernel
theorem part78752 : scan (.fork 59 deck) 1 7 5 f78752 4 16301 11936 = true := by decide +kernel
theorem part78753 : scan (.fork 59 deck) 1 7 5 f78753 4 17301 11937 = true := by decide +kernel
theorem part4144 : scan (.fork 59 deck) 1 7 6 f4144 3 301 1192 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78736
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78738
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78745
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78748
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78752
  · apply takeCell
    · decide +kernel
    · exact part78753
  · decide +kernel

theorem part78755 : scan (.fork 59 deck) 1 7 5 f78755 4 401 11930 = true := by decide +kernel
theorem part78756 : scan (.fork 59 deck) 1 7 5 f78756 4 1401 11931 = true := by decide +kernel
theorem part78757 : scan (.fork 59 deck) 1 7 5 f78757 4 2401 11932 = true := by decide +kernel
theorem part78759 : scan (.fork 59 deck) 1 7 5 f78759 4 4401 11934 = true := by decide +kernel
theorem part78760 : scan (.fork 59 deck) 1 7 5 f78760 4 5401 11935 = true := by decide +kernel
theorem part78761 : scan (.fork 59 deck) 1 7 5 f78761 4 6401 11936 = true := by decide +kernel
theorem part78762 : scan (.fork 59 deck) 1 7 5 f78762 4 7401 11937 = true := by decide +kernel
theorem part78764 : scan (.fork 59 deck) 1 7 5 f78764 4 9401 11939 = true := by decide +kernel
theorem part78765 : scan (.fork 59 deck) 1 7 5 f78765 4 10401 11940 = true := by decide +kernel
theorem part78766 : scan (.fork 59 deck) 1 7 5 f78766 4 11401 11941 = true := by decide +kernel
theorem part78769 : scan (.fork 59 deck) 1 7 5 f78769 4 14401 11944 = true := by decide +kernel
theorem part78770 : scan (.fork 59 deck) 1 7 5 f78770 4 15401 11945 = true := by decide +kernel
theorem part78771 : scan (.fork 59 deck) 1 7 5 f78771 4 16401 11946 = true := by decide +kernel
theorem part4145 : scan (.fork 59 deck) 1 7 6 f4145 3 401 1193 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78755
  · apply takeCell
    · decide +kernel
    · exact part78756
  · apply takeCell
    · decide +kernel
    · exact part78757
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78759
  · apply takeCell
    · decide +kernel
    · exact part78760
  · apply takeCell
    · decide +kernel
    · exact part78761
  · apply takeCell
    · decide +kernel
    · exact part78762
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78764
  · apply takeCell
    · decide +kernel
    · exact part78765
  · apply takeCell
    · decide +kernel
    · exact part78766
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78769
  · apply takeCell
    · decide +kernel
    · exact part78770
  · apply takeCell
    · decide +kernel
    · exact part78771
  · decide +kernel
  · decide +kernel

theorem part78775 : scan (.fork 59 deck) 1 7 5 f78775 4 1501 11941 = true := by decide +kernel
theorem part78776 : scan (.fork 59 deck) 1 7 5 f78776 4 2501 11942 = true := by decide +kernel
theorem part78778 : scan (.fork 59 deck) 1 7 5 f78778 4 4501 11944 = true := by decide +kernel
theorem part78779 : scan (.fork 59 deck) 1 7 5 f78779 4 5501 11945 = true := by decide +kernel
theorem part78780 : scan (.fork 59 deck) 1 7 5 f78780 4 6501 11946 = true := by decide +kernel
theorem part78781 : scan (.fork 59 deck) 1 7 5 f78781 4 7501 11947 = true := by decide +kernel
theorem part78786 : scan (.fork 59 deck) 1 7 5 f78786 4 12501 11952 = true := by decide +kernel
theorem part78788 : scan (.fork 59 deck) 1 7 5 f78788 4 14501 11954 = true := by decide +kernel
theorem part78789 : scan (.fork 59 deck) 1 7 5 f78789 4 15501 11955 = true := by decide +kernel
theorem part4146 : scan (.fork 59 deck) 1 7 6 f4146 3 501 1194 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78775
  · apply takeCell
    · decide +kernel
    · exact part78776
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78778
  · apply takeCell
    · decide +kernel
    · exact part78779
  · apply takeCell
    · decide +kernel
    · exact part78780
  · apply takeCell
    · decide +kernel
    · exact part78781
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78786
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78788
  · apply takeCell
    · decide +kernel
    · exact part78789
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4147 : scan (.fork 59 deck) 1 7 6 f4147 3 601 1195 = true := by decide +kernel
theorem part78814 : scan (.fork 59 deck) 1 7 5 f78814 4 2701 11962 = true := by decide +kernel
theorem part78815 : scan (.fork 59 deck) 1 7 5 f78815 4 3701 11963 = true := by decide +kernel
theorem part78816 : scan (.fork 59 deck) 1 7 5 f78816 4 4701 11964 = true := by decide +kernel
theorem part78818 : scan (.fork 59 deck) 1 7 5 f78818 4 6701 11966 = true := by decide +kernel
theorem part78821 : scan (.fork 59 deck) 1 7 5 f78821 4 9701 11969 = true := by decide +kernel
theorem part4148 : scan (.fork 59 deck) 1 7 6 f4148 3 701 1196 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78814
  · apply takeCell
    · decide +kernel
    · exact part78815
  · apply takeCell
    · decide +kernel
    · exact part78816
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78818
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78821
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part78833 : scan (.fork 59 deck) 1 7 5 f78833 4 2801 11972 = true := by decide +kernel
theorem part78836 : scan (.fork 59 deck) 1 7 5 f78836 4 5801 11975 = true := by decide +kernel
theorem part78842 : scan (.fork 59 deck) 1 7 5 f78842 4 11801 11981 = true := by decide +kernel
theorem part78848 : scan (.fork 59 deck) 1 7 5 f78848 4 17801 11987 = true := by decide +kernel
theorem part78849 : scan (.fork 59 deck) 1 7 5 f78849 4 18801 11988 = true := by decide +kernel
theorem part4149 : scan (.fork 59 deck) 1 7 6 f4149 3 801 1197 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78833
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78836
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78842
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78848
  · apply takeCell
    · decide +kernel
    · exact part78849

theorem part4150 : scan (.fork 59 deck) 1 7 6 f4150 3 901 1198 = true := by decide +kernel
theorem part78869 : scan (.fork 59 deck) 1 7 5 f78869 4 1001 11990 = true := by decide +kernel
theorem part78870 : scan (.fork 59 deck) 1 7 5 f78870 4 2001 11991 = true := by decide +kernel
theorem part78871 : scan (.fork 59 deck) 1 7 5 f78871 4 3001 11992 = true := by decide +kernel
theorem part78872 : scan (.fork 59 deck) 1 7 5 f78872 4 4001 11993 = true := by decide +kernel
theorem part1498691 : scan (.fork 59 deck) 1 7 4 f1498691 5 100001 119999 = true := by decide +kernel
theorem part1498692 : scan (.fork 59 deck) 1 7 4 f1498692 5 110001 120000 = true := by decide +kernel
theorem part1498696 : scan (.fork 59 deck) 1 7 4 f1498696 5 150001 120004 = true := by decide +kernel
theorem part1498697 : scan (.fork 59 deck) 1 7 4 f1498697 5 160001 120005 = true := by decide +kernel
theorem part1498700 : scan (.fork 59 deck) 1 7 4 f1498700 5 190001 120008 = true := by decide +kernel
theorem part78878 : scan (.fork 59 deck) 1 7 5 f78878 4 10001 11999 = true := by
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
    · exact part1498691
  · apply takeCell
    · decide +kernel
    · exact part1498692
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1498696
  · apply takeCell
    · decide +kernel
    · exact part1498697
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1498700

theorem part78879 : scan (.fork 59 deck) 1 7 5 f78879 4 11001 12000 = true := by decide +kernel
theorem part78880 : scan (.fork 59 deck) 1 7 5 f78880 4 12001 12001 = true := by decide +kernel
theorem part78881 : scan (.fork 59 deck) 1 7 5 f78881 4 13001 12002 = true := by decide +kernel
theorem part78882 : scan (.fork 59 deck) 1 7 5 f78882 4 14001 12003 = true := by decide +kernel
theorem part78883 : scan (.fork 59 deck) 1 7 5 f78883 4 15001 12004 = true := by decide +kernel
theorem part78884 : scan (.fork 59 deck) 1 7 5 f78884 4 16001 12005 = true := by decide +kernel
theorem part78885 : scan (.fork 59 deck) 1 7 5 f78885 4 17001 12006 = true := by decide +kernel
theorem part78886 : scan (.fork 59 deck) 1 7 5 f78886 4 18001 12007 = true := by decide +kernel
theorem part78887 : scan (.fork 59 deck) 1 7 5 f78887 4 19001 12008 = true := by decide +kernel
theorem part4151 : scan (.fork 59 deck) 1 7 6 f4151 3 1001 1199 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78869
  · apply takeCell
    · decide +kernel
    · exact part78870
  · apply takeCell
    · decide +kernel
    · exact part78871
  · apply takeCell
    · decide +kernel
    · exact part78872
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78878
  · apply takeCell
    · decide +kernel
    · exact part78879
  · apply takeCell
    · decide +kernel
    · exact part78880
  · apply takeCell
    · decide +kernel
    · exact part78881
  · apply takeCell
    · decide +kernel
    · exact part78882
  · apply takeCell
    · decide +kernel
    · exact part78883
  · apply takeCell
    · decide +kernel
    · exact part78884
  · apply takeCell
    · decide +kernel
    · exact part78885
  · apply takeCell
    · decide +kernel
    · exact part78886
  · apply takeCell
    · decide +kernel
    · exact part78887

theorem part78888 : scan (.fork 59 deck) 1 7 5 f78888 4 1101 12000 = true := by decide +kernel
theorem part78889 : scan (.fork 59 deck) 1 7 5 f78889 4 2101 12001 = true := by decide +kernel
theorem part78890 : scan (.fork 59 deck) 1 7 5 f78890 4 3101 12002 = true := by decide +kernel
theorem part78891 : scan (.fork 59 deck) 1 7 5 f78891 4 4101 12003 = true := by decide +kernel
theorem part78892 : scan (.fork 59 deck) 1 7 5 f78892 4 5101 12004 = true := by decide +kernel
theorem part78893 : scan (.fork 59 deck) 1 7 5 f78893 4 6101 12005 = true := by decide +kernel
theorem part78894 : scan (.fork 59 deck) 1 7 5 f78894 4 7101 12006 = true := by decide +kernel
theorem part78895 : scan (.fork 59 deck) 1 7 5 f78895 4 8101 12007 = true := by decide +kernel
theorem part78896 : scan (.fork 59 deck) 1 7 5 f78896 4 9101 12008 = true := by decide +kernel
theorem part78897 : scan (.fork 59 deck) 1 7 5 f78897 4 10101 12009 = true := by decide +kernel
theorem part78898 : scan (.fork 59 deck) 1 7 5 f78898 4 11101 12010 = true := by decide +kernel
theorem part78900 : scan (.fork 59 deck) 1 7 5 f78900 4 13101 12012 = true := by decide +kernel
theorem part78901 : scan (.fork 59 deck) 1 7 5 f78901 4 14101 12013 = true := by decide +kernel
theorem part4152 : scan (.fork 59 deck) 1 7 6 f4152 3 1101 1200 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78888
  · apply takeCell
    · decide +kernel
    · exact part78889
  · apply takeCell
    · decide +kernel
    · exact part78890
  · apply takeCell
    · decide +kernel
    · exact part78891
  · apply takeCell
    · decide +kernel
    · exact part78892
  · apply takeCell
    · decide +kernel
    · exact part78893
  · apply takeCell
    · decide +kernel
    · exact part78894
  · apply takeCell
    · decide +kernel
    · exact part78895
  · apply takeCell
    · decide +kernel
    · exact part78896
  · apply takeCell
    · decide +kernel
    · exact part78897
  · apply takeCell
    · decide +kernel
    · exact part78898
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78900
  · apply takeCell
    · decide +kernel
    · exact part78901
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part78907 : scan (.fork 59 deck) 1 7 5 f78907 4 1201 12010 = true := by decide +kernel
theorem part78908 : scan (.fork 59 deck) 1 7 5 f78908 4 2201 12011 = true := by decide +kernel
theorem part78909 : scan (.fork 59 deck) 1 7 5 f78909 4 3201 12012 = true := by decide +kernel
theorem part78914 : scan (.fork 59 deck) 1 7 5 f78914 4 8201 12017 = true := by decide +kernel
theorem part78916 : scan (.fork 59 deck) 1 7 5 f78916 4 10201 12019 = true := by decide +kernel
theorem part78917 : scan (.fork 59 deck) 1 7 5 f78917 4 11201 12020 = true := by decide +kernel
theorem part78919 : scan (.fork 59 deck) 1 7 5 f78919 4 13201 12022 = true := by decide +kernel
theorem part78920 : scan (.fork 59 deck) 1 7 5 f78920 4 14201 12023 = true := by decide +kernel
theorem part78923 : scan (.fork 59 deck) 1 7 5 f78923 4 17201 12026 = true := by decide +kernel
theorem part4153 : scan (.fork 59 deck) 1 7 6 f4153 3 1201 1201 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78907
  · apply takeCell
    · decide +kernel
    · exact part78908
  · apply takeCell
    · decide +kernel
    · exact part78909
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78914
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78916
  · apply takeCell
    · decide +kernel
    · exact part78917
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78919
  · apply takeCell
    · decide +kernel
    · exact part78920
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78923
  · decide +kernel
  · decide +kernel

theorem part78926 : scan (.fork 59 deck) 1 7 5 f78926 4 1301 12020 = true := by decide +kernel
theorem part78928 : scan (.fork 59 deck) 1 7 5 f78928 4 3301 12022 = true := by decide +kernel
theorem part78929 : scan (.fork 59 deck) 1 7 5 f78929 4 4301 12023 = true := by decide +kernel
theorem part78930 : scan (.fork 59 deck) 1 7 5 f78930 4 5301 12024 = true := by decide +kernel
theorem part78931 : scan (.fork 59 deck) 1 7 5 f78931 4 6301 12025 = true := by decide +kernel
theorem part78932 : scan (.fork 59 deck) 1 7 5 f78932 4 7301 12026 = true := by decide +kernel
theorem part78933 : scan (.fork 59 deck) 1 7 5 f78933 4 8301 12027 = true := by decide +kernel
theorem part78934 : scan (.fork 59 deck) 1 7 5 f78934 4 9301 12028 = true := by decide +kernel
theorem part78938 : scan (.fork 59 deck) 1 7 5 f78938 4 13301 12032 = true := by decide +kernel
theorem part78939 : scan (.fork 59 deck) 1 7 5 f78939 4 14301 12033 = true := by decide +kernel
theorem part78940 : scan (.fork 59 deck) 1 7 5 f78940 4 15301 12034 = true := by decide +kernel
theorem part78941 : scan (.fork 59 deck) 1 7 5 f78941 4 16301 12035 = true := by decide +kernel
theorem part78942 : scan (.fork 59 deck) 1 7 5 f78942 4 17301 12036 = true := by decide +kernel
theorem part4154 : scan (.fork 59 deck) 1 7 6 f4154 3 1301 1202 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78926
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78928
  · apply takeCell
    · decide +kernel
    · exact part78929
  · apply takeCell
    · decide +kernel
    · exact part78930
  · apply takeCell
    · decide +kernel
    · exact part78931
  · apply takeCell
    · decide +kernel
    · exact part78932
  · apply takeCell
    · decide +kernel
    · exact part78933
  · apply takeCell
    · decide +kernel
    · exact part78934
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78938
  · apply takeCell
    · decide +kernel
    · exact part78939
  · apply takeCell
    · decide +kernel
    · exact part78940
  · apply takeCell
    · decide +kernel
    · exact part78941
  · apply takeCell
    · decide +kernel
    · exact part78942
  · decide +kernel
  · decide +kernel

theorem part78947 : scan (.fork 59 deck) 1 7 5 f78947 4 3401 12032 = true := by decide +kernel
theorem part78948 : scan (.fork 59 deck) 1 7 5 f78948 4 4401 12033 = true := by decide +kernel
theorem part78949 : scan (.fork 59 deck) 1 7 5 f78949 4 5401 12034 = true := by decide +kernel
theorem part78954 : scan (.fork 59 deck) 1 7 5 f78954 4 10401 12039 = true := by decide +kernel
theorem part4155 : scan (.fork 59 deck) 1 7 6 f4155 3 1401 1203 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78947
  · apply takeCell
    · decide +kernel
    · exact part78948
  · apply takeCell
    · decide +kernel
    · exact part78949
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78954
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4156 : scan (.fork 59 deck) 1 7 6 f4156 3 1501 1204 = true := by decide +kernel
theorem part78988 : scan (.fork 59 deck) 1 7 5 f78988 4 6601 12055 = true := by decide +kernel
theorem part78990 : scan (.fork 59 deck) 1 7 5 f78990 4 8601 12057 = true := by decide +kernel
theorem part78991 : scan (.fork 59 deck) 1 7 5 f78991 4 9601 12058 = true := by decide +kernel
theorem part78992 : scan (.fork 59 deck) 1 7 5 f78992 4 10601 12059 = true := by decide +kernel
theorem part78998 : scan (.fork 59 deck) 1 7 5 f78998 4 16601 12065 = true := by decide +kernel
theorem part78999 : scan (.fork 59 deck) 1 7 5 f78999 4 17601 12066 = true := by decide +kernel
theorem part79000 : scan (.fork 59 deck) 1 7 5 f79000 4 18601 12067 = true := by decide +kernel
theorem part79001 : scan (.fork 59 deck) 1 7 5 f79001 4 19601 12068 = true := by decide +kernel
theorem part4157 : scan (.fork 59 deck) 1 7 6 f4157 3 1601 1205 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78988
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78990
  · apply takeCell
    · decide +kernel
    · exact part78991
  · apply takeCell
    · decide +kernel
    · exact part78992
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78998
  · apply takeCell
    · decide +kernel
    · exact part78999
  · apply takeCell
    · decide +kernel
    · exact part79000
  · apply takeCell
    · decide +kernel
    · exact part79001

theorem part4158 : scan (.fork 59 deck) 1 7 6 f4158 3 1701 1206 = true := by decide +kernel
theorem part79021 : scan (.fork 59 deck) 1 7 5 f79021 4 1801 12070 = true := by decide +kernel
theorem part79022 : scan (.fork 59 deck) 1 7 5 f79022 4 2801 12071 = true := by decide +kernel
theorem part79023 : scan (.fork 59 deck) 1 7 5 f79023 4 3801 12072 = true := by decide +kernel
theorem part79024 : scan (.fork 59 deck) 1 7 5 f79024 4 4801 12073 = true := by decide +kernel
theorem part79030 : scan (.fork 59 deck) 1 7 5 f79030 4 10801 12079 = true := by decide +kernel
theorem part79038 : scan (.fork 59 deck) 1 7 5 f79038 4 18801 12087 = true := by decide +kernel
theorem part79039 : scan (.fork 59 deck) 1 7 5 f79039 4 19801 12088 = true := by decide +kernel
theorem part4159 : scan (.fork 59 deck) 1 7 6 f4159 3 1801 1207 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part79021
  · apply takeCell
    · decide +kernel
    · exact part79022
  · apply takeCell
    · decide +kernel
    · exact part79023
  · apply takeCell
    · decide +kernel
    · exact part79024
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part79030
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part79038
  · apply takeCell
    · decide +kernel
    · exact part79039

theorem part79042 : scan (.fork 59 deck) 1 7 5 f79042 4 3901 12082 = true := by decide +kernel
theorem part79043 : scan (.fork 59 deck) 1 7 5 f79043 4 4901 12083 = true := by decide +kernel
theorem part79047 : scan (.fork 59 deck) 1 7 5 f79047 4 8901 12087 = true := by decide +kernel
theorem part79048 : scan (.fork 59 deck) 1 7 5 f79048 4 9901 12088 = true := by decide +kernel
theorem part79056 : scan (.fork 59 deck) 1 7 5 f79056 4 17901 12096 = true := by decide +kernel
theorem part4160 : scan (.fork 59 deck) 1 7 6 f4160 3 1901 1208 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part79042
  · apply takeCell
    · decide +kernel
    · exact part79043
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part79047
  · apply takeCell
    · decide +kernel
    · exact part79048
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part79056
  · decide +kernel
  · decide +kernel

theorem part218 : scan (.fork 59 deck) 1 7 7 f218 2 101 119 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4142
  · apply takeCell
    · decide +kernel
    · exact part4143
  · apply takeCell
    · decide +kernel
    · exact part4144
  · apply takeCell
    · decide +kernel
    · exact part4145
  · apply takeCell
    · decide +kernel
    · exact part4146
  · apply takeCell
    · decide +kernel
    · exact part4147
  · apply takeCell
    · decide +kernel
    · exact part4148
  · apply takeCell
    · decide +kernel
    · exact part4149
  · apply takeCell
    · decide +kernel
    · exact part4150
  · apply takeCell
    · decide +kernel
    · exact part4151
  · apply takeCell
    · decide +kernel
    · exact part4152
  · apply takeCell
    · decide +kernel
    · exact part4153
  · apply takeCell
    · decide +kernel
    · exact part4154
  · apply takeCell
    · decide +kernel
    · exact part4155
  · apply takeCell
    · decide +kernel
    · exact part4156
  · apply takeCell
    · decide +kernel
    · exact part4157
  · apply takeCell
    · decide +kernel
    · exact part4158
  · apply takeCell
    · decide +kernel
    · exact part4159
  · apply takeCell
    · decide +kernel
    · exact part4160

theorem part4162 : scan (.fork 59 deck) 1 7 6 f4162 3 211 1201 = true := by decide +kernel
theorem part4163 : scan (.fork 59 deck) 1 7 6 f4163 3 311 1202 = true := by decide +kernel
theorem part4167 : scan (.fork 59 deck) 1 7 6 f4167 3 711 1206 = true := by decide +kernel
theorem part4168 : scan (.fork 59 deck) 1 7 6 f4168 3 811 1207 = true := by decide +kernel
theorem part4169 : scan (.fork 59 deck) 1 7 6 f4169 3 911 1208 = true := by decide +kernel
theorem part4170 : scan (.fork 59 deck) 1 7 6 f4170 3 1011 1209 = true := by decide +kernel
theorem part4171 : scan (.fork 59 deck) 1 7 6 f4171 3 1111 1210 = true := by decide +kernel
theorem part4176 : scan (.fork 59 deck) 1 7 6 f4176 3 1611 1215 = true := by decide +kernel
theorem part79392 : scan (.fork 59 deck) 1 7 5 f79392 4 11811 12180 = true := by decide +kernel
theorem part79393 : scan (.fork 59 deck) 1 7 5 f79393 4 12811 12181 = true := by decide +kernel
theorem part79394 : scan (.fork 59 deck) 1 7 5 f79394 4 13811 12182 = true := by decide +kernel
theorem part4178 : scan (.fork 59 deck) 1 7 6 f4178 3 1811 1217 = true := by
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
    · exact part79392
  · apply takeCell
    · decide +kernel
    · exact part79393
  · apply takeCell
    · decide +kernel
    · exact part79394
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4179 : scan (.fork 59 deck) 1 7 6 f4179 3 1911 1218 = true := by decide +kernel
theorem part219 : scan (.fork 59 deck) 1 7 7 f219 2 111 120 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4162
  · apply takeCell
    · decide +kernel
    · exact part4163
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4167
  · apply takeCell
    · decide +kernel
    · exact part4168
  · apply takeCell
    · decide +kernel
    · exact part4169
  · apply takeCell
    · decide +kernel
    · exact part4170
  · apply takeCell
    · decide +kernel
    · exact part4171
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4176
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4178
  · apply takeCell
    · decide +kernel
    · exact part4179

theorem part220 : scan (.fork 59 deck) 1 7 7 f220 2 121 121 = true := by decide +kernel
theorem part81158 : scan (.fork 59 deck) 1 7 5 f81158 4 10661 12659 = true := by decide +kernel
theorem part81160 : scan (.fork 59 deck) 1 7 5 f81160 4 12661 12661 = true := by decide +kernel
theorem part81161 : scan (.fork 59 deck) 1 7 5 f81161 4 13661 12662 = true := by decide +kernel
theorem part81162 : scan (.fork 59 deck) 1 7 5 f81162 4 14661 12663 = true := by decide +kernel
theorem part81163 : scan (.fork 59 deck) 1 7 5 f81163 4 15661 12664 = true := by decide +kernel
theorem part4271 : scan (.fork 59 deck) 1 7 6 f4271 3 1661 1265 = true := by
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
    · exact part81158
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81160
  · apply takeCell
    · decide +kernel
    · exact part81161
  · apply takeCell
    · decide +kernel
    · exact part81162
  · apply takeCell
    · decide +kernel
    · exact part81163
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part81168 : scan (.fork 59 deck) 1 7 5 f81168 4 1761 12660 = true := by decide +kernel
theorem part81169 : scan (.fork 59 deck) 1 7 5 f81169 4 2761 12661 = true := by decide +kernel
theorem part81170 : scan (.fork 59 deck) 1 7 5 f81170 4 3761 12662 = true := by decide +kernel
theorem part81171 : scan (.fork 59 deck) 1 7 5 f81171 4 4761 12663 = true := by decide +kernel
theorem part81174 : scan (.fork 59 deck) 1 7 5 f81174 4 7761 12666 = true := by decide +kernel
theorem part81176 : scan (.fork 59 deck) 1 7 5 f81176 4 9761 12668 = true := by decide +kernel
theorem part81177 : scan (.fork 59 deck) 1 7 5 f81177 4 10761 12669 = true := by decide +kernel
theorem part81178 : scan (.fork 59 deck) 1 7 5 f81178 4 11761 12670 = true := by decide +kernel
theorem part81179 : scan (.fork 59 deck) 1 7 5 f81179 4 12761 12671 = true := by decide +kernel
theorem part81185 : scan (.fork 59 deck) 1 7 5 f81185 4 18761 12677 = true := by decide +kernel
theorem part81186 : scan (.fork 59 deck) 1 7 5 f81186 4 19761 12678 = true := by decide +kernel
theorem part4272 : scan (.fork 59 deck) 1 7 6 f4272 3 1761 1266 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part81168
  · apply takeCell
    · decide +kernel
    · exact part81169
  · apply takeCell
    · decide +kernel
    · exact part81170
  · apply takeCell
    · decide +kernel
    · exact part81171
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81174
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81176
  · apply takeCell
    · decide +kernel
    · exact part81177
  · apply takeCell
    · decide +kernel
    · exact part81178
  · apply takeCell
    · decide +kernel
    · exact part81179
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81185
  · apply takeCell
    · decide +kernel
    · exact part81186

theorem part81192 : scan (.fork 59 deck) 1 7 5 f81192 4 6861 12675 = true := by decide +kernel
theorem part81193 : scan (.fork 59 deck) 1 7 5 f81193 4 7861 12676 = true := by decide +kernel
theorem part81194 : scan (.fork 59 deck) 1 7 5 f81194 4 8861 12677 = true := by decide +kernel
theorem part81200 : scan (.fork 59 deck) 1 7 5 f81200 4 14861 12683 = true := by decide +kernel
theorem part81201 : scan (.fork 59 deck) 1 7 5 f81201 4 15861 12684 = true := by decide +kernel
theorem part81202 : scan (.fork 59 deck) 1 7 5 f81202 4 16861 12685 = true := by decide +kernel
theorem part81204 : scan (.fork 59 deck) 1 7 5 f81204 4 18861 12687 = true := by decide +kernel
theorem part4273 : scan (.fork 59 deck) 1 7 6 f4273 3 1861 1267 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81192
  · apply takeCell
    · decide +kernel
    · exact part81193
  · apply takeCell
    · decide +kernel
    · exact part81194
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81200
  · apply takeCell
    · decide +kernel
    · exact part81201
  · apply takeCell
    · decide +kernel
    · exact part81202
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81204
  · decide +kernel

theorem part81208 : scan (.fork 59 deck) 1 7 5 f81208 4 3961 12682 = true := by decide +kernel
theorem part81209 : scan (.fork 59 deck) 1 7 5 f81209 4 4961 12683 = true := by decide +kernel
theorem part81216 : scan (.fork 59 deck) 1 7 5 f81216 4 11961 12690 = true := by decide +kernel
theorem part81217 : scan (.fork 59 deck) 1 7 5 f81217 4 12961 12691 = true := by decide +kernel
theorem part81218 : scan (.fork 59 deck) 1 7 5 f81218 4 13961 12692 = true := by decide +kernel
theorem part81219 : scan (.fork 59 deck) 1 7 5 f81219 4 14961 12693 = true := by decide +kernel
theorem part4274 : scan (.fork 59 deck) 1 7 6 f4274 3 1961 1268 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81208
  · apply takeCell
    · decide +kernel
    · exact part81209
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part81216
  · apply takeCell
    · decide +kernel
    · exact part81217
  · apply takeCell
    · decide +kernel
    · exact part81218
  · apply takeCell
    · decide +kernel
    · exact part81219
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part224 : scan (.fork 59 deck) 1 7 7 f224 2 161 125 = true := by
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
    · exact part4271
  · apply takeCell
    · decide +kernel
    · exact part4272
  · apply takeCell
    · decide +kernel
    · exact part4273
  · apply takeCell
    · decide +kernel
    · exact part4274

theorem part11 : scan (.fork 59 deck) 1 7 8 f11 1 11 11 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part209
  · apply takeCell
    · decide +kernel
    · exact part210
  · apply takeCell
    · decide +kernel
    · exact part211
  · apply takeCell
    · decide +kernel
    · exact part212
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part214
  · apply takeCell
    · decide +kernel
    · exact part215
  · apply takeCell
    · decide +kernel
    · exact part216
  · apply takeCell
    · decide +kernel
    · exact part217
  · apply takeCell
    · decide +kernel
    · exact part218
  · apply takeCell
    · decide +kernel
    · exact part219
  · apply takeCell
    · decide +kernel
    · exact part220
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part224
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FourPhase.Prefix.Numeric.CardsSeven
