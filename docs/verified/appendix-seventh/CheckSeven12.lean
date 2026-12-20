import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part229 : scan (.fork 59 deck) 1 7 7 f229 2 22 121 = true := by decide +kernel
theorem part230 : scan (.fork 59 deck) 1 7 7 f230 2 32 122 = true := by decide +kernel
theorem part231 : scan (.fork 59 deck) 1 7 7 f231 2 42 123 = true := by decide +kernel
theorem part83847 : scan (.fork 59 deck) 1 7 5 f83847 4 552 12450 = true := by decide +kernel
theorem part83855 : scan (.fork 59 deck) 1 7 5 f83855 4 8552 12458 = true := by decide +kernel
theorem part83856 : scan (.fork 59 deck) 1 7 5 f83856 4 9552 12459 = true := by decide +kernel
theorem part83858 : scan (.fork 59 deck) 1 7 5 f83858 4 11552 12461 = true := by decide +kernel
theorem part83859 : scan (.fork 59 deck) 1 7 5 f83859 4 12552 12462 = true := by decide +kernel
theorem part83860 : scan (.fork 59 deck) 1 7 5 f83860 4 13552 12463 = true := by decide +kernel
theorem part83864 : scan (.fork 59 deck) 1 7 5 f83864 4 17552 12467 = true := by decide +kernel
theorem part4413 : scan (.fork 59 deck) 1 7 6 f4413 3 552 1245 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part83847
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part83855
  · apply takeCell
    · decide +kernel
    · exact part83856
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part83858
  · apply takeCell
    · decide +kernel
    · exact part83859
  · apply takeCell
    · decide +kernel
    · exact part83860
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part83864
  · decide +kernel

theorem part83866 : scan (.fork 59 deck) 1 7 5 f83866 4 652 12460 = true := by decide +kernel
theorem part83867 : scan (.fork 59 deck) 1 7 5 f83867 4 1652 12461 = true := by decide +kernel
theorem part83868 : scan (.fork 59 deck) 1 7 5 f83868 4 2652 12462 = true := by decide +kernel
theorem part83872 : scan (.fork 59 deck) 1 7 5 f83872 4 6652 12466 = true := by decide +kernel
theorem part83874 : scan (.fork 59 deck) 1 7 5 f83874 4 8652 12468 = true := by decide +kernel
theorem part83876 : scan (.fork 59 deck) 1 7 5 f83876 4 10652 12470 = true := by decide +kernel
theorem part83884 : scan (.fork 59 deck) 1 7 5 f83884 4 18652 12478 = true := by decide +kernel
theorem part4414 : scan (.fork 59 deck) 1 7 6 f4414 3 652 1246 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part83866
  · apply takeCell
    · decide +kernel
    · exact part83867
  · apply takeCell
    · decide +kernel
    · exact part83868
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part83872
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part83874
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part83876
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part83884

theorem part4416 : scan (.fork 59 deck) 1 7 6 f4416 3 852 1248 = true := by decide +kernel
theorem part4420 : scan (.fork 59 deck) 1 7 6 f4420 3 1252 1252 = true := by decide +kernel
theorem part83999 : scan (.fork 59 deck) 1 7 5 f83999 4 1352 12530 = true := by decide +kernel
theorem part84000 : scan (.fork 59 deck) 1 7 5 f84000 4 2352 12531 = true := by decide +kernel
theorem part84001 : scan (.fork 59 deck) 1 7 5 f84001 4 3352 12532 = true := by decide +kernel
theorem part84003 : scan (.fork 59 deck) 1 7 5 f84003 4 5352 12534 = true := by decide +kernel
theorem part84008 : scan (.fork 59 deck) 1 7 5 f84008 4 10352 12539 = true := by decide +kernel
theorem part84010 : scan (.fork 59 deck) 1 7 5 f84010 4 12352 12541 = true := by decide +kernel
theorem part84011 : scan (.fork 59 deck) 1 7 5 f84011 4 13352 12542 = true := by decide +kernel
theorem part4421 : scan (.fork 59 deck) 1 7 6 f4421 3 1352 1253 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part83999
  · apply takeCell
    · decide +kernel
    · exact part84000
  · apply takeCell
    · decide +kernel
    · exact part84001
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84003
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84008
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84010
  · apply takeCell
    · decide +kernel
    · exact part84011
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4422 : scan (.fork 59 deck) 1 7 6 f4422 3 1452 1254 = true := by decide +kernel
theorem part4424 : scan (.fork 59 deck) 1 7 6 f4424 3 1652 1256 = true := by decide +kernel
theorem part232 : scan (.fork 59 deck) 1 7 7 f232 2 52 124 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4413
  · apply takeCell
    · decide +kernel
    · exact part4414
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4416
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4420
  · apply takeCell
    · decide +kernel
    · exact part4421
  · apply takeCell
    · decide +kernel
    · exact part4422
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4424
  · decide +kernel
  · decide +kernel

theorem part233 : scan (.fork 59 deck) 1 7 7 f233 2 62 125 = true := by decide +kernel
theorem part4446 : scan (.fork 59 deck) 1 7 6 f4446 3 72 1260 = true := by decide +kernel
theorem part4447 : scan (.fork 59 deck) 1 7 6 f4447 3 172 1261 = true := by decide +kernel
theorem part4448 : scan (.fork 59 deck) 1 7 6 f4448 3 272 1262 = true := by decide +kernel
theorem part4450 : scan (.fork 59 deck) 1 7 6 f4450 3 472 1264 = true := by decide +kernel
theorem part4451 : scan (.fork 59 deck) 1 7 6 f4451 3 572 1265 = true := by decide +kernel
theorem part4452 : scan (.fork 59 deck) 1 7 6 f4452 3 672 1266 = true := by decide +kernel
theorem part84610 : scan (.fork 59 deck) 1 7 5 f84610 4 3772 12673 = true := by decide +kernel
theorem part84611 : scan (.fork 59 deck) 1 7 5 f84611 4 4772 12674 = true := by decide +kernel
theorem part84618 : scan (.fork 59 deck) 1 7 5 f84618 4 11772 12681 = true := by decide +kernel
theorem part84619 : scan (.fork 59 deck) 1 7 5 f84619 4 12772 12682 = true := by decide +kernel
theorem part4453 : scan (.fork 59 deck) 1 7 6 f4453 3 772 1267 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84610
  · apply takeCell
    · decide +kernel
    · exact part84611
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84618
  · apply takeCell
    · decide +kernel
    · exact part84619
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part84628 : scan (.fork 59 deck) 1 7 5 f84628 4 2872 12682 = true := by decide +kernel
theorem part84634 : scan (.fork 59 deck) 1 7 5 f84634 4 8872 12688 = true := by decide +kernel
theorem part84636 : scan (.fork 59 deck) 1 7 5 f84636 4 10872 12690 = true := by decide +kernel
theorem part84637 : scan (.fork 59 deck) 1 7 5 f84637 4 11872 12691 = true := by decide +kernel
theorem part4454 : scan (.fork 59 deck) 1 7 6 f4454 3 872 1268 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84628
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84634
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84636
  · apply takeCell
    · decide +kernel
    · exact part84637
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4455 : scan (.fork 59 deck) 1 7 6 f4455 3 972 1269 = true := by decide +kernel
theorem part84674 : scan (.fork 59 deck) 1 7 5 f84674 4 11072 12710 = true := by decide +kernel
theorem part84675 : scan (.fork 59 deck) 1 7 5 f84675 4 12072 12711 = true := by decide +kernel
theorem part84676 : scan (.fork 59 deck) 1 7 5 f84676 4 13072 12712 = true := by decide +kernel
theorem part4456 : scan (.fork 59 deck) 1 7 6 f4456 3 1072 1270 = true := by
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
    · exact part84674
  · apply takeCell
    · decide +kernel
    · exact part84675
  · apply takeCell
    · decide +kernel
    · exact part84676
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4459 : scan (.fork 59 deck) 1 7 6 f4459 3 1372 1273 = true := by decide +kernel
theorem part4460 : scan (.fork 59 deck) 1 7 6 f4460 3 1472 1274 = true := by decide +kernel
theorem part84763 : scan (.fork 59 deck) 1 7 5 f84763 4 5572 12754 = true := by decide +kernel
theorem part84764 : scan (.fork 59 deck) 1 7 5 f84764 4 6572 12755 = true := by decide +kernel
theorem part84765 : scan (.fork 59 deck) 1 7 5 f84765 4 7572 12756 = true := by decide +kernel
theorem part84771 : scan (.fork 59 deck) 1 7 5 f84771 4 13572 12762 = true := by decide +kernel
theorem part4461 : scan (.fork 59 deck) 1 7 6 f4461 3 1572 1275 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84763
  · apply takeCell
    · decide +kernel
    · exact part84764
  · apply takeCell
    · decide +kernel
    · exact part84765
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84771
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4462 : scan (.fork 59 deck) 1 7 6 f4462 3 1672 1276 = true := by decide +kernel
theorem part4464 : scan (.fork 59 deck) 1 7 6 f4464 3 1872 1278 = true := by decide +kernel
theorem part234 : scan (.fork 59 deck) 1 7 7 f234 2 72 126 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4446
  · apply takeCell
    · decide +kernel
    · exact part4447
  · apply takeCell
    · decide +kernel
    · exact part4448
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4450
  · apply takeCell
    · decide +kernel
    · exact part4451
  · apply takeCell
    · decide +kernel
    · exact part4452
  · apply takeCell
    · decide +kernel
    · exact part4453
  · apply takeCell
    · decide +kernel
    · exact part4454
  · apply takeCell
    · decide +kernel
    · exact part4455
  · apply takeCell
    · decide +kernel
    · exact part4456
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4459
  · apply takeCell
    · decide +kernel
    · exact part4460
  · apply takeCell
    · decide +kernel
    · exact part4461
  · apply takeCell
    · decide +kernel
    · exact part4462
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4464

theorem part4467 : scan (.fork 59 deck) 1 7 6 f4467 3 282 1272 = true := by decide +kernel
theorem part4468 : scan (.fork 59 deck) 1 7 6 f4468 3 382 1273 = true := by decide +kernel
theorem part4469 : scan (.fork 59 deck) 1 7 6 f4469 3 482 1274 = true := by decide +kernel
theorem part4470 : scan (.fork 59 deck) 1 7 6 f4470 3 582 1275 = true := by decide +kernel
theorem part84952 : scan (.fork 59 deck) 1 7 5 f84952 4 3682 12763 = true := by decide +kernel
theorem part84960 : scan (.fork 59 deck) 1 7 5 f84960 4 11682 12771 = true := by decide +kernel
theorem part84961 : scan (.fork 59 deck) 1 7 5 f84961 4 12682 12772 = true := by decide +kernel
theorem part4471 : scan (.fork 59 deck) 1 7 6 f4471 3 682 1276 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84952
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part84960
  · apply takeCell
    · decide +kernel
    · exact part84961
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4474 : scan (.fork 59 deck) 1 7 6 f4474 3 982 1279 = true := by decide +kernel
theorem part85066 : scan (.fork 59 deck) 1 7 5 f85066 4 4282 12823 = true := by decide +kernel
theorem part85070 : scan (.fork 59 deck) 1 7 5 f85070 4 8282 12827 = true := by decide +kernel
theorem part85071 : scan (.fork 59 deck) 1 7 5 f85071 4 9282 12828 = true := by decide +kernel
theorem part85072 : scan (.fork 59 deck) 1 7 5 f85072 4 10282 12829 = true := by decide +kernel
theorem part85073 : scan (.fork 59 deck) 1 7 5 f85073 4 11282 12830 = true := by decide +kernel
theorem part85074 : scan (.fork 59 deck) 1 7 5 f85074 4 12282 12831 = true := by decide +kernel
theorem part85078 : scan (.fork 59 deck) 1 7 5 f85078 4 16282 12835 = true := by decide +kernel
theorem part85079 : scan (.fork 59 deck) 1 7 5 f85079 4 17282 12836 = true := by decide +kernel
theorem part85080 : scan (.fork 59 deck) 1 7 5 f85080 4 18282 12837 = true := by decide +kernel
theorem part85081 : scan (.fork 59 deck) 1 7 5 f85081 4 19282 12838 = true := by decide +kernel
theorem part4477 : scan (.fork 59 deck) 1 7 6 f4477 3 1282 1282 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part85066
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part85070
  · apply takeCell
    · decide +kernel
    · exact part85071
  · apply takeCell
    · decide +kernel
    · exact part85072
  · apply takeCell
    · decide +kernel
    · exact part85073
  · apply takeCell
    · decide +kernel
    · exact part85074
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part85078
  · apply takeCell
    · decide +kernel
    · exact part85079
  · apply takeCell
    · decide +kernel
    · exact part85080
  · apply takeCell
    · decide +kernel
    · exact part85081

theorem part4478 : scan (.fork 59 deck) 1 7 6 f4478 3 1382 1283 = true := by decide +kernel
theorem part4479 : scan (.fork 59 deck) 1 7 6 f4479 3 1482 1284 = true := by decide +kernel
theorem part85132 : scan (.fork 59 deck) 1 7 5 f85132 4 13582 12862 = true := by decide +kernel
theorem part85134 : scan (.fork 59 deck) 1 7 5 f85134 4 15582 12864 = true := by decide +kernel
theorem part85135 : scan (.fork 59 deck) 1 7 5 f85135 4 16582 12865 = true := by decide +kernel
theorem part85136 : scan (.fork 59 deck) 1 7 5 f85136 4 17582 12866 = true := by decide +kernel
theorem part85137 : scan (.fork 59 deck) 1 7 5 f85137 4 18582 12867 = true := by decide +kernel
theorem part85138 : scan (.fork 59 deck) 1 7 5 f85138 4 19582 12868 = true := by decide +kernel
theorem part4480 : scan (.fork 59 deck) 1 7 6 f4480 3 1582 1285 = true := by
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
    · exact part85132
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part85134
  · apply takeCell
    · decide +kernel
    · exact part85135
  · apply takeCell
    · decide +kernel
    · exact part85136
  · apply takeCell
    · decide +kernel
    · exact part85137
  · apply takeCell
    · decide +kernel
    · exact part85138

theorem part235 : scan (.fork 59 deck) 1 7 7 f235 2 82 127 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4467
  · apply takeCell
    · decide +kernel
    · exact part4468
  · apply takeCell
    · decide +kernel
    · exact part4469
  · apply takeCell
    · decide +kernel
    · exact part4470
  · apply takeCell
    · decide +kernel
    · exact part4471
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4474
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4477
  · apply takeCell
    · decide +kernel
    · exact part4478
  · apply takeCell
    · decide +kernel
    · exact part4479
  · apply takeCell
    · decide +kernel
    · exact part4480
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part238 : scan (.fork 59 deck) 1 7 7 f238 2 112 130 = true := by decide +kernel
theorem part86280 : scan (.fork 59 deck) 1 7 5 f86280 4 1122 13101 = true := by decide +kernel
theorem part86281 : scan (.fork 59 deck) 1 7 5 f86281 4 2122 13102 = true := by decide +kernel
theorem part86282 : scan (.fork 59 deck) 1 7 5 f86282 4 3122 13103 = true := by decide +kernel
theorem part86284 : scan (.fork 59 deck) 1 7 5 f86284 4 5122 13105 = true := by decide +kernel
theorem part86285 : scan (.fork 59 deck) 1 7 5 f86285 4 6122 13106 = true := by decide +kernel
theorem part86286 : scan (.fork 59 deck) 1 7 5 f86286 4 7122 13107 = true := by decide +kernel
theorem part86288 : scan (.fork 59 deck) 1 7 5 f86288 4 9122 13109 = true := by decide +kernel
theorem part86289 : scan (.fork 59 deck) 1 7 5 f86289 4 10122 13110 = true := by decide +kernel
theorem part86291 : scan (.fork 59 deck) 1 7 5 f86291 4 12122 13112 = true := by decide +kernel
theorem part86294 : scan (.fork 59 deck) 1 7 5 f86294 4 15122 13115 = true := by decide +kernel
theorem part86295 : scan (.fork 59 deck) 1 7 5 f86295 4 16122 13116 = true := by decide +kernel
theorem part86297 : scan (.fork 59 deck) 1 7 5 f86297 4 18122 13118 = true := by decide +kernel
theorem part4541 : scan (.fork 59 deck) 1 7 6 f4541 3 122 1310 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86280
  · apply takeCell
    · decide +kernel
    · exact part86281
  · apply takeCell
    · decide +kernel
    · exact part86282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86284
  · apply takeCell
    · decide +kernel
    · exact part86285
  · apply takeCell
    · decide +kernel
    · exact part86286
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86288
  · apply takeCell
    · decide +kernel
    · exact part86289
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86291
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86294
  · apply takeCell
    · decide +kernel
    · exact part86295
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86297

theorem part4542 : scan (.fork 59 deck) 1 7 6 f4542 3 222 1311 = true := by decide +kernel
theorem part86322 : scan (.fork 59 deck) 1 7 5 f86322 4 5322 13125 = true := by decide +kernel
theorem part86328 : scan (.fork 59 deck) 1 7 5 f86328 4 11322 13131 = true := by decide +kernel
theorem part86329 : scan (.fork 59 deck) 1 7 5 f86329 4 12322 13132 = true := by decide +kernel
theorem part86331 : scan (.fork 59 deck) 1 7 5 f86331 4 14322 13134 = true := by decide +kernel
theorem part86333 : scan (.fork 59 deck) 1 7 5 f86333 4 16322 13136 = true := by decide +kernel
theorem part4543 : scan (.fork 59 deck) 1 7 6 f4543 3 322 1312 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86322
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86328
  · apply takeCell
    · decide +kernel
    · exact part86329
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86331
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86333
  · decide +kernel
  · decide +kernel

theorem part86336 : scan (.fork 59 deck) 1 7 5 f86336 4 422 13130 = true := by decide +kernel
theorem part86337 : scan (.fork 59 deck) 1 7 5 f86337 4 1422 13131 = true := by decide +kernel
theorem part86338 : scan (.fork 59 deck) 1 7 5 f86338 4 2422 13132 = true := by decide +kernel
theorem part86339 : scan (.fork 59 deck) 1 7 5 f86339 4 3422 13133 = true := by decide +kernel
theorem part4544 : scan (.fork 59 deck) 1 7 6 f4544 3 422 1313 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86336
  · apply takeCell
    · decide +kernel
    · exact part86337
  · apply takeCell
    · decide +kernel
    · exact part86338
  · apply takeCell
    · decide +kernel
    · exact part86339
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

theorem part86360 : scan (.fork 59 deck) 1 7 5 f86360 4 5522 13145 = true := by decide +kernel
theorem part86363 : scan (.fork 59 deck) 1 7 5 f86363 4 8522 13148 = true := by decide +kernel
theorem part86364 : scan (.fork 59 deck) 1 7 5 f86364 4 9522 13149 = true := by decide +kernel
theorem part86365 : scan (.fork 59 deck) 1 7 5 f86365 4 10522 13150 = true := by decide +kernel
theorem part86366 : scan (.fork 59 deck) 1 7 5 f86366 4 11522 13151 = true := by decide +kernel
theorem part86367 : scan (.fork 59 deck) 1 7 5 f86367 4 12522 13152 = true := by decide +kernel
theorem part86369 : scan (.fork 59 deck) 1 7 5 f86369 4 14522 13154 = true := by decide +kernel
theorem part86372 : scan (.fork 59 deck) 1 7 5 f86372 4 17522 13157 = true := by decide +kernel
theorem part86373 : scan (.fork 59 deck) 1 7 5 f86373 4 18522 13158 = true := by decide +kernel
theorem part4545 : scan (.fork 59 deck) 1 7 6 f4545 3 522 1314 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86360
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86363
  · apply takeCell
    · decide +kernel
    · exact part86364
  · apply takeCell
    · decide +kernel
    · exact part86365
  · apply takeCell
    · decide +kernel
    · exact part86366
  · apply takeCell
    · decide +kernel
    · exact part86367
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86369
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86372
  · apply takeCell
    · decide +kernel
    · exact part86373

theorem part86374 : scan (.fork 59 deck) 1 7 5 f86374 4 622 13150 = true := by decide +kernel
theorem part86378 : scan (.fork 59 deck) 1 7 5 f86378 4 4622 13154 = true := by decide +kernel
theorem part86379 : scan (.fork 59 deck) 1 7 5 f86379 4 5622 13155 = true := by decide +kernel
theorem part4546 : scan (.fork 59 deck) 1 7 6 f4546 3 622 1315 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86374
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86378
  · apply takeCell
    · decide +kernel
    · exact part86379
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

theorem part86400 : scan (.fork 59 deck) 1 7 5 f86400 4 7722 13167 = true := by decide +kernel
theorem part86402 : scan (.fork 59 deck) 1 7 5 f86402 4 9722 13169 = true := by decide +kernel
theorem part86403 : scan (.fork 59 deck) 1 7 5 f86403 4 10722 13170 = true := by decide +kernel
theorem part86404 : scan (.fork 59 deck) 1 7 5 f86404 4 11722 13171 = true := by decide +kernel
theorem part86405 : scan (.fork 59 deck) 1 7 5 f86405 4 12722 13172 = true := by decide +kernel
theorem part86406 : scan (.fork 59 deck) 1 7 5 f86406 4 13722 13173 = true := by decide +kernel
theorem part86408 : scan (.fork 59 deck) 1 7 5 f86408 4 15722 13175 = true := by decide +kernel
theorem part86410 : scan (.fork 59 deck) 1 7 5 f86410 4 17722 13177 = true := by decide +kernel
theorem part4547 : scan (.fork 59 deck) 1 7 6 f4547 3 722 1316 = true := by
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
    · exact part86400
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86402
  · apply takeCell
    · decide +kernel
    · exact part86403
  · apply takeCell
    · decide +kernel
    · exact part86404
  · apply takeCell
    · decide +kernel
    · exact part86405
  · apply takeCell
    · decide +kernel
    · exact part86406
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86408
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86410
  · decide +kernel

theorem part86412 : scan (.fork 59 deck) 1 7 5 f86412 4 822 13170 = true := by decide +kernel
theorem part86413 : scan (.fork 59 deck) 1 7 5 f86413 4 1822 13171 = true := by decide +kernel
theorem part86414 : scan (.fork 59 deck) 1 7 5 f86414 4 2822 13172 = true := by decide +kernel
theorem part86416 : scan (.fork 59 deck) 1 7 5 f86416 4 4822 13174 = true := by decide +kernel
theorem part4548 : scan (.fork 59 deck) 1 7 6 f4548 3 822 1317 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86412
  · apply takeCell
    · decide +kernel
    · exact part86413
  · apply takeCell
    · decide +kernel
    · exact part86414
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86416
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

theorem part4549 : scan (.fork 59 deck) 1 7 6 f4549 3 922 1318 = true := by decide +kernel
theorem part86450 : scan (.fork 59 deck) 1 7 5 f86450 4 1022 13190 = true := by decide +kernel
theorem part1642589 : scan (.fork 59 deck) 1 7 4 f1642589 5 13022 131921 = true := by decide +kernel
theorem part1642590 : scan (.fork 59 deck) 1 7 4 f1642590 5 23022 131922 = true := by decide +kernel
theorem part1642591 : scan (.fork 59 deck) 1 7 4 f1642591 5 33022 131923 = true := by decide +kernel
theorem part1642592 : scan (.fork 59 deck) 1 7 4 f1642592 5 43022 131924 = true := by decide +kernel
theorem part1642596 : scan (.fork 59 deck) 1 7 4 f1642596 5 83022 131928 = true := by decide +kernel
theorem part86452 : scan (.fork 59 deck) 1 7 5 f86452 4 3022 13192 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1642589
  · apply takeCell
    · decide +kernel
    · exact part1642590
  · apply takeCell
    · decide +kernel
    · exact part1642591
  · apply takeCell
    · decide +kernel
    · exact part1642592
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1642596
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

theorem part86454 : scan (.fork 59 deck) 1 7 5 f86454 4 5022 13194 = true := by decide +kernel
theorem part86456 : scan (.fork 59 deck) 1 7 5 f86456 4 7022 13196 = true := by decide +kernel
theorem part86459 : scan (.fork 59 deck) 1 7 5 f86459 4 10022 13199 = true := by decide +kernel
theorem part4550 : scan (.fork 59 deck) 1 7 6 f4550 3 1022 1319 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86450
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86452
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86454
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86456
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86459
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4551 : scan (.fork 59 deck) 1 7 6 f4551 3 1122 1320 = true := by decide +kernel
theorem part86488 : scan (.fork 59 deck) 1 7 5 f86488 4 1222 13210 = true := by decide +kernel
theorem part86495 : scan (.fork 59 deck) 1 7 5 f86495 4 8222 13217 = true := by decide +kernel
theorem part86497 : scan (.fork 59 deck) 1 7 5 f86497 4 10222 13219 = true := by decide +kernel
theorem part86499 : scan (.fork 59 deck) 1 7 5 f86499 4 12222 13221 = true := by decide +kernel
theorem part4552 : scan (.fork 59 deck) 1 7 6 f4552 3 1222 1321 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86488
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86495
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86497
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86499
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part86516 : scan (.fork 59 deck) 1 7 5 f86516 4 10322 13229 = true := by decide +kernel
theorem part86520 : scan (.fork 59 deck) 1 7 5 f86520 4 14322 13233 = true := by decide +kernel
theorem part86521 : scan (.fork 59 deck) 1 7 5 f86521 4 15322 13234 = true := by decide +kernel
theorem part86522 : scan (.fork 59 deck) 1 7 5 f86522 4 16322 13235 = true := by decide +kernel
theorem part86523 : scan (.fork 59 deck) 1 7 5 f86523 4 17322 13236 = true := by decide +kernel
theorem part86524 : scan (.fork 59 deck) 1 7 5 f86524 4 18322 13237 = true := by decide +kernel
theorem part86525 : scan (.fork 59 deck) 1 7 5 f86525 4 19322 13238 = true := by decide +kernel
theorem part4553 : scan (.fork 59 deck) 1 7 6 f4553 3 1322 1322 = true := by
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
    · exact part86516
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86520
  · apply takeCell
    · decide +kernel
    · exact part86521
  · apply takeCell
    · decide +kernel
    · exact part86522
  · apply takeCell
    · decide +kernel
    · exact part86523
  · apply takeCell
    · decide +kernel
    · exact part86524
  · apply takeCell
    · decide +kernel
    · exact part86525

theorem part86527 : scan (.fork 59 deck) 1 7 5 f86527 4 2422 13231 = true := by decide +kernel
theorem part86530 : scan (.fork 59 deck) 1 7 5 f86530 4 5422 13234 = true := by decide +kernel
theorem part86531 : scan (.fork 59 deck) 1 7 5 f86531 4 6422 13235 = true := by decide +kernel
theorem part86532 : scan (.fork 59 deck) 1 7 5 f86532 4 7422 13236 = true := by decide +kernel
theorem part86536 : scan (.fork 59 deck) 1 7 5 f86536 4 11422 13240 = true := by decide +kernel
theorem part4554 : scan (.fork 59 deck) 1 7 6 f4554 3 1422 1323 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86527
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86530
  · apply takeCell
    · decide +kernel
    · exact part86531
  · apply takeCell
    · decide +kernel
    · exact part86532
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86536
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part86565 : scan (.fork 59 deck) 1 7 5 f86565 4 2622 13251 = true := by decide +kernel
theorem part86566 : scan (.fork 59 deck) 1 7 5 f86566 4 3622 13252 = true := by decide +kernel
theorem part86567 : scan (.fork 59 deck) 1 7 5 f86567 4 4622 13253 = true := by decide +kernel
theorem part86568 : scan (.fork 59 deck) 1 7 5 f86568 4 5622 13254 = true := by decide +kernel
theorem part86571 : scan (.fork 59 deck) 1 7 5 f86571 4 8622 13257 = true := by decide +kernel
theorem part86572 : scan (.fork 59 deck) 1 7 5 f86572 4 9622 13258 = true := by decide +kernel
theorem part86573 : scan (.fork 59 deck) 1 7 5 f86573 4 10622 13259 = true := by decide +kernel
theorem part86575 : scan (.fork 59 deck) 1 7 5 f86575 4 12622 13261 = true := by decide +kernel
theorem part86576 : scan (.fork 59 deck) 1 7 5 f86576 4 13622 13262 = true := by decide +kernel
theorem part86579 : scan (.fork 59 deck) 1 7 5 f86579 4 16622 13265 = true := by decide +kernel
theorem part4556 : scan (.fork 59 deck) 1 7 6 f4556 3 1622 1325 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86565
  · apply takeCell
    · decide +kernel
    · exact part86566
  · apply takeCell
    · decide +kernel
    · exact part86567
  · apply takeCell
    · decide +kernel
    · exact part86568
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86571
  · apply takeCell
    · decide +kernel
    · exact part86572
  · apply takeCell
    · decide +kernel
    · exact part86573
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86575
  · apply takeCell
    · decide +kernel
    · exact part86576
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86579
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4557 : scan (.fork 59 deck) 1 7 6 f4557 3 1722 1326 = true := by decide +kernel
theorem part4558 : scan (.fork 59 deck) 1 7 6 f4558 3 1822 1327 = true := by decide +kernel
theorem part239 : scan (.fork 59 deck) 1 7 7 f239 2 122 131 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4541
  · apply takeCell
    · decide +kernel
    · exact part4542
  · apply takeCell
    · decide +kernel
    · exact part4543
  · apply takeCell
    · decide +kernel
    · exact part4544
  · apply takeCell
    · decide +kernel
    · exact part4545
  · apply takeCell
    · decide +kernel
    · exact part4546
  · apply takeCell
    · decide +kernel
    · exact part4547
  · apply takeCell
    · decide +kernel
    · exact part4548
  · apply takeCell
    · decide +kernel
    · exact part4549
  · apply takeCell
    · decide +kernel
    · exact part4550
  · apply takeCell
    · decide +kernel
    · exact part4551
  · apply takeCell
    · decide +kernel
    · exact part4552
  · apply takeCell
    · decide +kernel
    · exact part4553
  · apply takeCell
    · decide +kernel
    · exact part4554
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4556
  · apply takeCell
    · decide +kernel
    · exact part4557
  · apply takeCell
    · decide +kernel
    · exact part4558
  · decide +kernel

theorem part4560 : scan (.fork 59 deck) 1 7 6 f4560 3 132 1320 = true := by decide +kernel
theorem part86680 : scan (.fork 59 deck) 1 7 5 f86680 4 2332 13222 = true := by decide +kernel
theorem part86682 : scan (.fork 59 deck) 1 7 5 f86682 4 4332 13224 = true := by decide +kernel
theorem part86683 : scan (.fork 59 deck) 1 7 5 f86683 4 5332 13225 = true := by decide +kernel
theorem part86684 : scan (.fork 59 deck) 1 7 5 f86684 4 6332 13226 = true := by decide +kernel
theorem part86686 : scan (.fork 59 deck) 1 7 5 f86686 4 8332 13228 = true := by decide +kernel
theorem part86688 : scan (.fork 59 deck) 1 7 5 f86688 4 10332 13230 = true := by decide +kernel
theorem part86690 : scan (.fork 59 deck) 1 7 5 f86690 4 12332 13232 = true := by decide +kernel
theorem part86691 : scan (.fork 59 deck) 1 7 5 f86691 4 13332 13233 = true := by decide +kernel
theorem part86692 : scan (.fork 59 deck) 1 7 5 f86692 4 14332 13234 = true := by decide +kernel
theorem part86693 : scan (.fork 59 deck) 1 7 5 f86693 4 15332 13235 = true := by decide +kernel
theorem part4562 : scan (.fork 59 deck) 1 7 6 f4562 3 332 1322 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86680
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86682
  · apply takeCell
    · decide +kernel
    · exact part86683
  · apply takeCell
    · decide +kernel
    · exact part86684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86686
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86688
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86690
  · apply takeCell
    · decide +kernel
    · exact part86691
  · apply takeCell
    · decide +kernel
    · exact part86692
  · apply takeCell
    · decide +kernel
    · exact part86693
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4563 : scan (.fork 59 deck) 1 7 6 f4563 3 432 1323 = true := by decide +kernel
theorem part86719 : scan (.fork 59 deck) 1 7 5 f86719 4 3532 13243 = true := by decide +kernel
theorem part86720 : scan (.fork 59 deck) 1 7 5 f86720 4 4532 13244 = true := by decide +kernel
theorem part86728 : scan (.fork 59 deck) 1 7 5 f86728 4 12532 13252 = true := by decide +kernel
theorem part86729 : scan (.fork 59 deck) 1 7 5 f86729 4 13532 13253 = true := by decide +kernel
theorem part86730 : scan (.fork 59 deck) 1 7 5 f86730 4 14532 13254 = true := by decide +kernel
theorem part4564 : scan (.fork 59 deck) 1 7 6 f4564 3 532 1324 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86719
  · apply takeCell
    · decide +kernel
    · exact part86720
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86728
  · apply takeCell
    · decide +kernel
    · exact part86729
  · apply takeCell
    · decide +kernel
    · exact part86730
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part86735 : scan (.fork 59 deck) 1 7 5 f86735 4 632 13250 = true := by decide +kernel
theorem part1647984 : scan (.fork 59 deck) 1 7 4 f1647984 5 1632 132510 = true := by decide +kernel
theorem part1647985 : scan (.fork 59 deck) 1 7 4 f1647985 5 11632 132511 = true := by decide +kernel
theorem part1647986 : scan (.fork 59 deck) 1 7 4 f1647986 5 21632 132512 = true := by decide +kernel
theorem part1647989 : scan (.fork 59 deck) 1 7 4 f1647989 5 51632 132515 = true := by decide +kernel
theorem part1647991 : scan (.fork 59 deck) 1 7 4 f1647991 5 71632 132517 = true := by decide +kernel
theorem part1647994 : scan (.fork 59 deck) 1 7 4 f1647994 5 101632 132520 = true := by decide +kernel
theorem part1647998 : scan (.fork 59 deck) 1 7 4 f1647998 5 141632 132524 = true := by decide +kernel
theorem part86736 : scan (.fork 59 deck) 1 7 5 f86736 4 1632 13251 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1647984
  · apply takeCell
    · decide +kernel
    · exact part1647985
  · apply takeCell
    · decide +kernel
    · exact part1647986
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1647989
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1647991
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1647994
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1647998
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part86738 : scan (.fork 59 deck) 1 7 5 f86738 4 3632 13253 = true := by decide +kernel
theorem part86744 : scan (.fork 59 deck) 1 7 5 f86744 4 9632 13259 = true := by decide +kernel
theorem part4565 : scan (.fork 59 deck) 1 7 6 f4565 3 632 1325 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86735
  · apply takeCell
    · decide +kernel
    · exact part86736
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86738
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86744
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part86759 : scan (.fork 59 deck) 1 7 5 f86759 4 5732 13265 = true := by decide +kernel
theorem part86760 : scan (.fork 59 deck) 1 7 5 f86760 4 6732 13266 = true := by decide +kernel
theorem part1648482 : scan (.fork 59 deck) 1 7 4 f1648482 5 48732 132684 = true := by decide +kernel
theorem part1648484 : scan (.fork 59 deck) 1 7 4 f1648484 5 68732 132686 = true := by decide +kernel
theorem part1648486 : scan (.fork 59 deck) 1 7 4 f1648486 5 88732 132688 = true := by decide +kernel
theorem part1648488 : scan (.fork 59 deck) 1 7 4 f1648488 5 108732 132690 = true := by decide +kernel
theorem part1648490 : scan (.fork 59 deck) 1 7 4 f1648490 5 128732 132692 = true := by decide +kernel
theorem part1648494 : scan (.fork 59 deck) 1 7 4 f1648494 5 168732 132696 = true := by decide +kernel
theorem part86762 : scan (.fork 59 deck) 1 7 5 f86762 4 8732 13268 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648482
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648484
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648486
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648488
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648490
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648494
  · decide +kernel
  · decide +kernel

theorem part86763 : scan (.fork 59 deck) 1 7 5 f86763 4 9732 13269 = true := by decide +kernel
theorem part86764 : scan (.fork 59 deck) 1 7 5 f86764 4 10732 13270 = true := by decide +kernel
theorem part86765 : scan (.fork 59 deck) 1 7 5 f86765 4 11732 13271 = true := by decide +kernel
theorem part1648560 : scan (.fork 59 deck) 1 7 4 f1648560 5 72732 132726 = true := by decide +kernel
theorem part1648562 : scan (.fork 59 deck) 1 7 4 f1648562 5 92732 132728 = true := by decide +kernel
theorem part1648564 : scan (.fork 59 deck) 1 7 4 f1648564 5 112732 132730 = true := by decide +kernel
theorem part1648565 : scan (.fork 59 deck) 1 7 4 f1648565 5 122732 132731 = true := by decide +kernel
theorem part1648566 : scan (.fork 59 deck) 1 7 4 f1648566 5 132732 132732 = true := by decide +kernel
theorem part1648568 : scan (.fork 59 deck) 1 7 4 f1648568 5 152732 132734 = true := by decide +kernel
theorem part86766 : scan (.fork 59 deck) 1 7 5 f86766 4 12732 13272 = true := by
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
    · exact part1648560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648564
  · apply takeCell
    · decide +kernel
    · exact part1648565
  · apply takeCell
    · decide +kernel
    · exact part1648566
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1648568
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part86767 : scan (.fork 59 deck) 1 7 5 f86767 4 13732 13273 = true := by decide +kernel
theorem part86768 : scan (.fork 59 deck) 1 7 5 f86768 4 14732 13274 = true := by decide +kernel
theorem part86769 : scan (.fork 59 deck) 1 7 5 f86769 4 15732 13275 = true := by decide +kernel
theorem part86770 : scan (.fork 59 deck) 1 7 5 f86770 4 16732 13276 = true := by decide +kernel
theorem part86771 : scan (.fork 59 deck) 1 7 5 f86771 4 17732 13277 = true := by decide +kernel
theorem part86772 : scan (.fork 59 deck) 1 7 5 f86772 4 18732 13278 = true := by decide +kernel
theorem part4566 : scan (.fork 59 deck) 1 7 6 f4566 3 732 1326 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86759
  · apply takeCell
    · decide +kernel
    · exact part86760
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86762
  · apply takeCell
    · decide +kernel
    · exact part86763
  · apply takeCell
    · decide +kernel
    · exact part86764
  · apply takeCell
    · decide +kernel
    · exact part86765
  · apply takeCell
    · decide +kernel
    · exact part86766
  · apply takeCell
    · decide +kernel
    · exact part86767
  · apply takeCell
    · decide +kernel
    · exact part86768
  · apply takeCell
    · decide +kernel
    · exact part86769
  · apply takeCell
    · decide +kernel
    · exact part86770
  · apply takeCell
    · decide +kernel
    · exact part86771
  · apply takeCell
    · decide +kernel
    · exact part86772

theorem part86773 : scan (.fork 59 deck) 1 7 5 f86773 4 832 13270 = true := by decide +kernel
theorem part86775 : scan (.fork 59 deck) 1 7 5 f86775 4 2832 13272 = true := by decide +kernel
theorem part86776 : scan (.fork 59 deck) 1 7 5 f86776 4 3832 13273 = true := by decide +kernel
theorem part86782 : scan (.fork 59 deck) 1 7 5 f86782 4 9832 13279 = true := by decide +kernel
theorem part4567 : scan (.fork 59 deck) 1 7 6 f4567 3 832 1327 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86773
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86775
  · apply takeCell
    · decide +kernel
    · exact part86776
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86782
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part86799 : scan (.fork 59 deck) 1 7 5 f86799 4 7932 13287 = true := by decide +kernel
theorem part86800 : scan (.fork 59 deck) 1 7 5 f86800 4 8932 13288 = true := by decide +kernel
theorem part86802 : scan (.fork 59 deck) 1 7 5 f86802 4 10932 13290 = true := by decide +kernel
theorem part86810 : scan (.fork 59 deck) 1 7 5 f86810 4 18932 13298 = true := by decide +kernel
theorem part4568 : scan (.fork 59 deck) 1 7 6 f4568 3 932 1328 = true := by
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
    · exact part86799
  · apply takeCell
    · decide +kernel
    · exact part86800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86802
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86810

theorem part4569 : scan (.fork 59 deck) 1 7 6 f4569 3 1032 1329 = true := by decide +kernel
theorem part86840 : scan (.fork 59 deck) 1 7 5 f86840 4 11132 13310 = true := by decide +kernel
theorem part86842 : scan (.fork 59 deck) 1 7 5 f86842 4 13132 13312 = true := by decide +kernel
theorem part86843 : scan (.fork 59 deck) 1 7 5 f86843 4 14132 13313 = true := by decide +kernel
theorem part86844 : scan (.fork 59 deck) 1 7 5 f86844 4 15132 13314 = true := by decide +kernel
theorem part86846 : scan (.fork 59 deck) 1 7 5 f86846 4 17132 13316 = true := by decide +kernel
theorem part86848 : scan (.fork 59 deck) 1 7 5 f86848 4 19132 13318 = true := by decide +kernel
theorem part4570 : scan (.fork 59 deck) 1 7 6 f4570 3 1132 1330 = true := by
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
    · exact part86840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86842
  · apply takeCell
    · decide +kernel
    · exact part86843
  · apply takeCell
    · decide +kernel
    · exact part86844
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86848

theorem part86849 : scan (.fork 59 deck) 1 7 5 f86849 4 1232 13310 = true := by decide +kernel
theorem part86852 : scan (.fork 59 deck) 1 7 5 f86852 4 4232 13313 = true := by decide +kernel
theorem part86854 : scan (.fork 59 deck) 1 7 5 f86854 4 6232 13315 = true := by decide +kernel
theorem part86858 : scan (.fork 59 deck) 1 7 5 f86858 4 10232 13319 = true := by decide +kernel
theorem part4571 : scan (.fork 59 deck) 1 7 6 f4571 3 1232 1331 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86849
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86852
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86854
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86858
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part86880 : scan (.fork 59 deck) 1 7 5 f86880 4 13332 13332 = true := by decide +kernel
theorem part86882 : scan (.fork 59 deck) 1 7 5 f86882 4 15332 13334 = true := by decide +kernel
theorem part86884 : scan (.fork 59 deck) 1 7 5 f86884 4 17332 13336 = true := by decide +kernel
theorem part86885 : scan (.fork 59 deck) 1 7 5 f86885 4 18332 13337 = true := by decide +kernel
theorem part86886 : scan (.fork 59 deck) 1 7 5 f86886 4 19332 13338 = true := by decide +kernel
theorem part4572 : scan (.fork 59 deck) 1 7 6 f4572 3 1332 1332 = true := by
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
    · exact part86880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86884
  · apply takeCell
    · decide +kernel
    · exact part86885
  · apply takeCell
    · decide +kernel
    · exact part86886

theorem part4573 : scan (.fork 59 deck) 1 7 6 f4573 3 1432 1333 = true := by decide +kernel
theorem part4574 : scan (.fork 59 deck) 1 7 6 f4574 3 1532 1334 = true := by decide +kernel
theorem part86925 : scan (.fork 59 deck) 1 7 5 f86925 4 1632 13350 = true := by decide +kernel
theorem part86926 : scan (.fork 59 deck) 1 7 5 f86926 4 2632 13351 = true := by decide +kernel
theorem part86927 : scan (.fork 59 deck) 1 7 5 f86927 4 3632 13352 = true := by decide +kernel
theorem part86928 : scan (.fork 59 deck) 1 7 5 f86928 4 4632 13353 = true := by decide +kernel
theorem part86932 : scan (.fork 59 deck) 1 7 5 f86932 4 8632 13357 = true := by decide +kernel
theorem part86933 : scan (.fork 59 deck) 1 7 5 f86933 4 9632 13358 = true := by decide +kernel
theorem part86934 : scan (.fork 59 deck) 1 7 5 f86934 4 10632 13359 = true := by decide +kernel
theorem part86935 : scan (.fork 59 deck) 1 7 5 f86935 4 11632 13360 = true := by decide +kernel
theorem part86936 : scan (.fork 59 deck) 1 7 5 f86936 4 12632 13361 = true := by decide +kernel
theorem part86938 : scan (.fork 59 deck) 1 7 5 f86938 4 14632 13363 = true := by decide +kernel
theorem part4575 : scan (.fork 59 deck) 1 7 6 f4575 3 1632 1335 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part86925
  · apply takeCell
    · decide +kernel
    · exact part86926
  · apply takeCell
    · decide +kernel
    · exact part86927
  · apply takeCell
    · decide +kernel
    · exact part86928
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86932
  · apply takeCell
    · decide +kernel
    · exact part86933
  · apply takeCell
    · decide +kernel
    · exact part86934
  · apply takeCell
    · decide +kernel
    · exact part86935
  · apply takeCell
    · decide +kernel
    · exact part86936
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86938
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4576 : scan (.fork 59 deck) 1 7 6 f4576 3 1732 1336 = true := by decide +kernel
theorem part240 : scan (.fork 59 deck) 1 7 7 f240 2 132 132 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4562
  · apply takeCell
    · decide +kernel
    · exact part4563
  · apply takeCell
    · decide +kernel
    · exact part4564
  · apply takeCell
    · decide +kernel
    · exact part4565
  · apply takeCell
    · decide +kernel
    · exact part4566
  · apply takeCell
    · decide +kernel
    · exact part4567
  · apply takeCell
    · decide +kernel
    · exact part4568
  · apply takeCell
    · decide +kernel
    · exact part4569
  · apply takeCell
    · decide +kernel
    · exact part4570
  · apply takeCell
    · decide +kernel
    · exact part4571
  · apply takeCell
    · decide +kernel
    · exact part4572
  · apply takeCell
    · decide +kernel
    · exact part4573
  · apply takeCell
    · decide +kernel
    · exact part4574
  · apply takeCell
    · decide +kernel
    · exact part4575
  · apply takeCell
    · decide +kernel
    · exact part4576
  · decide +kernel
  · decide +kernel

theorem part4579 : scan (.fork 59 deck) 1 7 6 f4579 3 142 1330 = true := by decide +kernel
theorem part4588 : scan (.fork 59 deck) 1 7 6 f4588 3 1042 1339 = true := by decide +kernel
theorem part241 : scan (.fork 59 deck) 1 7 7 f241 2 142 133 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4579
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
    · exact part4588
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4599 : scan (.fork 59 deck) 1 7 6 f4599 3 252 1341 = true := by decide +kernel
theorem part87400 : scan (.fork 59 deck) 1 7 5 f87400 4 352 13420 = true := by decide +kernel
theorem part87402 : scan (.fork 59 deck) 1 7 5 f87402 4 2352 13422 = true := by decide +kernel
theorem part87404 : scan (.fork 59 deck) 1 7 5 f87404 4 4352 13424 = true := by decide +kernel
theorem part87408 : scan (.fork 59 deck) 1 7 5 f87408 4 8352 13428 = true := by decide +kernel
theorem part87410 : scan (.fork 59 deck) 1 7 5 f87410 4 10352 13430 = true := by decide +kernel
theorem part87411 : scan (.fork 59 deck) 1 7 5 f87411 4 11352 13431 = true := by decide +kernel
theorem part4600 : scan (.fork 59 deck) 1 7 6 f4600 3 352 1342 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part87400
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87402
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87404
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87408
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87410
  · apply takeCell
    · decide +kernel
    · exact part87411
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4604 : scan (.fork 59 deck) 1 7 6 f4604 3 752 1346 = true := by decide +kernel
theorem part4608 : scan (.fork 59 deck) 1 7 6 f4608 3 1152 1350 = true := by decide +kernel
theorem part4609 : scan (.fork 59 deck) 1 7 6 f4609 3 1252 1351 = true := by decide +kernel
theorem part4612 : scan (.fork 59 deck) 1 7 6 f4612 3 1552 1354 = true := by decide +kernel
theorem part4613 : scan (.fork 59 deck) 1 7 6 f4613 3 1652 1355 = true := by decide +kernel
theorem part1665924 : scan (.fork 59 deck) 1 7 4 f1665924 5 55752 135744 = true := by decide +kernel
theorem part1665925 : scan (.fork 59 deck) 1 7 4 f1665925 5 65752 135745 = true := by decide +kernel
theorem part1665926 : scan (.fork 59 deck) 1 7 4 f1665926 5 75752 135746 = true := by decide +kernel
theorem part1665934 : scan (.fork 59 deck) 1 7 4 f1665934 5 155752 135754 = true := by decide +kernel
theorem part87680 : scan (.fork 59 deck) 1 7 5 f87680 4 15752 13574 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1665924
  · apply takeCell
    · decide +kernel
    · exact part1665925
  · apply takeCell
    · decide +kernel
    · exact part1665926
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1665934
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4614 : scan (.fork 59 deck) 1 7 6 f4614 3 1752 1356 = true := by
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
    · exact part87680
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part87687 : scan (.fork 59 deck) 1 7 5 f87687 4 3852 13572 = true := by decide +kernel
theorem part87689 : scan (.fork 59 deck) 1 7 5 f87689 4 5852 13574 = true := by decide +kernel
theorem part87692 : scan (.fork 59 deck) 1 7 5 f87692 4 8852 13577 = true := by decide +kernel
theorem part87694 : scan (.fork 59 deck) 1 7 5 f87694 4 10852 13579 = true := by decide +kernel
theorem part87696 : scan (.fork 59 deck) 1 7 5 f87696 4 12852 13581 = true := by decide +kernel
theorem part4615 : scan (.fork 59 deck) 1 7 6 f4615 3 1852 1357 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87687
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87689
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87692
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87694
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87696
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part87720 : scan (.fork 59 deck) 1 7 5 f87720 4 17952 13596 = true := by decide +kernel
theorem part87722 : scan (.fork 59 deck) 1 7 5 f87722 4 19952 13598 = true := by decide +kernel
theorem part4616 : scan (.fork 59 deck) 1 7 6 f4616 3 1952 1358 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part87720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87722

theorem part242 : scan (.fork 59 deck) 1 7 7 f242 2 152 134 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4599
  · apply takeCell
    · decide +kernel
    · exact part4600
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4604
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4608
  · apply takeCell
    · decide +kernel
    · exact part4609
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4612
  · apply takeCell
    · decide +kernel
    · exact part4613
  · apply takeCell
    · decide +kernel
    · exact part4614
  · apply takeCell
    · decide +kernel
    · exact part4615
  · apply takeCell
    · decide +kernel
    · exact part4616

theorem part4617 : scan (.fork 59 deck) 1 7 6 f4617 3 162 1350 = true := by decide +kernel
theorem part4618 : scan (.fork 59 deck) 1 7 6 f4618 3 262 1351 = true := by decide +kernel
theorem part87894 : scan (.fork 59 deck) 1 7 5 f87894 4 1062 13590 = true := by decide +kernel
theorem part87898 : scan (.fork 59 deck) 1 7 5 f87898 4 5062 13594 = true := by decide +kernel
theorem part87899 : scan (.fork 59 deck) 1 7 5 f87899 4 6062 13595 = true := by decide +kernel
theorem part87900 : scan (.fork 59 deck) 1 7 5 f87900 4 7062 13596 = true := by decide +kernel
theorem part87902 : scan (.fork 59 deck) 1 7 5 f87902 4 9062 13598 = true := by decide +kernel
theorem part87903 : scan (.fork 59 deck) 1 7 5 f87903 4 10062 13599 = true := by decide +kernel
theorem part87904 : scan (.fork 59 deck) 1 7 5 f87904 4 11062 13600 = true := by decide +kernel
theorem part87905 : scan (.fork 59 deck) 1 7 5 f87905 4 12062 13601 = true := by decide +kernel
theorem part87907 : scan (.fork 59 deck) 1 7 5 f87907 4 14062 13603 = true := by decide +kernel
theorem part4626 : scan (.fork 59 deck) 1 7 6 f4626 3 1062 1359 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part87894
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87898
  · apply takeCell
    · decide +kernel
    · exact part87899
  · apply takeCell
    · decide +kernel
    · exact part87900
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87902
  · apply takeCell
    · decide +kernel
    · exact part87903
  · apply takeCell
    · decide +kernel
    · exact part87904
  · apply takeCell
    · decide +kernel
    · exact part87905
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part87907
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part243 : scan (.fork 59 deck) 1 7 7 f243 2 162 135 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4617
  · apply takeCell
    · decide +kernel
    · exact part4618
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4626
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4639 : scan (.fork 59 deck) 1 7 6 f4639 3 472 1363 = true := by decide +kernel
theorem part1675040 : scan (.fork 59 deck) 1 7 4 f1675040 5 572 136400 = true := by decide +kernel
theorem part1675042 : scan (.fork 59 deck) 1 7 4 f1675042 5 20572 136402 = true := by decide +kernel
theorem part1675050 : scan (.fork 59 deck) 1 7 4 f1675050 5 100572 136410 = true := by decide +kernel
theorem part1675051 : scan (.fork 59 deck) 1 7 4 f1675051 5 110572 136411 = true := by decide +kernel
theorem part1675052 : scan (.fork 59 deck) 1 7 4 f1675052 5 120572 136412 = true := by decide +kernel
theorem part1675054 : scan (.fork 59 deck) 1 7 4 f1675054 5 140572 136414 = true := by decide +kernel
theorem part1675058 : scan (.fork 59 deck) 1 7 4 f1675058 5 180572 136418 = true := by decide +kernel
theorem part88160 : scan (.fork 59 deck) 1 7 5 f88160 4 572 13640 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1675040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675042
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675050
  · apply takeCell
    · decide +kernel
    · exact part1675051
  · apply takeCell
    · decide +kernel
    · exact part1675052
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675054
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675058

theorem part88164 : scan (.fork 59 deck) 1 7 5 f88164 4 4572 13644 = true := by decide +kernel
theorem part88165 : scan (.fork 59 deck) 1 7 5 f88165 4 5572 13645 = true := by decide +kernel
theorem part88166 : scan (.fork 59 deck) 1 7 5 f88166 4 6572 13646 = true := by decide +kernel
theorem part1675174 : scan (.fork 59 deck) 1 7 4 f1675174 5 17572 136471 = true := by decide +kernel
theorem part1675176 : scan (.fork 59 deck) 1 7 4 f1675176 5 37572 136473 = true := by decide +kernel
theorem part1675178 : scan (.fork 59 deck) 1 7 4 f1675178 5 57572 136475 = true := by decide +kernel
theorem part1675179 : scan (.fork 59 deck) 1 7 4 f1675179 5 67572 136476 = true := by decide +kernel
theorem part88167 : scan (.fork 59 deck) 1 7 5 f88167 4 7572 13647 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675174
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675176
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675178
  · apply takeCell
    · decide +kernel
    · exact part1675179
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

theorem part88168 : scan (.fork 59 deck) 1 7 5 f88168 4 8572 13648 = true := by decide +kernel
theorem part88170 : scan (.fork 59 deck) 1 7 5 f88170 4 10572 13650 = true := by decide +kernel
theorem part88172 : scan (.fork 59 deck) 1 7 5 f88172 4 12572 13652 = true := by decide +kernel
theorem part88173 : scan (.fork 59 deck) 1 7 5 f88173 4 13572 13653 = true := by decide +kernel
theorem part88174 : scan (.fork 59 deck) 1 7 5 f88174 4 14572 13654 = true := by decide +kernel
theorem part88176 : scan (.fork 59 deck) 1 7 5 f88176 4 16572 13656 = true := by decide +kernel
theorem part88177 : scan (.fork 59 deck) 1 7 5 f88177 4 17572 13657 = true := by decide +kernel
theorem part88178 : scan (.fork 59 deck) 1 7 5 f88178 4 18572 13658 = true := by decide +kernel
theorem part4640 : scan (.fork 59 deck) 1 7 6 f4640 3 572 1364 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part88160
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88164
  · apply takeCell
    · decide +kernel
    · exact part88165
  · apply takeCell
    · decide +kernel
    · exact part88166
  · apply takeCell
    · decide +kernel
    · exact part88167
  · apply takeCell
    · decide +kernel
    · exact part88168
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88170
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88172
  · apply takeCell
    · decide +kernel
    · exact part88173
  · apply takeCell
    · decide +kernel
    · exact part88174
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88176
  · apply takeCell
    · decide +kernel
    · exact part88177
  · apply takeCell
    · decide +kernel
    · exact part88178

theorem part4641 : scan (.fork 59 deck) 1 7 6 f4641 3 672 1365 = true := by decide +kernel
theorem part88199 : scan (.fork 59 deck) 1 7 5 f88199 4 1772 13661 = true := by decide +kernel
theorem part88200 : scan (.fork 59 deck) 1 7 5 f88200 4 2772 13662 = true := by decide +kernel
theorem part88201 : scan (.fork 59 deck) 1 7 5 f88201 4 3772 13663 = true := by decide +kernel
theorem part88202 : scan (.fork 59 deck) 1 7 5 f88202 4 4772 13664 = true := by decide +kernel
theorem part88203 : scan (.fork 59 deck) 1 7 5 f88203 4 5772 13665 = true := by decide +kernel
theorem part1675880 : scan (.fork 59 deck) 1 7 4 f1675880 5 46772 136664 = true := by decide +kernel
theorem part1675882 : scan (.fork 59 deck) 1 7 4 f1675882 5 66772 136666 = true := by decide +kernel
theorem part1675886 : scan (.fork 59 deck) 1 7 4 f1675886 5 106772 136670 = true := by decide +kernel
theorem part1675888 : scan (.fork 59 deck) 1 7 4 f1675888 5 126772 136672 = true := by decide +kernel
theorem part1675890 : scan (.fork 59 deck) 1 7 4 f1675890 5 146772 136674 = true := by decide +kernel
theorem part1675892 : scan (.fork 59 deck) 1 7 4 f1675892 5 166772 136676 = true := by decide +kernel
theorem part88204 : scan (.fork 59 deck) 1 7 5 f88204 4 6772 13666 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675882
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675886
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675888
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675890
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675892
  · decide +kernel
  · decide +kernel

theorem part88205 : scan (.fork 59 deck) 1 7 5 f88205 4 7772 13667 = true := by decide +kernel
theorem part88206 : scan (.fork 59 deck) 1 7 5 f88206 4 8772 13668 = true := by decide +kernel
theorem part88207 : scan (.fork 59 deck) 1 7 5 f88207 4 9772 13669 = true := by decide +kernel
theorem part1675960 : scan (.fork 59 deck) 1 7 4 f1675960 5 90772 136708 = true := by decide +kernel
theorem part1675962 : scan (.fork 59 deck) 1 7 4 f1675962 5 110772 136710 = true := by decide +kernel
theorem part1675964 : scan (.fork 59 deck) 1 7 4 f1675964 5 130772 136712 = true := by decide +kernel
theorem part1675968 : scan (.fork 59 deck) 1 7 4 f1675968 5 170772 136716 = true := by decide +kernel
theorem part1675970 : scan (.fork 59 deck) 1 7 4 f1675970 5 190772 136718 = true := by decide +kernel
theorem part88208 : scan (.fork 59 deck) 1 7 5 f88208 4 10772 13670 = true := by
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
    · exact part1675960
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675962
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675964
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675968
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1675970

theorem part88209 : scan (.fork 59 deck) 1 7 5 f88209 4 11772 13671 = true := by decide +kernel
theorem part1676000 : scan (.fork 59 deck) 1 7 4 f1676000 5 112772 136730 = true := by decide +kernel
theorem part1676004 : scan (.fork 59 deck) 1 7 4 f1676004 5 152772 136734 = true := by decide +kernel
theorem part1676006 : scan (.fork 59 deck) 1 7 4 f1676006 5 172772 136736 = true := by decide +kernel
theorem part1676008 : scan (.fork 59 deck) 1 7 4 f1676008 5 192772 136738 = true := by decide +kernel
theorem part88210 : scan (.fork 59 deck) 1 7 5 f88210 4 12772 13672 = true := by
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
    · exact part1676000
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1676004
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1676006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1676008

theorem part88211 : scan (.fork 59 deck) 1 7 5 f88211 4 13772 13673 = true := by decide +kernel
theorem part1676040 : scan (.fork 59 deck) 1 7 4 f1676040 5 134772 136752 = true := by decide +kernel
theorem part1676042 : scan (.fork 59 deck) 1 7 4 f1676042 5 154772 136754 = true := by decide +kernel
theorem part1676044 : scan (.fork 59 deck) 1 7 4 f1676044 5 174772 136756 = true := by decide +kernel
theorem part1676045 : scan (.fork 59 deck) 1 7 4 f1676045 5 184772 136757 = true := by decide +kernel
theorem part1676046 : scan (.fork 59 deck) 1 7 4 f1676046 5 194772 136758 = true := by decide +kernel
theorem part88212 : scan (.fork 59 deck) 1 7 5 f88212 4 14772 13674 = true := by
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
    · exact part1676040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1676042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1676044
  · apply takeCell
    · decide +kernel
    · exact part1676045
  · apply takeCell
    · decide +kernel
    · exact part1676046

theorem part88213 : scan (.fork 59 deck) 1 7 5 f88213 4 15772 13675 = true := by decide +kernel
theorem part88214 : scan (.fork 59 deck) 1 7 5 f88214 4 16772 13676 = true := by decide +kernel
theorem part88215 : scan (.fork 59 deck) 1 7 5 f88215 4 17772 13677 = true := by decide +kernel
theorem part88216 : scan (.fork 59 deck) 1 7 5 f88216 4 18772 13678 = true := by decide +kernel
theorem part4642 : scan (.fork 59 deck) 1 7 6 f4642 3 772 1366 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88199
  · apply takeCell
    · decide +kernel
    · exact part88200
  · apply takeCell
    · decide +kernel
    · exact part88201
  · apply takeCell
    · decide +kernel
    · exact part88202
  · apply takeCell
    · decide +kernel
    · exact part88203
  · apply takeCell
    · decide +kernel
    · exact part88204
  · apply takeCell
    · decide +kernel
    · exact part88205
  · apply takeCell
    · decide +kernel
    · exact part88206
  · apply takeCell
    · decide +kernel
    · exact part88207
  · apply takeCell
    · decide +kernel
    · exact part88208
  · apply takeCell
    · decide +kernel
    · exact part88209
  · apply takeCell
    · decide +kernel
    · exact part88210
  · apply takeCell
    · decide +kernel
    · exact part88211
  · apply takeCell
    · decide +kernel
    · exact part88212
  · apply takeCell
    · decide +kernel
    · exact part88213
  · apply takeCell
    · decide +kernel
    · exact part88214
  · apply takeCell
    · decide +kernel
    · exact part88215
  · apply takeCell
    · decide +kernel
    · exact part88216

theorem part4643 : scan (.fork 59 deck) 1 7 6 f4643 3 872 1367 = true := by decide +kernel
theorem part88240 : scan (.fork 59 deck) 1 7 5 f88240 4 4972 13684 = true := by decide +kernel
theorem part88244 : scan (.fork 59 deck) 1 7 5 f88244 4 8972 13688 = true := by decide +kernel
theorem part88245 : scan (.fork 59 deck) 1 7 5 f88245 4 9972 13689 = true := by decide +kernel
theorem part88246 : scan (.fork 59 deck) 1 7 5 f88246 4 10972 13690 = true := by decide +kernel
theorem part88248 : scan (.fork 59 deck) 1 7 5 f88248 4 12972 13692 = true := by decide +kernel
theorem part88250 : scan (.fork 59 deck) 1 7 5 f88250 4 14972 13694 = true := by decide +kernel
theorem part88252 : scan (.fork 59 deck) 1 7 5 f88252 4 16972 13696 = true := by decide +kernel
theorem part88254 : scan (.fork 59 deck) 1 7 5 f88254 4 18972 13698 = true := by decide +kernel
theorem part4644 : scan (.fork 59 deck) 1 7 6 f4644 3 972 1368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88240
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88244
  · apply takeCell
    · decide +kernel
    · exact part88245
  · apply takeCell
    · decide +kernel
    · exact part88246
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88248
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88250
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88252
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88254

theorem part4645 : scan (.fork 59 deck) 1 7 6 f4645 3 1072 1369 = true := by decide +kernel
theorem part88280 : scan (.fork 59 deck) 1 7 5 f88280 4 7172 13706 = true := by decide +kernel
theorem part88282 : scan (.fork 59 deck) 1 7 5 f88282 4 9172 13708 = true := by decide +kernel
theorem part88284 : scan (.fork 59 deck) 1 7 5 f88284 4 11172 13710 = true := by decide +kernel
theorem part88285 : scan (.fork 59 deck) 1 7 5 f88285 4 12172 13711 = true := by decide +kernel
theorem part88286 : scan (.fork 59 deck) 1 7 5 f88286 4 13172 13712 = true := by decide +kernel
theorem part88287 : scan (.fork 59 deck) 1 7 5 f88287 4 14172 13713 = true := by decide +kernel
theorem part88289 : scan (.fork 59 deck) 1 7 5 f88289 4 16172 13715 = true := by decide +kernel
theorem part88290 : scan (.fork 59 deck) 1 7 5 f88290 4 17172 13716 = true := by decide +kernel
theorem part88291 : scan (.fork 59 deck) 1 7 5 f88291 4 18172 13717 = true := by decide +kernel
theorem part88292 : scan (.fork 59 deck) 1 7 5 f88292 4 19172 13718 = true := by decide +kernel
theorem part4646 : scan (.fork 59 deck) 1 7 6 f4646 3 1172 1370 = true := by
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
    · exact part88280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88284
  · apply takeCell
    · decide +kernel
    · exact part88285
  · apply takeCell
    · decide +kernel
    · exact part88286
  · apply takeCell
    · decide +kernel
    · exact part88287
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88289
  · apply takeCell
    · decide +kernel
    · exact part88290
  · apply takeCell
    · decide +kernel
    · exact part88291
  · apply takeCell
    · decide +kernel
    · exact part88292

theorem part4647 : scan (.fork 59 deck) 1 7 6 f4647 3 1272 1371 = true := by decide +kernel
theorem part4648 : scan (.fork 59 deck) 1 7 6 f4648 3 1372 1372 = true := by decide +kernel
theorem part4649 : scan (.fork 59 deck) 1 7 6 f4649 3 1472 1373 = true := by decide +kernel
theorem part88360 : scan (.fork 59 deck) 1 7 5 f88360 4 11572 13750 = true := by decide +kernel
theorem part88362 : scan (.fork 59 deck) 1 7 5 f88362 4 13572 13752 = true := by decide +kernel
theorem part88363 : scan (.fork 59 deck) 1 7 5 f88363 4 14572 13753 = true := by decide +kernel
theorem part88364 : scan (.fork 59 deck) 1 7 5 f88364 4 15572 13754 = true := by decide +kernel
theorem part88366 : scan (.fork 59 deck) 1 7 5 f88366 4 17572 13756 = true := by decide +kernel
theorem part88367 : scan (.fork 59 deck) 1 7 5 f88367 4 18572 13757 = true := by decide +kernel
theorem part88368 : scan (.fork 59 deck) 1 7 5 f88368 4 19572 13758 = true := by decide +kernel
theorem part4650 : scan (.fork 59 deck) 1 7 6 f4650 3 1572 1374 = true := by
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
    · exact part88360
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88362
  · apply takeCell
    · decide +kernel
    · exact part88363
  · apply takeCell
    · decide +kernel
    · exact part88364
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88366
  · apply takeCell
    · decide +kernel
    · exact part88367
  · apply takeCell
    · decide +kernel
    · exact part88368

theorem part88369 : scan (.fork 59 deck) 1 7 5 f88369 4 1672 13750 = true := by decide +kernel
theorem part88370 : scan (.fork 59 deck) 1 7 5 f88370 4 2672 13751 = true := by decide +kernel
theorem part88371 : scan (.fork 59 deck) 1 7 5 f88371 4 3672 13752 = true := by decide +kernel
theorem part88372 : scan (.fork 59 deck) 1 7 5 f88372 4 4672 13753 = true := by decide +kernel
theorem part88373 : scan (.fork 59 deck) 1 7 5 f88373 4 5672 13754 = true := by decide +kernel
theorem part88374 : scan (.fork 59 deck) 1 7 5 f88374 4 6672 13755 = true := by decide +kernel
theorem part88375 : scan (.fork 59 deck) 1 7 5 f88375 4 7672 13756 = true := by decide +kernel
theorem part88376 : scan (.fork 59 deck) 1 7 5 f88376 4 8672 13757 = true := by decide +kernel
theorem part88377 : scan (.fork 59 deck) 1 7 5 f88377 4 9672 13758 = true := by decide +kernel
theorem part88378 : scan (.fork 59 deck) 1 7 5 f88378 4 10672 13759 = true := by decide +kernel
theorem part88379 : scan (.fork 59 deck) 1 7 5 f88379 4 11672 13760 = true := by decide +kernel
theorem part4651 : scan (.fork 59 deck) 1 7 6 f4651 3 1672 1375 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part88369
  · apply takeCell
    · decide +kernel
    · exact part88370
  · apply takeCell
    · decide +kernel
    · exact part88371
  · apply takeCell
    · decide +kernel
    · exact part88372
  · apply takeCell
    · decide +kernel
    · exact part88373
  · apply takeCell
    · decide +kernel
    · exact part88374
  · apply takeCell
    · decide +kernel
    · exact part88375
  · apply takeCell
    · decide +kernel
    · exact part88376
  · apply takeCell
    · decide +kernel
    · exact part88377
  · apply takeCell
    · decide +kernel
    · exact part88378
  · apply takeCell
    · decide +kernel
    · exact part88379
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part88400 : scan (.fork 59 deck) 1 7 5 f88400 4 13772 13772 = true := by decide +kernel
theorem part88402 : scan (.fork 59 deck) 1 7 5 f88402 4 15772 13774 = true := by decide +kernel
theorem part88403 : scan (.fork 59 deck) 1 7 5 f88403 4 16772 13775 = true := by decide +kernel
theorem part88404 : scan (.fork 59 deck) 1 7 5 f88404 4 17772 13776 = true := by decide +kernel
theorem part88406 : scan (.fork 59 deck) 1 7 5 f88406 4 19772 13778 = true := by decide +kernel
theorem part4652 : scan (.fork 59 deck) 1 7 6 f4652 3 1772 1376 = true := by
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
    · exact part88400
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88402
  · apply takeCell
    · decide +kernel
    · exact part88403
  · apply takeCell
    · decide +kernel
    · exact part88404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88406

theorem part88407 : scan (.fork 59 deck) 1 7 5 f88407 4 1872 13770 = true := by decide +kernel
theorem part88410 : scan (.fork 59 deck) 1 7 5 f88410 4 4872 13773 = true := by decide +kernel
theorem part88411 : scan (.fork 59 deck) 1 7 5 f88411 4 5872 13774 = true := by decide +kernel
theorem part88412 : scan (.fork 59 deck) 1 7 5 f88412 4 6872 13775 = true := by decide +kernel
theorem part88416 : scan (.fork 59 deck) 1 7 5 f88416 4 10872 13779 = true := by decide +kernel
theorem part88418 : scan (.fork 59 deck) 1 7 5 f88418 4 12872 13781 = true := by decide +kernel
theorem part4653 : scan (.fork 59 deck) 1 7 6 f4653 3 1872 1377 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part88407
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88410
  · apply takeCell
    · decide +kernel
    · exact part88411
  · apply takeCell
    · decide +kernel
    · exact part88412
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88416
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88418
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4654 : scan (.fork 59 deck) 1 7 6 f4654 3 1972 1378 = true := by decide +kernel
theorem part244 : scan (.fork 59 deck) 1 7 7 f244 2 172 136 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4639
  · apply takeCell
    · decide +kernel
    · exact part4640
  · apply takeCell
    · decide +kernel
    · exact part4641
  · apply takeCell
    · decide +kernel
    · exact part4642
  · apply takeCell
    · decide +kernel
    · exact part4643
  · apply takeCell
    · decide +kernel
    · exact part4644
  · apply takeCell
    · decide +kernel
    · exact part4645
  · apply takeCell
    · decide +kernel
    · exact part4646
  · apply takeCell
    · decide +kernel
    · exact part4647
  · apply takeCell
    · decide +kernel
    · exact part4648
  · apply takeCell
    · decide +kernel
    · exact part4649
  · apply takeCell
    · decide +kernel
    · exact part4650
  · apply takeCell
    · decide +kernel
    · exact part4651
  · apply takeCell
    · decide +kernel
    · exact part4652
  · apply takeCell
    · decide +kernel
    · exact part4653
  · apply takeCell
    · decide +kernel
    · exact part4654

theorem part4655 : scan (.fork 59 deck) 1 7 6 f4655 3 182 1370 = true := by decide +kernel
theorem part4656 : scan (.fork 59 deck) 1 7 6 f4656 3 282 1371 = true := by decide +kernel
theorem part4657 : scan (.fork 59 deck) 1 7 6 f4657 3 382 1372 = true := by decide +kernel
theorem part4658 : scan (.fork 59 deck) 1 7 6 f4658 3 482 1373 = true := by decide +kernel
theorem part4659 : scan (.fork 59 deck) 1 7 6 f4659 3 582 1374 = true := by decide +kernel
theorem part88616 : scan (.fork 59 deck) 1 7 5 f88616 4 1082 13790 = true := by decide +kernel
theorem part88618 : scan (.fork 59 deck) 1 7 5 f88618 4 3082 13792 = true := by decide +kernel
theorem part88623 : scan (.fork 59 deck) 1 7 5 f88623 4 8082 13797 = true := by decide +kernel
theorem part88629 : scan (.fork 59 deck) 1 7 5 f88629 4 14082 13803 = true := by decide +kernel
theorem part88630 : scan (.fork 59 deck) 1 7 5 f88630 4 15082 13804 = true := by decide +kernel
theorem part4664 : scan (.fork 59 deck) 1 7 6 f4664 3 1082 1379 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part88616
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88618
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88623
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88629
  · apply takeCell
    · decide +kernel
    · exact part88630
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part245 : scan (.fork 59 deck) 1 7 7 f245 2 182 137 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4655
  · apply takeCell
    · decide +kernel
    · exact part4656
  · apply takeCell
    · decide +kernel
    · exact part4657
  · apply takeCell
    · decide +kernel
    · exact part4658
  · apply takeCell
    · decide +kernel
    · exact part4659
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4664
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part88907 : scan (.fork 59 deck) 1 7 5 f88907 4 6692 13856 = true := by decide +kernel
theorem part88908 : scan (.fork 59 deck) 1 7 5 f88908 4 7692 13857 = true := by decide +kernel
theorem part88911 : scan (.fork 59 deck) 1 7 5 f88911 4 10692 13860 = true := by decide +kernel
theorem part88912 : scan (.fork 59 deck) 1 7 5 f88912 4 11692 13861 = true := by decide +kernel
theorem part88913 : scan (.fork 59 deck) 1 7 5 f88913 4 12692 13862 = true := by decide +kernel
theorem part88914 : scan (.fork 59 deck) 1 7 5 f88914 4 13692 13863 = true := by decide +kernel
theorem part88915 : scan (.fork 59 deck) 1 7 5 f88915 4 14692 13864 = true := by decide +kernel
theorem part88916 : scan (.fork 59 deck) 1 7 5 f88916 4 15692 13865 = true := by decide +kernel
theorem part88918 : scan (.fork 59 deck) 1 7 5 f88918 4 17692 13867 = true := by decide +kernel
theorem part4679 : scan (.fork 59 deck) 1 7 6 f4679 3 692 1385 = true := by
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
    · exact part88907
  · apply takeCell
    · decide +kernel
    · exact part88908
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88911
  · apply takeCell
    · decide +kernel
    · exact part88912
  · apply takeCell
    · decide +kernel
    · exact part88913
  · apply takeCell
    · decide +kernel
    · exact part88914
  · apply takeCell
    · decide +kernel
    · exact part88915
  · apply takeCell
    · decide +kernel
    · exact part88916
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88918
  · decide +kernel

theorem part88922 : scan (.fork 59 deck) 1 7 5 f88922 4 2792 13862 = true := by decide +kernel
theorem part88923 : scan (.fork 59 deck) 1 7 5 f88923 4 3792 13863 = true := by decide +kernel
theorem part88924 : scan (.fork 59 deck) 1 7 5 f88924 4 4792 13864 = true := by decide +kernel
theorem part88925 : scan (.fork 59 deck) 1 7 5 f88925 4 5792 13865 = true := by decide +kernel
theorem part1689600 : scan (.fork 59 deck) 1 7 4 f1689600 5 66792 138666 = true := by decide +kernel
theorem part1689602 : scan (.fork 59 deck) 1 7 4 f1689602 5 86792 138668 = true := by decide +kernel
theorem part1689604 : scan (.fork 59 deck) 1 7 4 f1689604 5 106792 138670 = true := by decide +kernel
theorem part1689606 : scan (.fork 59 deck) 1 7 4 f1689606 5 126792 138672 = true := by decide +kernel
theorem part88926 : scan (.fork 59 deck) 1 7 5 f88926 4 6792 13866 = true := by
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
    · exact part1689600
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1689602
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1689604
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1689606
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part88928 : scan (.fork 59 deck) 1 7 5 f88928 4 8792 13868 = true := by decide +kernel
theorem part88930 : scan (.fork 59 deck) 1 7 5 f88930 4 10792 13870 = true := by decide +kernel
theorem part88931 : scan (.fork 59 deck) 1 7 5 f88931 4 11792 13871 = true := by decide +kernel
theorem part88932 : scan (.fork 59 deck) 1 7 5 f88932 4 12792 13872 = true := by decide +kernel
theorem part88933 : scan (.fork 59 deck) 1 7 5 f88933 4 13792 13873 = true := by decide +kernel
theorem part88934 : scan (.fork 59 deck) 1 7 5 f88934 4 14792 13874 = true := by decide +kernel
theorem part88935 : scan (.fork 59 deck) 1 7 5 f88935 4 15792 13875 = true := by decide +kernel
theorem part88937 : scan (.fork 59 deck) 1 7 5 f88937 4 17792 13877 = true := by decide +kernel
theorem part88938 : scan (.fork 59 deck) 1 7 5 f88938 4 18792 13878 = true := by decide +kernel
theorem part4680 : scan (.fork 59 deck) 1 7 6 f4680 3 792 1386 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88922
  · apply takeCell
    · decide +kernel
    · exact part88923
  · apply takeCell
    · decide +kernel
    · exact part88924
  · apply takeCell
    · decide +kernel
    · exact part88925
  · apply takeCell
    · decide +kernel
    · exact part88926
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88928
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88930
  · apply takeCell
    · decide +kernel
    · exact part88931
  · apply takeCell
    · decide +kernel
    · exact part88932
  · apply takeCell
    · decide +kernel
    · exact part88933
  · apply takeCell
    · decide +kernel
    · exact part88934
  · apply takeCell
    · decide +kernel
    · exact part88935
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88937
  · apply takeCell
    · decide +kernel
    · exact part88938

theorem part4681 : scan (.fork 59 deck) 1 7 6 f4681 3 892 1387 = true := by decide +kernel
theorem part4682 : scan (.fork 59 deck) 1 7 6 f4682 3 992 1388 = true := by decide +kernel
theorem part4684 : scan (.fork 59 deck) 1 7 6 f4684 3 1192 1390 = true := by decide +kernel
theorem part4685 : scan (.fork 59 deck) 1 7 6 f4685 3 1292 1391 = true := by decide +kernel
theorem part89050 : scan (.fork 59 deck) 1 7 5 f89050 4 17392 13936 = true := by decide +kernel
theorem part89051 : scan (.fork 59 deck) 1 7 5 f89051 4 18392 13937 = true := by decide +kernel
theorem part89052 : scan (.fork 59 deck) 1 7 5 f89052 4 19392 13938 = true := by decide +kernel
theorem part4686 : scan (.fork 59 deck) 1 7 6 f4686 3 1392 1392 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part89050
  · apply takeCell
    · decide +kernel
    · exact part89051
  · apply takeCell
    · decide +kernel
    · exact part89052

theorem part89055 : scan (.fork 59 deck) 1 7 5 f89055 4 3492 13932 = true := by decide +kernel
theorem part89056 : scan (.fork 59 deck) 1 7 5 f89056 4 4492 13933 = true := by decide +kernel
theorem part89058 : scan (.fork 59 deck) 1 7 5 f89058 4 6492 13935 = true := by decide +kernel
theorem part89062 : scan (.fork 59 deck) 1 7 5 f89062 4 10492 13939 = true := by decide +kernel
theorem part4687 : scan (.fork 59 deck) 1 7 6 f4687 3 1492 1393 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89055
  · apply takeCell
    · decide +kernel
    · exact part89056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89058
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89062
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89080 : scan (.fork 59 deck) 1 7 5 f89080 4 9592 13948 = true := by decide +kernel
theorem part89082 : scan (.fork 59 deck) 1 7 5 f89082 4 11592 13950 = true := by decide +kernel
theorem part89084 : scan (.fork 59 deck) 1 7 5 f89084 4 13592 13952 = true := by decide +kernel
theorem part89085 : scan (.fork 59 deck) 1 7 5 f89085 4 14592 13953 = true := by decide +kernel
theorem part89086 : scan (.fork 59 deck) 1 7 5 f89086 4 15592 13954 = true := by decide +kernel
theorem part89087 : scan (.fork 59 deck) 1 7 5 f89087 4 16592 13955 = true := by decide +kernel
theorem part89088 : scan (.fork 59 deck) 1 7 5 f89088 4 17592 13956 = true := by decide +kernel
theorem part89089 : scan (.fork 59 deck) 1 7 5 f89089 4 18592 13957 = true := by decide +kernel
theorem part89090 : scan (.fork 59 deck) 1 7 5 f89090 4 19592 13958 = true := by decide +kernel
theorem part4688 : scan (.fork 59 deck) 1 7 6 f4688 3 1592 1394 = true := by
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
    · exact part89080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89082
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89084
  · apply takeCell
    · decide +kernel
    · exact part89085
  · apply takeCell
    · decide +kernel
    · exact part89086
  · apply takeCell
    · decide +kernel
    · exact part89087
  · apply takeCell
    · decide +kernel
    · exact part89088
  · apply takeCell
    · decide +kernel
    · exact part89089
  · apply takeCell
    · decide +kernel
    · exact part89090

theorem part4689 : scan (.fork 59 deck) 1 7 6 f4689 3 1692 1395 = true := by decide +kernel
theorem part89133 : scan (.fork 59 deck) 1 7 5 f89133 4 5892 13974 = true := by decide +kernel
theorem part89135 : scan (.fork 59 deck) 1 7 5 f89135 4 7892 13976 = true := by decide +kernel
theorem part89136 : scan (.fork 59 deck) 1 7 5 f89136 4 8892 13977 = true := by decide +kernel
theorem part89138 : scan (.fork 59 deck) 1 7 5 f89138 4 10892 13979 = true := by decide +kernel
theorem part89139 : scan (.fork 59 deck) 1 7 5 f89139 4 11892 13980 = true := by decide +kernel
theorem part4691 : scan (.fork 59 deck) 1 7 6 f4691 3 1892 1397 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89133
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89135
  · apply takeCell
    · decide +kernel
    · exact part89136
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89138
  · apply takeCell
    · decide +kernel
    · exact part89139
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89148 : scan (.fork 59 deck) 1 7 5 f89148 4 1992 13980 = true := by decide +kernel
theorem part89160 : scan (.fork 59 deck) 1 7 5 f89160 4 13992 13992 = true := by decide +kernel
theorem part89162 : scan (.fork 59 deck) 1 7 5 f89162 4 15992 13994 = true := by decide +kernel
theorem part89164 : scan (.fork 59 deck) 1 7 5 f89164 4 17992 13996 = true := by decide +kernel
theorem part89166 : scan (.fork 59 deck) 1 7 5 f89166 4 19992 13998 = true := by decide +kernel
theorem part4692 : scan (.fork 59 deck) 1 7 6 f4692 3 1992 1398 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89148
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
    · exact part89160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89162
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89164
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89166

theorem part246 : scan (.fork 59 deck) 1 7 7 f246 2 192 138 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4679
  · apply takeCell
    · decide +kernel
    · exact part4680
  · apply takeCell
    · decide +kernel
    · exact part4681
  · apply takeCell
    · decide +kernel
    · exact part4682
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4684
  · apply takeCell
    · decide +kernel
    · exact part4685
  · apply takeCell
    · decide +kernel
    · exact part4686
  · apply takeCell
    · decide +kernel
    · exact part4687
  · apply takeCell
    · decide +kernel
    · exact part4688
  · apply takeCell
    · decide +kernel
    · exact part4689
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4691
  · apply takeCell
    · decide +kernel
    · exact part4692

theorem part12 : scan (.fork 59 deck) 1 7 8 f12 1 12 12 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part229
  · apply takeCell
    · decide +kernel
    · exact part230
  · apply takeCell
    · decide +kernel
    · exact part231
  · apply takeCell
    · decide +kernel
    · exact part232
  · apply takeCell
    · decide +kernel
    · exact part233
  · apply takeCell
    · decide +kernel
    · exact part234
  · apply takeCell
    · decide +kernel
    · exact part235
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part238
  · apply takeCell
    · decide +kernel
    · exact part239
  · apply takeCell
    · decide +kernel
    · exact part240
  · apply takeCell
    · decide +kernel
    · exact part241
  · apply takeCell
    · decide +kernel
    · exact part242
  · apply takeCell
    · decide +kernel
    · exact part243
  · apply takeCell
    · decide +kernel
    · exact part244
  · apply takeCell
    · decide +kernel
    · exact part245
  · apply takeCell
    · decide +kernel
    · exact part246

end FourPhase.Prefix.Numeric.CardsSeven
