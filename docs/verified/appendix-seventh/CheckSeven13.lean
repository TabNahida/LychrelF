import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part89300 : scan (.fork 59 deck) 1 7 5 f89300 4 713 13070 = true := by decide +kernel
theorem part89308 : scan (.fork 59 deck) 1 7 5 f89308 4 8713 13078 = true := by decide +kernel
theorem part89309 : scan (.fork 59 deck) 1 7 5 f89309 4 9713 13079 = true := by decide +kernel
theorem part89310 : scan (.fork 59 deck) 1 7 5 f89310 4 10713 13080 = true := by decide +kernel
theorem part89318 : scan (.fork 59 deck) 1 7 5 f89318 4 18713 13088 = true := by decide +kernel
theorem part4700 : scan (.fork 59 deck) 1 7 6 f4700 3 713 1307 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89300
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89308
  · apply takeCell
    · decide +kernel
    · exact part89309
  · apply takeCell
    · decide +kernel
    · exact part89310
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89318

theorem part4701 : scan (.fork 59 deck) 1 7 6 f4701 3 813 1308 = true := by decide +kernel
theorem part89338 : scan (.fork 59 deck) 1 7 5 f89338 4 913 13090 = true := by decide +kernel
theorem part89339 : scan (.fork 59 deck) 1 7 5 f89339 4 1913 13091 = true := by decide +kernel
theorem part89342 : scan (.fork 59 deck) 1 7 5 f89342 4 4913 13094 = true := by decide +kernel
theorem part89343 : scan (.fork 59 deck) 1 7 5 f89343 4 5913 13095 = true := by decide +kernel
theorem part89346 : scan (.fork 59 deck) 1 7 5 f89346 4 8913 13098 = true := by decide +kernel
theorem part89347 : scan (.fork 59 deck) 1 7 5 f89347 4 9913 13099 = true := by decide +kernel
theorem part89348 : scan (.fork 59 deck) 1 7 5 f89348 4 10913 13100 = true := by decide +kernel
theorem part89349 : scan (.fork 59 deck) 1 7 5 f89349 4 11913 13101 = true := by decide +kernel
theorem part89350 : scan (.fork 59 deck) 1 7 5 f89350 4 12913 13102 = true := by decide +kernel
theorem part1697669 : scan (.fork 59 deck) 1 7 4 f1697669 5 13913 131030 = true := by decide +kernel
theorem part1697670 : scan (.fork 59 deck) 1 7 4 f1697670 5 23913 131031 = true := by decide +kernel
theorem part1697671 : scan (.fork 59 deck) 1 7 4 f1697671 5 33913 131032 = true := by decide +kernel
theorem part1697674 : scan (.fork 59 deck) 1 7 4 f1697674 5 63913 131035 = true := by decide +kernel
theorem part1697675 : scan (.fork 59 deck) 1 7 4 f1697675 5 73913 131036 = true := by decide +kernel
theorem part1697676 : scan (.fork 59 deck) 1 7 4 f1697676 5 83913 131037 = true := by decide +kernel
theorem part1697678 : scan (.fork 59 deck) 1 7 4 f1697678 5 103913 131039 = true := by decide +kernel
theorem part1697679 : scan (.fork 59 deck) 1 7 4 f1697679 5 113913 131040 = true := by decide +kernel
theorem part1697681 : scan (.fork 59 deck) 1 7 4 f1697681 5 133913 131042 = true := by decide +kernel
theorem part89351 : scan (.fork 59 deck) 1 7 5 f89351 4 13913 13103 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1697669
  · apply takeCell
    · decide +kernel
    · exact part1697670
  · apply takeCell
    · decide +kernel
    · exact part1697671
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1697674
  · apply takeCell
    · decide +kernel
    · exact part1697675
  · apply takeCell
    · decide +kernel
    · exact part1697676
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1697678
  · apply takeCell
    · decide +kernel
    · exact part1697679
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1697681
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89352 : scan (.fork 59 deck) 1 7 5 f89352 4 14913 13104 = true := by decide +kernel
theorem part89353 : scan (.fork 59 deck) 1 7 5 f89353 4 15913 13105 = true := by decide +kernel
theorem part89354 : scan (.fork 59 deck) 1 7 5 f89354 4 16913 13106 = true := by decide +kernel
theorem part89355 : scan (.fork 59 deck) 1 7 5 f89355 4 17913 13107 = true := by decide +kernel
theorem part89356 : scan (.fork 59 deck) 1 7 5 f89356 4 18913 13108 = true := by decide +kernel
theorem part4702 : scan (.fork 59 deck) 1 7 6 f4702 3 913 1309 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89338
  · apply takeCell
    · decide +kernel
    · exact part89339
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89342
  · apply takeCell
    · decide +kernel
    · exact part89343
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89346
  · apply takeCell
    · decide +kernel
    · exact part89347
  · apply takeCell
    · decide +kernel
    · exact part89348
  · apply takeCell
    · decide +kernel
    · exact part89349
  · apply takeCell
    · decide +kernel
    · exact part89350
  · apply takeCell
    · decide +kernel
    · exact part89351
  · apply takeCell
    · decide +kernel
    · exact part89352
  · apply takeCell
    · decide +kernel
    · exact part89353
  · apply takeCell
    · decide +kernel
    · exact part89354
  · apply takeCell
    · decide +kernel
    · exact part89355
  · apply takeCell
    · decide +kernel
    · exact part89356

theorem part89358 : scan (.fork 59 deck) 1 7 5 f89358 4 2013 13101 = true := by decide +kernel
theorem part89359 : scan (.fork 59 deck) 1 7 5 f89359 4 3013 13102 = true := by decide +kernel
theorem part89362 : scan (.fork 59 deck) 1 7 5 f89362 4 6013 13105 = true := by decide +kernel
theorem part89366 : scan (.fork 59 deck) 1 7 5 f89366 4 10013 13109 = true := by decide +kernel
theorem part89367 : scan (.fork 59 deck) 1 7 5 f89367 4 11013 13110 = true := by decide +kernel
theorem part4703 : scan (.fork 59 deck) 1 7 6 f4703 3 1013 1310 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89358
  · apply takeCell
    · decide +kernel
    · exact part89359
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89362
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89366
  · apply takeCell
    · decide +kernel
    · exact part89367
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89376 : scan (.fork 59 deck) 1 7 5 f89376 4 1113 13110 = true := by decide +kernel
theorem part89377 : scan (.fork 59 deck) 1 7 5 f89377 4 2113 13111 = true := by decide +kernel
theorem part89378 : scan (.fork 59 deck) 1 7 5 f89378 4 3113 13112 = true := by decide +kernel
theorem part89381 : scan (.fork 59 deck) 1 7 5 f89381 4 6113 13115 = true := by decide +kernel
theorem part89382 : scan (.fork 59 deck) 1 7 5 f89382 4 7113 13116 = true := by decide +kernel
theorem part89383 : scan (.fork 59 deck) 1 7 5 f89383 4 8113 13117 = true := by decide +kernel
theorem part89385 : scan (.fork 59 deck) 1 7 5 f89385 4 10113 13119 = true := by decide +kernel
theorem part89386 : scan (.fork 59 deck) 1 7 5 f89386 4 11113 13120 = true := by decide +kernel
theorem part89387 : scan (.fork 59 deck) 1 7 5 f89387 4 12113 13121 = true := by decide +kernel
theorem part89389 : scan (.fork 59 deck) 1 7 5 f89389 4 14113 13123 = true := by decide +kernel
theorem part89390 : scan (.fork 59 deck) 1 7 5 f89390 4 15113 13124 = true := by decide +kernel
theorem part89391 : scan (.fork 59 deck) 1 7 5 f89391 4 16113 13125 = true := by decide +kernel
theorem part4704 : scan (.fork 59 deck) 1 7 6 f4704 3 1113 1311 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89376
  · apply takeCell
    · decide +kernel
    · exact part89377
  · apply takeCell
    · decide +kernel
    · exact part89378
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89381
  · apply takeCell
    · decide +kernel
    · exact part89382
  · apply takeCell
    · decide +kernel
    · exact part89383
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89385
  · apply takeCell
    · decide +kernel
    · exact part89386
  · apply takeCell
    · decide +kernel
    · exact part89387
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89389
  · apply takeCell
    · decide +kernel
    · exact part89390
  · apply takeCell
    · decide +kernel
    · exact part89391
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89395 : scan (.fork 59 deck) 1 7 5 f89395 4 1213 13120 = true := by decide +kernel
theorem part89396 : scan (.fork 59 deck) 1 7 5 f89396 4 2213 13121 = true := by decide +kernel
theorem part89397 : scan (.fork 59 deck) 1 7 5 f89397 4 3213 13122 = true := by decide +kernel
theorem part89404 : scan (.fork 59 deck) 1 7 5 f89404 4 10213 13129 = true := by decide +kernel
theorem part4705 : scan (.fork 59 deck) 1 7 6 f4705 3 1213 1312 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89395
  · apply takeCell
    · decide +kernel
    · exact part89396
  · apply takeCell
    · decide +kernel
    · exact part89397
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89404
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89418 : scan (.fork 59 deck) 1 7 5 f89418 4 5313 13134 = true := by decide +kernel
theorem part89419 : scan (.fork 59 deck) 1 7 5 f89419 4 6313 13135 = true := by decide +kernel
theorem part89422 : scan (.fork 59 deck) 1 7 5 f89422 4 9313 13138 = true := by decide +kernel
theorem part89423 : scan (.fork 59 deck) 1 7 5 f89423 4 10313 13139 = true := by decide +kernel
theorem part89424 : scan (.fork 59 deck) 1 7 5 f89424 4 11313 13140 = true := by decide +kernel
theorem part89425 : scan (.fork 59 deck) 1 7 5 f89425 4 12313 13141 = true := by decide +kernel
theorem part89426 : scan (.fork 59 deck) 1 7 5 f89426 4 13313 13142 = true := by decide +kernel
theorem part89427 : scan (.fork 59 deck) 1 7 5 f89427 4 14313 13143 = true := by decide +kernel
theorem part89428 : scan (.fork 59 deck) 1 7 5 f89428 4 15313 13144 = true := by decide +kernel
theorem part89431 : scan (.fork 59 deck) 1 7 5 f89431 4 18313 13147 = true := by decide +kernel
theorem part4706 : scan (.fork 59 deck) 1 7 6 f4706 3 1313 1313 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89418
  · apply takeCell
    · decide +kernel
    · exact part89419
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89422
  · apply takeCell
    · decide +kernel
    · exact part89423
  · apply takeCell
    · decide +kernel
    · exact part89424
  · apply takeCell
    · decide +kernel
    · exact part89425
  · apply takeCell
    · decide +kernel
    · exact part89426
  · apply takeCell
    · decide +kernel
    · exact part89427
  · apply takeCell
    · decide +kernel
    · exact part89428
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89431
  · decide +kernel

theorem part4707 : scan (.fork 59 deck) 1 7 6 f4707 3 1413 1314 = true := by decide +kernel
theorem part89457 : scan (.fork 59 deck) 1 7 5 f89457 4 6513 13155 = true := by decide +kernel
theorem part89458 : scan (.fork 59 deck) 1 7 5 f89458 4 7513 13156 = true := by decide +kernel
theorem part89460 : scan (.fork 59 deck) 1 7 5 f89460 4 9513 13158 = true := by decide +kernel
theorem part89462 : scan (.fork 59 deck) 1 7 5 f89462 4 11513 13160 = true := by decide +kernel
theorem part89463 : scan (.fork 59 deck) 1 7 5 f89463 4 12513 13161 = true := by decide +kernel
theorem part89464 : scan (.fork 59 deck) 1 7 5 f89464 4 13513 13162 = true := by decide +kernel
theorem part89465 : scan (.fork 59 deck) 1 7 5 f89465 4 14513 13163 = true := by decide +kernel
theorem part89466 : scan (.fork 59 deck) 1 7 5 f89466 4 15513 13164 = true := by decide +kernel
theorem part89467 : scan (.fork 59 deck) 1 7 5 f89467 4 16513 13165 = true := by decide +kernel
theorem part89468 : scan (.fork 59 deck) 1 7 5 f89468 4 17513 13166 = true := by decide +kernel
theorem part89469 : scan (.fork 59 deck) 1 7 5 f89469 4 18513 13167 = true := by decide +kernel
theorem part89470 : scan (.fork 59 deck) 1 7 5 f89470 4 19513 13168 = true := by decide +kernel
theorem part4708 : scan (.fork 59 deck) 1 7 6 f4708 3 1513 1315 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89457
  · apply takeCell
    · decide +kernel
    · exact part89458
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89460
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89462
  · apply takeCell
    · decide +kernel
    · exact part89463
  · apply takeCell
    · decide +kernel
    · exact part89464
  · apply takeCell
    · decide +kernel
    · exact part89465
  · apply takeCell
    · decide +kernel
    · exact part89466
  · apply takeCell
    · decide +kernel
    · exact part89467
  · apply takeCell
    · decide +kernel
    · exact part89468
  · apply takeCell
    · decide +kernel
    · exact part89469
  · apply takeCell
    · decide +kernel
    · exact part89470

theorem part89471 : scan (.fork 59 deck) 1 7 5 f89471 4 1613 13160 = true := by decide +kernel
theorem part89472 : scan (.fork 59 deck) 1 7 5 f89472 4 2613 13161 = true := by decide +kernel
theorem part89474 : scan (.fork 59 deck) 1 7 5 f89474 4 4613 13163 = true := by decide +kernel
theorem part89476 : scan (.fork 59 deck) 1 7 5 f89476 4 6613 13165 = true := by decide +kernel
theorem part89480 : scan (.fork 59 deck) 1 7 5 f89480 4 10613 13169 = true := by decide +kernel
theorem part4709 : scan (.fork 59 deck) 1 7 6 f4709 3 1613 1316 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89471
  · apply takeCell
    · decide +kernel
    · exact part89472
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89474
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89476
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89480
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89498 : scan (.fork 59 deck) 1 7 5 f89498 4 9713 13178 = true := by decide +kernel
theorem part89499 : scan (.fork 59 deck) 1 7 5 f89499 4 10713 13179 = true := by decide +kernel
theorem part89500 : scan (.fork 59 deck) 1 7 5 f89500 4 11713 13180 = true := by decide +kernel
theorem part89506 : scan (.fork 59 deck) 1 7 5 f89506 4 17713 13186 = true := by decide +kernel
theorem part89507 : scan (.fork 59 deck) 1 7 5 f89507 4 18713 13187 = true := by decide +kernel
theorem part4710 : scan (.fork 59 deck) 1 7 6 f4710 3 1713 1317 = true := by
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
    · exact part89498
  · apply takeCell
    · decide +kernel
    · exact part89499
  · apply takeCell
    · decide +kernel
    · exact part89500
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89506
  · apply takeCell
    · decide +kernel
    · exact part89507
  · decide +kernel

theorem part89509 : scan (.fork 59 deck) 1 7 5 f89509 4 1813 13180 = true := by decide +kernel
theorem part89513 : scan (.fork 59 deck) 1 7 5 f89513 4 5813 13184 = true := by decide +kernel
theorem part89518 : scan (.fork 59 deck) 1 7 5 f89518 4 10813 13189 = true := by decide +kernel
theorem part89522 : scan (.fork 59 deck) 1 7 5 f89522 4 14813 13193 = true := by decide +kernel
theorem part89526 : scan (.fork 59 deck) 1 7 5 f89526 4 18813 13197 = true := by decide +kernel
theorem part4711 : scan (.fork 59 deck) 1 7 6 f4711 3 1813 1318 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89509
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89513
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89518
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89522
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89526
  · decide +kernel

theorem part247 : scan (.fork 59 deck) 1 7 7 f247 2 13 130 = true := by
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
    · exact part4700
  · apply takeCell
    · decide +kernel
    · exact part4701
  · apply takeCell
    · decide +kernel
    · exact part4702
  · apply takeCell
    · decide +kernel
    · exact part4703
  · apply takeCell
    · decide +kernel
    · exact part4704
  · apply takeCell
    · decide +kernel
    · exact part4705
  · apply takeCell
    · decide +kernel
    · exact part4706
  · apply takeCell
    · decide +kernel
    · exact part4707
  · apply takeCell
    · decide +kernel
    · exact part4708
  · apply takeCell
    · decide +kernel
    · exact part4709
  · apply takeCell
    · decide +kernel
    · exact part4710
  · apply takeCell
    · decide +kernel
    · exact part4711

theorem part89528 : scan (.fork 59 deck) 1 7 5 f89528 4 23 13100 = true := by decide +kernel
theorem part89529 : scan (.fork 59 deck) 1 7 5 f89529 4 1023 13101 = true := by decide +kernel
theorem part89530 : scan (.fork 59 deck) 1 7 5 f89530 4 2023 13102 = true := by decide +kernel
theorem part89531 : scan (.fork 59 deck) 1 7 5 f89531 4 3023 13103 = true := by decide +kernel
theorem part89532 : scan (.fork 59 deck) 1 7 5 f89532 4 4023 13104 = true := by decide +kernel
theorem part89533 : scan (.fork 59 deck) 1 7 5 f89533 4 5023 13105 = true := by decide +kernel
theorem part89535 : scan (.fork 59 deck) 1 7 5 f89535 4 7023 13107 = true := by decide +kernel
theorem part89538 : scan (.fork 59 deck) 1 7 5 f89538 4 10023 13110 = true := by decide +kernel
theorem part89539 : scan (.fork 59 deck) 1 7 5 f89539 4 11023 13111 = true := by decide +kernel
theorem part4712 : scan (.fork 59 deck) 1 7 6 f4712 3 23 1310 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89528
  · apply takeCell
    · decide +kernel
    · exact part89529
  · apply takeCell
    · decide +kernel
    · exact part89530
  · apply takeCell
    · decide +kernel
    · exact part89531
  · apply takeCell
    · decide +kernel
    · exact part89532
  · apply takeCell
    · decide +kernel
    · exact part89533
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89535
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89538
  · apply takeCell
    · decide +kernel
    · exact part89539
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89556 : scan (.fork 59 deck) 1 7 5 f89556 4 9123 13119 = true := by decide +kernel
theorem part1701640 : scan (.fork 59 deck) 1 7 4 f1701640 5 13123 131230 = true := by decide +kernel
theorem part1701641 : scan (.fork 59 deck) 1 7 4 f1701641 5 23123 131231 = true := by decide +kernel
theorem part1701642 : scan (.fork 59 deck) 1 7 4 f1701642 5 33123 131232 = true := by decide +kernel
theorem part1701644 : scan (.fork 59 deck) 1 7 4 f1701644 5 53123 131234 = true := by decide +kernel
theorem part1701650 : scan (.fork 59 deck) 1 7 4 f1701650 5 113123 131240 = true := by decide +kernel
theorem part1701651 : scan (.fork 59 deck) 1 7 4 f1701651 5 123123 131241 = true := by decide +kernel
theorem part1701652 : scan (.fork 59 deck) 1 7 4 f1701652 5 133123 131242 = true := by decide +kernel
theorem part1701653 : scan (.fork 59 deck) 1 7 4 f1701653 5 143123 131243 = true := by decide +kernel
theorem part1701655 : scan (.fork 59 deck) 1 7 4 f1701655 5 163123 131245 = true := by decide +kernel
theorem part89560 : scan (.fork 59 deck) 1 7 5 f89560 4 13123 13123 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1701640
  · apply takeCell
    · decide +kernel
    · exact part1701641
  · apply takeCell
    · decide +kernel
    · exact part1701642
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1701644
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1701650
  · apply takeCell
    · decide +kernel
    · exact part1701651
  · apply takeCell
    · decide +kernel
    · exact part1701652
  · apply takeCell
    · decide +kernel
    · exact part1701653
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1701655
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89561 : scan (.fork 59 deck) 1 7 5 f89561 4 14123 13124 = true := by decide +kernel
theorem part89562 : scan (.fork 59 deck) 1 7 5 f89562 4 15123 13125 = true := by decide +kernel
theorem part89563 : scan (.fork 59 deck) 1 7 5 f89563 4 16123 13126 = true := by decide +kernel
theorem part89564 : scan (.fork 59 deck) 1 7 5 f89564 4 17123 13127 = true := by decide +kernel
theorem part89565 : scan (.fork 59 deck) 1 7 5 f89565 4 18123 13128 = true := by decide +kernel
theorem part4713 : scan (.fork 59 deck) 1 7 6 f4713 3 123 1311 = true := by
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
    · exact part89556
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89560
  · apply takeCell
    · decide +kernel
    · exact part89561
  · apply takeCell
    · decide +kernel
    · exact part89562
  · apply takeCell
    · decide +kernel
    · exact part89563
  · apply takeCell
    · decide +kernel
    · exact part89564
  · apply takeCell
    · decide +kernel
    · exact part89565

theorem part89567 : scan (.fork 59 deck) 1 7 5 f89567 4 1223 13121 = true := by decide +kernel
theorem part89568 : scan (.fork 59 deck) 1 7 5 f89568 4 2223 13122 = true := by decide +kernel
theorem part89569 : scan (.fork 59 deck) 1 7 5 f89569 4 3223 13123 = true := by decide +kernel
theorem part89571 : scan (.fork 59 deck) 1 7 5 f89571 4 5223 13125 = true := by decide +kernel
theorem part89572 : scan (.fork 59 deck) 1 7 5 f89572 4 6223 13126 = true := by decide +kernel
theorem part89574 : scan (.fork 59 deck) 1 7 5 f89574 4 8223 13128 = true := by decide +kernel
theorem part89575 : scan (.fork 59 deck) 1 7 5 f89575 4 9223 13129 = true := by decide +kernel
theorem part89576 : scan (.fork 59 deck) 1 7 5 f89576 4 10223 13130 = true := by decide +kernel
theorem part89580 : scan (.fork 59 deck) 1 7 5 f89580 4 14223 13134 = true := by decide +kernel
theorem part4714 : scan (.fork 59 deck) 1 7 6 f4714 3 223 1312 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89567
  · apply takeCell
    · decide +kernel
    · exact part89568
  · apply takeCell
    · decide +kernel
    · exact part89569
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89571
  · apply takeCell
    · decide +kernel
    · exact part89572
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89574
  · apply takeCell
    · decide +kernel
    · exact part89575
  · apply takeCell
    · decide +kernel
    · exact part89576
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89580
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89587 : scan (.fork 59 deck) 1 7 5 f89587 4 2323 13132 = true := by decide +kernel
theorem part89591 : scan (.fork 59 deck) 1 7 5 f89591 4 6323 13136 = true := by decide +kernel
theorem part89592 : scan (.fork 59 deck) 1 7 5 f89592 4 7323 13137 = true := by decide +kernel
theorem part89593 : scan (.fork 59 deck) 1 7 5 f89593 4 8323 13138 = true := by decide +kernel
theorem part89594 : scan (.fork 59 deck) 1 7 5 f89594 4 9323 13139 = true := by decide +kernel
theorem part89595 : scan (.fork 59 deck) 1 7 5 f89595 4 10323 13140 = true := by decide +kernel
theorem part89596 : scan (.fork 59 deck) 1 7 5 f89596 4 11323 13141 = true := by decide +kernel
theorem part89600 : scan (.fork 59 deck) 1 7 5 f89600 4 15323 13145 = true := by decide +kernel
theorem part89602 : scan (.fork 59 deck) 1 7 5 f89602 4 17323 13147 = true := by decide +kernel
theorem part4715 : scan (.fork 59 deck) 1 7 6 f4715 3 323 1313 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89587
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89591
  · apply takeCell
    · decide +kernel
    · exact part89592
  · apply takeCell
    · decide +kernel
    · exact part89593
  · apply takeCell
    · decide +kernel
    · exact part89594
  · apply takeCell
    · decide +kernel
    · exact part89595
  · apply takeCell
    · decide +kernel
    · exact part89596
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89600
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89602
  · decide +kernel

theorem part89604 : scan (.fork 59 deck) 1 7 5 f89604 4 423 13140 = true := by decide +kernel
theorem part89605 : scan (.fork 59 deck) 1 7 5 f89605 4 1423 13141 = true := by decide +kernel
theorem part89606 : scan (.fork 59 deck) 1 7 5 f89606 4 2423 13142 = true := by decide +kernel
theorem part89607 : scan (.fork 59 deck) 1 7 5 f89607 4 3423 13143 = true := by decide +kernel
theorem part89608 : scan (.fork 59 deck) 1 7 5 f89608 4 4423 13144 = true := by decide +kernel
theorem part89609 : scan (.fork 59 deck) 1 7 5 f89609 4 5423 13145 = true := by decide +kernel
theorem part89610 : scan (.fork 59 deck) 1 7 5 f89610 4 6423 13146 = true := by decide +kernel
theorem part89612 : scan (.fork 59 deck) 1 7 5 f89612 4 8423 13148 = true := by decide +kernel
theorem part89614 : scan (.fork 59 deck) 1 7 5 f89614 4 10423 13150 = true := by decide +kernel
theorem part89615 : scan (.fork 59 deck) 1 7 5 f89615 4 11423 13151 = true := by decide +kernel
theorem part1702706 : scan (.fork 59 deck) 1 7 4 f1702706 5 32423 131522 = true := by decide +kernel
theorem part1702713 : scan (.fork 59 deck) 1 7 4 f1702713 5 102423 131529 = true := by decide +kernel
theorem part1702714 : scan (.fork 59 deck) 1 7 4 f1702714 5 112423 131530 = true := by decide +kernel
theorem part1702715 : scan (.fork 59 deck) 1 7 4 f1702715 5 122423 131531 = true := by decide +kernel
theorem part1702716 : scan (.fork 59 deck) 1 7 4 f1702716 5 132423 131532 = true := by decide +kernel
theorem part1702718 : scan (.fork 59 deck) 1 7 4 f1702718 5 152423 131534 = true := by decide +kernel
theorem part89616 : scan (.fork 59 deck) 1 7 5 f89616 4 12423 13152 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1702706
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1702713
  · apply takeCell
    · decide +kernel
    · exact part1702714
  · apply takeCell
    · decide +kernel
    · exact part1702715
  · apply takeCell
    · decide +kernel
    · exact part1702716
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1702718
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part89618 : scan (.fork 59 deck) 1 7 5 f89618 4 14423 13154 = true := by decide +kernel
theorem part89619 : scan (.fork 59 deck) 1 7 5 f89619 4 15423 13155 = true := by decide +kernel
theorem part4716 : scan (.fork 59 deck) 1 7 6 f4716 3 423 1314 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89604
  · apply takeCell
    · decide +kernel
    · exact part89605
  · apply takeCell
    · decide +kernel
    · exact part89606
  · apply takeCell
    · decide +kernel
    · exact part89607
  · apply takeCell
    · decide +kernel
    · exact part89608
  · apply takeCell
    · decide +kernel
    · exact part89609
  · apply takeCell
    · decide +kernel
    · exact part89610
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89612
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89614
  · apply takeCell
    · decide +kernel
    · exact part89615
  · apply takeCell
    · decide +kernel
    · exact part89616
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89618
  · apply takeCell
    · decide +kernel
    · exact part89619
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4717 : scan (.fork 59 deck) 1 7 6 f4717 3 523 1315 = true := by decide +kernel
theorem part89642 : scan (.fork 59 deck) 1 7 5 f89642 4 623 13160 = true := by decide +kernel
theorem part1703221 : scan (.fork 59 deck) 1 7 4 f1703221 5 41623 131614 = true := by decide +kernel
theorem part1703227 : scan (.fork 59 deck) 1 7 4 f1703227 5 101623 131620 = true := by decide +kernel
theorem part1703228 : scan (.fork 59 deck) 1 7 4 f1703228 5 111623 131621 = true := by decide +kernel
theorem part1703230 : scan (.fork 59 deck) 1 7 4 f1703230 5 131623 131623 = true := by decide +kernel
theorem part1703234 : scan (.fork 59 deck) 1 7 4 f1703234 5 171623 131627 = true := by decide +kernel
theorem part89643 : scan (.fork 59 deck) 1 7 5 f89643 4 1623 13161 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1703221
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1703227
  · apply takeCell
    · decide +kernel
    · exact part1703228
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1703230
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1703234
  · decide +kernel

theorem part89644 : scan (.fork 59 deck) 1 7 5 f89644 4 2623 13162 = true := by decide +kernel
theorem part89648 : scan (.fork 59 deck) 1 7 5 f89648 4 6623 13166 = true := by decide +kernel
theorem part89651 : scan (.fork 59 deck) 1 7 5 f89651 4 9623 13169 = true := by decide +kernel
theorem part89652 : scan (.fork 59 deck) 1 7 5 f89652 4 10623 13170 = true := by decide +kernel
theorem part89653 : scan (.fork 59 deck) 1 7 5 f89653 4 11623 13171 = true := by decide +kernel
theorem part89655 : scan (.fork 59 deck) 1 7 5 f89655 4 13623 13173 = true := by decide +kernel
theorem part89656 : scan (.fork 59 deck) 1 7 5 f89656 4 14623 13174 = true := by decide +kernel
theorem part89660 : scan (.fork 59 deck) 1 7 5 f89660 4 18623 13178 = true := by decide +kernel
theorem part4718 : scan (.fork 59 deck) 1 7 6 f4718 3 623 1316 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89642
  · apply takeCell
    · decide +kernel
    · exact part89643
  · apply takeCell
    · decide +kernel
    · exact part89644
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89648
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89651
  · apply takeCell
    · decide +kernel
    · exact part89652
  · apply takeCell
    · decide +kernel
    · exact part89653
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89655
  · apply takeCell
    · decide +kernel
    · exact part89656
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89660

theorem part89663 : scan (.fork 59 deck) 1 7 5 f89663 4 2723 13172 = true := by decide +kernel
theorem part89664 : scan (.fork 59 deck) 1 7 5 f89664 4 3723 13173 = true := by decide +kernel
theorem part89670 : scan (.fork 59 deck) 1 7 5 f89670 4 9723 13179 = true := by decide +kernel
theorem part89671 : scan (.fork 59 deck) 1 7 5 f89671 4 10723 13180 = true := by decide +kernel
theorem part89672 : scan (.fork 59 deck) 1 7 5 f89672 4 11723 13181 = true := by decide +kernel
theorem part89673 : scan (.fork 59 deck) 1 7 5 f89673 4 12723 13182 = true := by decide +kernel
theorem part89676 : scan (.fork 59 deck) 1 7 5 f89676 4 15723 13185 = true := by decide +kernel
theorem part89677 : scan (.fork 59 deck) 1 7 5 f89677 4 16723 13186 = true := by decide +kernel
theorem part89678 : scan (.fork 59 deck) 1 7 5 f89678 4 17723 13187 = true := by decide +kernel
theorem part4719 : scan (.fork 59 deck) 1 7 6 f4719 3 723 1317 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89663
  · apply takeCell
    · decide +kernel
    · exact part89664
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89670
  · apply takeCell
    · decide +kernel
    · exact part89671
  · apply takeCell
    · decide +kernel
    · exact part89672
  · apply takeCell
    · decide +kernel
    · exact part89673
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89676
  · apply takeCell
    · decide +kernel
    · exact part89677
  · apply takeCell
    · decide +kernel
    · exact part89678
  · decide +kernel

theorem part89681 : scan (.fork 59 deck) 1 7 5 f89681 4 1823 13181 = true := by decide +kernel
theorem part89682 : scan (.fork 59 deck) 1 7 5 f89682 4 2823 13182 = true := by decide +kernel
theorem part89685 : scan (.fork 59 deck) 1 7 5 f89685 4 5823 13185 = true := by decide +kernel
theorem part89692 : scan (.fork 59 deck) 1 7 5 f89692 4 12823 13192 = true := by decide +kernel
theorem part89693 : scan (.fork 59 deck) 1 7 5 f89693 4 13823 13193 = true := by decide +kernel
theorem part89694 : scan (.fork 59 deck) 1 7 5 f89694 4 14823 13194 = true := by decide +kernel
theorem part89698 : scan (.fork 59 deck) 1 7 5 f89698 4 18823 13198 = true := by decide +kernel
theorem part4720 : scan (.fork 59 deck) 1 7 6 f4720 3 823 1318 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89681
  · apply takeCell
    · decide +kernel
    · exact part89682
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89685
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89692
  · apply takeCell
    · decide +kernel
    · exact part89693
  · apply takeCell
    · decide +kernel
    · exact part89694
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89698

theorem part4721 : scan (.fork 59 deck) 1 7 6 f4721 3 923 1319 = true := by decide +kernel
theorem part89719 : scan (.fork 59 deck) 1 7 5 f89719 4 2023 13201 = true := by decide +kernel
theorem part89720 : scan (.fork 59 deck) 1 7 5 f89720 4 3023 13202 = true := by decide +kernel
theorem part89736 : scan (.fork 59 deck) 1 7 5 f89736 4 19023 13218 = true := by decide +kernel
theorem part4722 : scan (.fork 59 deck) 1 7 6 f4722 3 1023 1320 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89719
  · apply takeCell
    · decide +kernel
    · exact part89720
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
    · exact part89736

theorem part4723 : scan (.fork 59 deck) 1 7 6 f4723 3 1123 1321 = true := by decide +kernel
theorem part89803 : scan (.fork 59 deck) 1 7 5 f89803 4 10423 13249 = true := by decide +kernel
theorem part89804 : scan (.fork 59 deck) 1 7 5 f89804 4 11423 13250 = true := by decide +kernel
theorem part89807 : scan (.fork 59 deck) 1 7 5 f89807 4 14423 13253 = true := by decide +kernel
theorem part89808 : scan (.fork 59 deck) 1 7 5 f89808 4 15423 13254 = true := by decide +kernel
theorem part89810 : scan (.fork 59 deck) 1 7 5 f89810 4 17423 13256 = true := by decide +kernel
theorem part89811 : scan (.fork 59 deck) 1 7 5 f89811 4 18423 13257 = true := by decide +kernel
theorem part89812 : scan (.fork 59 deck) 1 7 5 f89812 4 19423 13258 = true := by decide +kernel
theorem part4726 : scan (.fork 59 deck) 1 7 6 f4726 3 1423 1324 = true := by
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
    · exact part89803
  · apply takeCell
    · decide +kernel
    · exact part89804
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89807
  · apply takeCell
    · decide +kernel
    · exact part89808
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89810
  · apply takeCell
    · decide +kernel
    · exact part89811
  · apply takeCell
    · decide +kernel
    · exact part89812

theorem part89814 : scan (.fork 59 deck) 1 7 5 f89814 4 2523 13251 = true := by decide +kernel
theorem part89815 : scan (.fork 59 deck) 1 7 5 f89815 4 3523 13252 = true := by decide +kernel
theorem part89816 : scan (.fork 59 deck) 1 7 5 f89816 4 4523 13253 = true := by decide +kernel
theorem part89822 : scan (.fork 59 deck) 1 7 5 f89822 4 10523 13259 = true := by decide +kernel
theorem part89823 : scan (.fork 59 deck) 1 7 5 f89823 4 11523 13260 = true := by decide +kernel
theorem part89824 : scan (.fork 59 deck) 1 7 5 f89824 4 12523 13261 = true := by decide +kernel
theorem part89825 : scan (.fork 59 deck) 1 7 5 f89825 4 13523 13262 = true := by decide +kernel
theorem part89828 : scan (.fork 59 deck) 1 7 5 f89828 4 16523 13265 = true := by decide +kernel
theorem part89829 : scan (.fork 59 deck) 1 7 5 f89829 4 17523 13266 = true := by decide +kernel
theorem part4727 : scan (.fork 59 deck) 1 7 6 f4727 3 1523 1325 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89814
  · apply takeCell
    · decide +kernel
    · exact part89815
  · apply takeCell
    · decide +kernel
    · exact part89816
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89822
  · apply takeCell
    · decide +kernel
    · exact part89823
  · apply takeCell
    · decide +kernel
    · exact part89824
  · apply takeCell
    · decide +kernel
    · exact part89825
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89828
  · apply takeCell
    · decide +kernel
    · exact part89829
  · decide +kernel
  · decide +kernel

theorem part4728 : scan (.fork 59 deck) 1 7 6 f4728 3 1623 1326 = true := by decide +kernel
theorem part89879 : scan (.fork 59 deck) 1 7 5 f89879 4 10823 13289 = true := by decide +kernel
theorem part89880 : scan (.fork 59 deck) 1 7 5 f89880 4 11823 13290 = true := by decide +kernel
theorem part89884 : scan (.fork 59 deck) 1 7 5 f89884 4 15823 13294 = true := by decide +kernel
theorem part89887 : scan (.fork 59 deck) 1 7 5 f89887 4 18823 13297 = true := by decide +kernel
theorem part89888 : scan (.fork 59 deck) 1 7 5 f89888 4 19823 13298 = true := by decide +kernel
theorem part4730 : scan (.fork 59 deck) 1 7 6 f4730 3 1823 1328 = true := by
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
    · exact part89879
  · apply takeCell
    · decide +kernel
    · exact part89880
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89884
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89887
  · apply takeCell
    · decide +kernel
    · exact part89888

theorem part248 : scan (.fork 59 deck) 1 7 7 f248 2 23 131 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4712
  · apply takeCell
    · decide +kernel
    · exact part4713
  · apply takeCell
    · decide +kernel
    · exact part4714
  · apply takeCell
    · decide +kernel
    · exact part4715
  · apply takeCell
    · decide +kernel
    · exact part4716
  · apply takeCell
    · decide +kernel
    · exact part4717
  · apply takeCell
    · decide +kernel
    · exact part4718
  · apply takeCell
    · decide +kernel
    · exact part4719
  · apply takeCell
    · decide +kernel
    · exact part4720
  · apply takeCell
    · decide +kernel
    · exact part4721
  · apply takeCell
    · decide +kernel
    · exact part4722
  · apply takeCell
    · decide +kernel
    · exact part4723
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4726
  · apply takeCell
    · decide +kernel
    · exact part4727
  · apply takeCell
    · decide +kernel
    · exact part4728
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4730

theorem part4733 : scan (.fork 59 deck) 1 7 6 f4733 3 233 1322 = true := by decide +kernel
theorem part4734 : scan (.fork 59 deck) 1 7 6 f4734 3 333 1323 = true := by decide +kernel
theorem part4735 : scan (.fork 59 deck) 1 7 6 f4735 3 433 1324 = true := by decide +kernel
theorem part4738 : scan (.fork 59 deck) 1 7 6 f4738 3 733 1327 = true := by decide +kernel
theorem part4740 : scan (.fork 59 deck) 1 7 6 f4740 3 933 1329 = true := by decide +kernel
theorem part90138 : scan (.fork 59 deck) 1 7 5 f90138 4 3333 13332 = true := by decide +kernel
theorem part90145 : scan (.fork 59 deck) 1 7 5 f90145 4 10333 13339 = true := by decide +kernel
theorem part90147 : scan (.fork 59 deck) 1 7 5 f90147 4 12333 13341 = true := by decide +kernel
theorem part90148 : scan (.fork 59 deck) 1 7 5 f90148 4 13333 13342 = true := by decide +kernel
theorem part90149 : scan (.fork 59 deck) 1 7 5 f90149 4 14333 13343 = true := by decide +kernel
theorem part4744 : scan (.fork 59 deck) 1 7 6 f4744 3 1333 1333 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part90138
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part90145
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part90147
  · apply takeCell
    · decide +kernel
    · exact part90148
  · apply takeCell
    · decide +kernel
    · exact part90149
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4745 : scan (.fork 59 deck) 1 7 6 f4745 3 1433 1334 = true := by decide +kernel
theorem part4746 : scan (.fork 59 deck) 1 7 6 f4746 3 1533 1335 = true := by decide +kernel
theorem part4747 : scan (.fork 59 deck) 1 7 6 f4747 3 1633 1336 = true := by decide +kernel
theorem part249 : scan (.fork 59 deck) 1 7 7 f249 2 33 132 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4733
  · apply takeCell
    · decide +kernel
    · exact part4734
  · apply takeCell
    · decide +kernel
    · exact part4735
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4738
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4740
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4744
  · apply takeCell
    · decide +kernel
    · exact part4745
  · apply takeCell
    · decide +kernel
    · exact part4746
  · apply takeCell
    · decide +kernel
    · exact part4747
  · decide +kernel
  · decide +kernel

theorem part4750 : scan (.fork 59 deck) 1 7 6 f4750 3 43 1330 = true := by decide +kernel
theorem part4753 : scan (.fork 59 deck) 1 7 6 f4753 3 343 1333 = true := by decide +kernel
theorem part4754 : scan (.fork 59 deck) 1 7 6 f4754 3 443 1334 = true := by decide +kernel
theorem part4756 : scan (.fork 59 deck) 1 7 6 f4756 3 643 1336 = true := by decide +kernel
theorem part4757 : scan (.fork 59 deck) 1 7 6 f4757 3 743 1337 = true := by decide +kernel
theorem part4760 : scan (.fork 59 deck) 1 7 6 f4760 3 1043 1340 = true := by decide +kernel
theorem part4761 : scan (.fork 59 deck) 1 7 6 f4761 3 1143 1341 = true := by decide +kernel
theorem part250 : scan (.fork 59 deck) 1 7 7 f250 2 43 133 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4750
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4753
  · apply takeCell
    · decide +kernel
    · exact part4754
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4756
  · apply takeCell
    · decide +kernel
    · exact part4757
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4760
  · apply takeCell
    · decide +kernel
    · exact part4761
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4778 : scan (.fork 59 deck) 1 7 6 f4778 3 953 1349 = true := by decide +kernel
theorem part4782 : scan (.fork 59 deck) 1 7 6 f4782 3 1353 1353 = true := by decide +kernel
theorem part4783 : scan (.fork 59 deck) 1 7 6 f4783 3 1453 1354 = true := by decide +kernel
theorem part90942 : scan (.fork 59 deck) 1 7 5 f90942 4 9753 13578 = true := by decide +kernel
theorem part90943 : scan (.fork 59 deck) 1 7 5 f90943 4 10753 13579 = true := by decide +kernel
theorem part90950 : scan (.fork 59 deck) 1 7 5 f90950 4 17753 13586 = true := by decide +kernel
theorem part90951 : scan (.fork 59 deck) 1 7 5 f90951 4 18753 13587 = true := by decide +kernel
theorem part90952 : scan (.fork 59 deck) 1 7 5 f90952 4 19753 13588 = true := by decide +kernel
theorem part4786 : scan (.fork 59 deck) 1 7 6 f4786 3 1753 1357 = true := by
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
    · exact part90942
  · apply takeCell
    · decide +kernel
    · exact part90943
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part90950
  · apply takeCell
    · decide +kernel
    · exact part90951
  · apply takeCell
    · decide +kernel
    · exact part90952

theorem part90958 : scan (.fork 59 deck) 1 7 5 f90958 4 6853 13585 = true := by decide +kernel
theorem part90959 : scan (.fork 59 deck) 1 7 5 f90959 4 7853 13586 = true := by decide +kernel
theorem part90966 : scan (.fork 59 deck) 1 7 5 f90966 4 14853 13593 = true := by decide +kernel
theorem part90967 : scan (.fork 59 deck) 1 7 5 f90967 4 15853 13594 = true := by decide +kernel
theorem part4787 : scan (.fork 59 deck) 1 7 6 f4787 3 1853 1358 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part90958
  · apply takeCell
    · decide +kernel
    · exact part90959
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part90966
  · apply takeCell
    · decide +kernel
    · exact part90967
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part251 : scan (.fork 59 deck) 1 7 7 f251 2 53 134 = true := by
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
    · exact part4778
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4782
  · apply takeCell
    · decide +kernel
    · exact part4783
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4786
  · apply takeCell
    · decide +kernel
    · exact part4787

theorem part4788 : scan (.fork 59 deck) 1 7 6 f4788 3 63 1350 = true := by decide +kernel
theorem part91001 : scan (.fork 59 deck) 1 7 5 f91001 4 10163 13520 = true := by decide +kernel
theorem part91002 : scan (.fork 59 deck) 1 7 5 f91002 4 11163 13521 = true := by decide +kernel
theorem part91004 : scan (.fork 59 deck) 1 7 5 f91004 4 13163 13523 = true := by decide +kernel
theorem part91009 : scan (.fork 59 deck) 1 7 5 f91009 4 18163 13528 = true := by decide +kernel
theorem part4789 : scan (.fork 59 deck) 1 7 6 f4789 3 163 1351 = true := by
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
    · exact part91001
  · apply takeCell
    · decide +kernel
    · exact part91002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91004
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91009

theorem part91010 : scan (.fork 59 deck) 1 7 5 f91010 4 263 13520 = true := by decide +kernel
theorem part91011 : scan (.fork 59 deck) 1 7 5 f91011 4 1263 13521 = true := by decide +kernel
theorem part91012 : scan (.fork 59 deck) 1 7 5 f91012 4 2263 13522 = true := by decide +kernel
theorem part91013 : scan (.fork 59 deck) 1 7 5 f91013 4 3263 13523 = true := by decide +kernel
theorem part1729305 : scan (.fork 59 deck) 1 7 4 f1729305 5 16263 135261 = true := by decide +kernel
theorem part1729306 : scan (.fork 59 deck) 1 7 4 f1729306 5 26263 135262 = true := by decide +kernel
theorem part1729314 : scan (.fork 59 deck) 1 7 4 f1729314 5 106263 135270 = true := by decide +kernel
theorem part1729315 : scan (.fork 59 deck) 1 7 4 f1729315 5 116263 135271 = true := by decide +kernel
theorem part1729318 : scan (.fork 59 deck) 1 7 4 f1729318 5 146263 135274 = true := by decide +kernel
theorem part91016 : scan (.fork 59 deck) 1 7 5 f91016 4 6263 13526 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1729305
  · apply takeCell
    · decide +kernel
    · exact part1729306
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1729314
  · apply takeCell
    · decide +kernel
    · exact part1729315
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1729318
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part91017 : scan (.fork 59 deck) 1 7 5 f91017 4 7263 13527 = true := by decide +kernel
theorem part91020 : scan (.fork 59 deck) 1 7 5 f91020 4 10263 13530 = true := by decide +kernel
theorem part91022 : scan (.fork 59 deck) 1 7 5 f91022 4 12263 13532 = true := by decide +kernel
theorem part91024 : scan (.fork 59 deck) 1 7 5 f91024 4 14263 13534 = true := by decide +kernel
theorem part91025 : scan (.fork 59 deck) 1 7 5 f91025 4 15263 13535 = true := by decide +kernel
theorem part4790 : scan (.fork 59 deck) 1 7 6 f4790 3 263 1352 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part91010
  · apply takeCell
    · decide +kernel
    · exact part91011
  · apply takeCell
    · decide +kernel
    · exact part91012
  · apply takeCell
    · decide +kernel
    · exact part91013
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91016
  · apply takeCell
    · decide +kernel
    · exact part91017
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91020
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91022
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91024
  · apply takeCell
    · decide +kernel
    · exact part91025
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4791 : scan (.fork 59 deck) 1 7 6 f4791 3 363 1353 = true := by decide +kernel
theorem part4793 : scan (.fork 59 deck) 1 7 6 f4793 3 563 1355 = true := by decide +kernel
theorem part91088 : scan (.fork 59 deck) 1 7 5 f91088 4 2663 13562 = true := by decide +kernel
theorem part91089 : scan (.fork 59 deck) 1 7 5 f91089 4 3663 13563 = true := by decide +kernel
theorem part91091 : scan (.fork 59 deck) 1 7 5 f91091 4 5663 13565 = true := by decide +kernel
theorem part91092 : scan (.fork 59 deck) 1 7 5 f91092 4 6663 13566 = true := by decide +kernel
theorem part91093 : scan (.fork 59 deck) 1 7 5 f91093 4 7663 13567 = true := by decide +kernel
theorem part91098 : scan (.fork 59 deck) 1 7 5 f91098 4 12663 13572 = true := by decide +kernel
theorem part91100 : scan (.fork 59 deck) 1 7 5 f91100 4 14663 13574 = true := by decide +kernel
theorem part91101 : scan (.fork 59 deck) 1 7 5 f91101 4 15663 13575 = true := by decide +kernel
theorem part4794 : scan (.fork 59 deck) 1 7 6 f4794 3 663 1356 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91088
  · apply takeCell
    · decide +kernel
    · exact part91089
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91091
  · apply takeCell
    · decide +kernel
    · exact part91092
  · apply takeCell
    · decide +kernel
    · exact part91093
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91098
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91100
  · apply takeCell
    · decide +kernel
    · exact part91101
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part91107 : scan (.fork 59 deck) 1 7 5 f91107 4 2763 13572 = true := by decide +kernel
theorem part91108 : scan (.fork 59 deck) 1 7 5 f91108 4 3763 13573 = true := by decide +kernel
theorem part91109 : scan (.fork 59 deck) 1 7 5 f91109 4 4763 13574 = true := by decide +kernel
theorem part91116 : scan (.fork 59 deck) 1 7 5 f91116 4 11763 13581 = true := by decide +kernel
theorem part91117 : scan (.fork 59 deck) 1 7 5 f91117 4 12763 13582 = true := by decide +kernel
theorem part91118 : scan (.fork 59 deck) 1 7 5 f91118 4 13763 13583 = true := by decide +kernel
theorem part91119 : scan (.fork 59 deck) 1 7 5 f91119 4 14763 13584 = true := by decide +kernel
theorem part91120 : scan (.fork 59 deck) 1 7 5 f91120 4 15763 13585 = true := by decide +kernel
theorem part4795 : scan (.fork 59 deck) 1 7 6 f4795 3 763 1357 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91107
  · apply takeCell
    · decide +kernel
    · exact part91108
  · apply takeCell
    · decide +kernel
    · exact part91109
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91116
  · apply takeCell
    · decide +kernel
    · exact part91117
  · apply takeCell
    · decide +kernel
    · exact part91118
  · apply takeCell
    · decide +kernel
    · exact part91119
  · apply takeCell
    · decide +kernel
    · exact part91120
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4797 : scan (.fork 59 deck) 1 7 6 f4797 3 963 1359 = true := by decide +kernel
theorem part91163 : scan (.fork 59 deck) 1 7 5 f91163 4 2063 13601 = true := by decide +kernel
theorem part91165 : scan (.fork 59 deck) 1 7 5 f91165 4 4063 13603 = true := by decide +kernel
theorem part91172 : scan (.fork 59 deck) 1 7 5 f91172 4 11063 13610 = true := by decide +kernel
theorem part91173 : scan (.fork 59 deck) 1 7 5 f91173 4 12063 13611 = true := by decide +kernel
theorem part91175 : scan (.fork 59 deck) 1 7 5 f91175 4 14063 13613 = true := by decide +kernel
theorem part91176 : scan (.fork 59 deck) 1 7 5 f91176 4 15063 13614 = true := by decide +kernel
theorem part91177 : scan (.fork 59 deck) 1 7 5 f91177 4 16063 13615 = true := by decide +kernel
theorem part4798 : scan (.fork 59 deck) 1 7 6 f4798 3 1063 1360 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91163
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91165
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91172
  · apply takeCell
    · decide +kernel
    · exact part91173
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91175
  · apply takeCell
    · decide +kernel
    · exact part91176
  · apply takeCell
    · decide +kernel
    · exact part91177
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4799 : scan (.fork 59 deck) 1 7 6 f4799 3 1163 1361 = true := by decide +kernel
theorem part4800 : scan (.fork 59 deck) 1 7 6 f4800 3 1263 1362 = true := by decide +kernel
theorem part4801 : scan (.fork 59 deck) 1 7 6 f4801 3 1363 1363 = true := by decide +kernel
theorem part91240 : scan (.fork 59 deck) 1 7 5 f91240 4 3463 13642 = true := by decide +kernel
theorem part91241 : scan (.fork 59 deck) 1 7 5 f91241 4 4463 13643 = true := by decide +kernel
theorem part91242 : scan (.fork 59 deck) 1 7 5 f91242 4 5463 13644 = true := by decide +kernel
theorem part91243 : scan (.fork 59 deck) 1 7 5 f91243 4 6463 13645 = true := by decide +kernel
theorem part91244 : scan (.fork 59 deck) 1 7 5 f91244 4 7463 13646 = true := by decide +kernel
theorem part91252 : scan (.fork 59 deck) 1 7 5 f91252 4 15463 13654 = true := by decide +kernel
theorem part4802 : scan (.fork 59 deck) 1 7 6 f4802 3 1463 1364 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91240
  · apply takeCell
    · decide +kernel
    · exact part91241
  · apply takeCell
    · decide +kernel
    · exact part91242
  · apply takeCell
    · decide +kernel
    · exact part91243
  · apply takeCell
    · decide +kernel
    · exact part91244
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91252
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4803 : scan (.fork 59 deck) 1 7 6 f4803 3 1563 1365 = true := by decide +kernel
theorem part4804 : scan (.fork 59 deck) 1 7 6 f4804 3 1663 1366 = true := by decide +kernel
theorem part91317 : scan (.fork 59 deck) 1 7 5 f91317 4 4863 13683 = true := by decide +kernel
theorem part91318 : scan (.fork 59 deck) 1 7 5 f91318 4 5863 13684 = true := by decide +kernel
theorem part91319 : scan (.fork 59 deck) 1 7 5 f91319 4 6863 13685 = true := by decide +kernel
theorem part91320 : scan (.fork 59 deck) 1 7 5 f91320 4 7863 13686 = true := by decide +kernel
theorem part91323 : scan (.fork 59 deck) 1 7 5 f91323 4 10863 13689 = true := by decide +kernel
theorem part91324 : scan (.fork 59 deck) 1 7 5 f91324 4 11863 13690 = true := by decide +kernel
theorem part91326 : scan (.fork 59 deck) 1 7 5 f91326 4 13863 13692 = true := by decide +kernel
theorem part91327 : scan (.fork 59 deck) 1 7 5 f91327 4 14863 13693 = true := by decide +kernel
theorem part91328 : scan (.fork 59 deck) 1 7 5 f91328 4 15863 13694 = true := by decide +kernel
theorem part91331 : scan (.fork 59 deck) 1 7 5 f91331 4 18863 13697 = true := by decide +kernel
theorem part91332 : scan (.fork 59 deck) 1 7 5 f91332 4 19863 13698 = true := by decide +kernel
theorem part4806 : scan (.fork 59 deck) 1 7 6 f4806 3 1863 1368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91317
  · apply takeCell
    · decide +kernel
    · exact part91318
  · apply takeCell
    · decide +kernel
    · exact part91319
  · apply takeCell
    · decide +kernel
    · exact part91320
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91323
  · apply takeCell
    · decide +kernel
    · exact part91324
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91326
  · apply takeCell
    · decide +kernel
    · exact part91327
  · apply takeCell
    · decide +kernel
    · exact part91328
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91331
  · apply takeCell
    · decide +kernel
    · exact part91332

theorem part252 : scan (.fork 59 deck) 1 7 7 f252 2 63 135 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4788
  · apply takeCell
    · decide +kernel
    · exact part4789
  · apply takeCell
    · decide +kernel
    · exact part4790
  · apply takeCell
    · decide +kernel
    · exact part4791
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4793
  · apply takeCell
    · decide +kernel
    · exact part4794
  · apply takeCell
    · decide +kernel
    · exact part4795
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4797
  · apply takeCell
    · decide +kernel
    · exact part4798
  · apply takeCell
    · decide +kernel
    · exact part4799
  · apply takeCell
    · decide +kernel
    · exact part4800
  · apply takeCell
    · decide +kernel
    · exact part4801
  · apply takeCell
    · decide +kernel
    · exact part4802
  · apply takeCell
    · decide +kernel
    · exact part4803
  · apply takeCell
    · decide +kernel
    · exact part4804
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4806

theorem part4809 : scan (.fork 59 deck) 1 7 6 f4809 3 273 1362 = true := by decide +kernel
theorem part91390 : scan (.fork 59 deck) 1 7 5 f91390 4 373 13630 = true := by decide +kernel
theorem part91392 : scan (.fork 59 deck) 1 7 5 f91392 4 2373 13632 = true := by decide +kernel
theorem part91393 : scan (.fork 59 deck) 1 7 5 f91393 4 3373 13633 = true := by decide +kernel
theorem part91394 : scan (.fork 59 deck) 1 7 5 f91394 4 4373 13634 = true := by decide +kernel
theorem part4810 : scan (.fork 59 deck) 1 7 6 f4810 3 373 1363 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part91390
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91392
  · apply takeCell
    · decide +kernel
    · exact part91393
  · apply takeCell
    · decide +kernel
    · exact part91394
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

theorem part4811 : scan (.fork 59 deck) 1 7 6 f4811 3 473 1364 = true := by decide +kernel
theorem part4813 : scan (.fork 59 deck) 1 7 6 f4813 3 673 1366 = true := by decide +kernel
theorem part4814 : scan (.fork 59 deck) 1 7 6 f4814 3 773 1367 = true := by decide +kernel
theorem part91488 : scan (.fork 59 deck) 1 7 5 f91488 4 3873 13683 = true := by decide +kernel
theorem part91490 : scan (.fork 59 deck) 1 7 5 f91490 4 5873 13685 = true := by decide +kernel
theorem part91492 : scan (.fork 59 deck) 1 7 5 f91492 4 7873 13687 = true := by decide +kernel
theorem part91497 : scan (.fork 59 deck) 1 7 5 f91497 4 12873 13692 = true := by decide +kernel
theorem part4815 : scan (.fork 59 deck) 1 7 6 f4815 3 873 1368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91488
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91490
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91492
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91497
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part91506 : scan (.fork 59 deck) 1 7 5 f91506 4 2973 13692 = true := by decide +kernel
theorem part91509 : scan (.fork 59 deck) 1 7 5 f91509 4 5973 13695 = true := by decide +kernel
theorem part91510 : scan (.fork 59 deck) 1 7 5 f91510 4 6973 13696 = true := by decide +kernel
theorem part91511 : scan (.fork 59 deck) 1 7 5 f91511 4 7973 13697 = true := by decide +kernel
theorem part91512 : scan (.fork 59 deck) 1 7 5 f91512 4 8973 13698 = true := by decide +kernel
theorem part1738752 : scan (.fork 59 deck) 1 7 4 f1738752 5 59973 136995 = true := by decide +kernel
theorem part1738754 : scan (.fork 59 deck) 1 7 4 f1738754 5 79973 136997 = true := by decide +kernel
theorem part1738755 : scan (.fork 59 deck) 1 7 4 f1738755 5 89973 136998 = true := by decide +kernel
theorem part1738756 : scan (.fork 59 deck) 1 7 4 f1738756 5 99973 136999 = true := by decide +kernel
theorem part1738760 : scan (.fork 59 deck) 1 7 4 f1738760 5 139973 137003 = true := by decide +kernel
theorem part91513 : scan (.fork 59 deck) 1 7 5 f91513 4 9973 13699 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1738752
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1738754
  · apply takeCell
    · decide +kernel
    · exact part1738755
  · apply takeCell
    · decide +kernel
    · exact part1738756
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1738760
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part91514 : scan (.fork 59 deck) 1 7 5 f91514 4 10973 13700 = true := by decide +kernel
theorem part91515 : scan (.fork 59 deck) 1 7 5 f91515 4 11973 13701 = true := by decide +kernel
theorem part91516 : scan (.fork 59 deck) 1 7 5 f91516 4 12973 13702 = true := by decide +kernel
theorem part91517 : scan (.fork 59 deck) 1 7 5 f91517 4 13973 13703 = true := by decide +kernel
theorem part91519 : scan (.fork 59 deck) 1 7 5 f91519 4 15973 13705 = true := by decide +kernel
theorem part91520 : scan (.fork 59 deck) 1 7 5 f91520 4 16973 13706 = true := by decide +kernel
theorem part91521 : scan (.fork 59 deck) 1 7 5 f91521 4 17973 13707 = true := by decide +kernel
theorem part91522 : scan (.fork 59 deck) 1 7 5 f91522 4 18973 13708 = true := by decide +kernel
theorem part4816 : scan (.fork 59 deck) 1 7 6 f4816 3 973 1369 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91506
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91509
  · apply takeCell
    · decide +kernel
    · exact part91510
  · apply takeCell
    · decide +kernel
    · exact part91511
  · apply takeCell
    · decide +kernel
    · exact part91512
  · apply takeCell
    · decide +kernel
    · exact part91513
  · apply takeCell
    · decide +kernel
    · exact part91514
  · apply takeCell
    · decide +kernel
    · exact part91515
  · apply takeCell
    · decide +kernel
    · exact part91516
  · apply takeCell
    · decide +kernel
    · exact part91517
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91519
  · apply takeCell
    · decide +kernel
    · exact part91520
  · apply takeCell
    · decide +kernel
    · exact part91521
  · apply takeCell
    · decide +kernel
    · exact part91522

theorem part4819 : scan (.fork 59 deck) 1 7 6 f4819 3 1273 1372 = true := by decide +kernel
theorem part4820 : scan (.fork 59 deck) 1 7 6 f4820 3 1373 1373 = true := by decide +kernel
theorem part4822 : scan (.fork 59 deck) 1 7 6 f4822 3 1573 1375 = true := by decide +kernel
theorem part91660 : scan (.fork 59 deck) 1 7 5 f91660 4 5773 13774 = true := by decide +kernel
theorem part91662 : scan (.fork 59 deck) 1 7 5 f91662 4 7773 13776 = true := by decide +kernel
theorem part91666 : scan (.fork 59 deck) 1 7 5 f91666 4 11773 13780 = true := by decide +kernel
theorem part91668 : scan (.fork 59 deck) 1 7 5 f91668 4 13773 13782 = true := by decide +kernel
theorem part91674 : scan (.fork 59 deck) 1 7 5 f91674 4 19773 13788 = true := by decide +kernel
theorem part4824 : scan (.fork 59 deck) 1 7 6 f4824 3 1773 1377 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91660
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91662
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91666
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91668
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91674

theorem part4825 : scan (.fork 59 deck) 1 7 6 f4825 3 1873 1378 = true := by decide +kernel
theorem part253 : scan (.fork 59 deck) 1 7 7 f253 2 73 136 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4809
  · apply takeCell
    · decide +kernel
    · exact part4810
  · apply takeCell
    · decide +kernel
    · exact part4811
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4813
  · apply takeCell
    · decide +kernel
    · exact part4814
  · apply takeCell
    · decide +kernel
    · exact part4815
  · apply takeCell
    · decide +kernel
    · exact part4816
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4819
  · apply takeCell
    · decide +kernel
    · exact part4820
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4822
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4824
  · apply takeCell
    · decide +kernel
    · exact part4825

theorem part1742186 : scan (.fork 59 deck) 1 7 4 f1742186 5 83 137000 = true := by decide +kernel
theorem part1742187 : scan (.fork 59 deck) 1 7 4 f1742187 5 10083 137001 = true := by decide +kernel
theorem part1742190 : scan (.fork 59 deck) 1 7 4 f1742190 5 40083 137004 = true := by decide +kernel
theorem part1742192 : scan (.fork 59 deck) 1 7 4 f1742192 5 60083 137006 = true := by decide +kernel
theorem part1742194 : scan (.fork 59 deck) 1 7 4 f1742194 5 80083 137008 = true := by decide +kernel
theorem part1742196 : scan (.fork 59 deck) 1 7 4 f1742196 5 100083 137010 = true := by decide +kernel
theorem part1742201 : scan (.fork 59 deck) 1 7 4 f1742201 5 150083 137015 = true := by decide +kernel
theorem part91694 : scan (.fork 59 deck) 1 7 5 f91694 4 83 13700 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1742186
  · apply takeCell
    · decide +kernel
    · exact part1742187
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1742190
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1742192
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1742194
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1742196
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1742201
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part91695 : scan (.fork 59 deck) 1 7 5 f91695 4 1083 13701 = true := by decide +kernel
theorem part91696 : scan (.fork 59 deck) 1 7 5 f91696 4 2083 13702 = true := by decide +kernel
theorem part1742251 : scan (.fork 59 deck) 1 7 4 f1742251 5 83083 137038 = true := by decide +kernel
theorem part1742254 : scan (.fork 59 deck) 1 7 4 f1742254 5 113083 137041 = true := by decide +kernel
theorem part1742255 : scan (.fork 59 deck) 1 7 4 f1742255 5 123083 137042 = true := by decide +kernel
theorem part1742256 : scan (.fork 59 deck) 1 7 4 f1742256 5 133083 137043 = true := by decide +kernel
theorem part91697 : scan (.fork 59 deck) 1 7 5 f91697 4 3083 13703 = true := by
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
    · exact part1742251
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1742254
  · apply takeCell
    · decide +kernel
    · exact part1742255
  · apply takeCell
    · decide +kernel
    · exact part1742256
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part91698 : scan (.fork 59 deck) 1 7 5 f91698 4 4083 13704 = true := by decide +kernel
theorem part91699 : scan (.fork 59 deck) 1 7 5 f91699 4 5083 13705 = true := by decide +kernel
theorem part4826 : scan (.fork 59 deck) 1 7 6 f4826 3 83 1370 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part91694
  · apply takeCell
    · decide +kernel
    · exact part91695
  · apply takeCell
    · decide +kernel
    · exact part91696
  · apply takeCell
    · decide +kernel
    · exact part91697
  · apply takeCell
    · decide +kernel
    · exact part91698
  · apply takeCell
    · decide +kernel
    · exact part91699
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

theorem part4828 : scan (.fork 59 deck) 1 7 6 f4828 3 283 1372 = true := by decide +kernel
theorem part4829 : scan (.fork 59 deck) 1 7 6 f4829 3 383 1373 = true := by decide +kernel
theorem part4830 : scan (.fork 59 deck) 1 7 6 f4830 3 483 1374 = true := by decide +kernel
theorem part4831 : scan (.fork 59 deck) 1 7 6 f4831 3 583 1375 = true := by decide +kernel
theorem part91811 : scan (.fork 59 deck) 1 7 5 f91811 4 3683 13763 = true := by decide +kernel
theorem part91812 : scan (.fork 59 deck) 1 7 5 f91812 4 4683 13764 = true := by decide +kernel
theorem part91813 : scan (.fork 59 deck) 1 7 5 f91813 4 5683 13765 = true := by decide +kernel
theorem part91816 : scan (.fork 59 deck) 1 7 5 f91816 4 8683 13768 = true := by decide +kernel
theorem part91817 : scan (.fork 59 deck) 1 7 5 f91817 4 9683 13769 = true := by decide +kernel
theorem part91818 : scan (.fork 59 deck) 1 7 5 f91818 4 10683 13770 = true := by decide +kernel
theorem part91819 : scan (.fork 59 deck) 1 7 5 f91819 4 11683 13771 = true := by decide +kernel
theorem part4832 : scan (.fork 59 deck) 1 7 6 f4832 3 683 1376 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91811
  · apply takeCell
    · decide +kernel
    · exact part91812
  · apply takeCell
    · decide +kernel
    · exact part91813
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part91816
  · apply takeCell
    · decide +kernel
    · exact part91817
  · apply takeCell
    · decide +kernel
    · exact part91818
  · apply takeCell
    · decide +kernel
    · exact part91819
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4834 : scan (.fork 59 deck) 1 7 6 f4834 3 883 1378 = true := by decide +kernel
theorem part4836 : scan (.fork 59 deck) 1 7 6 f4836 3 1083 1380 = true := by decide +kernel
theorem part4837 : scan (.fork 59 deck) 1 7 6 f4837 3 1183 1381 = true := by decide +kernel
theorem part4838 : scan (.fork 59 deck) 1 7 6 f4838 3 1283 1382 = true := by decide +kernel
theorem part4840 : scan (.fork 59 deck) 1 7 6 f4840 3 1483 1384 = true := by decide +kernel
theorem part4841 : scan (.fork 59 deck) 1 7 6 f4841 3 1583 1385 = true := by decide +kernel
theorem part254 : scan (.fork 59 deck) 1 7 7 f254 2 83 137 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4826
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4828
  · apply takeCell
    · decide +kernel
    · exact part4829
  · apply takeCell
    · decide +kernel
    · exact part4830
  · apply takeCell
    · decide +kernel
    · exact part4831
  · apply takeCell
    · decide +kernel
    · exact part4832
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4834
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4836
  · apply takeCell
    · decide +kernel
    · exact part4837
  · apply takeCell
    · decide +kernel
    · exact part4838
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4840
  · apply takeCell
    · decide +kernel
    · exact part4841
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4860 : scan (.fork 59 deck) 1 7 6 f4860 3 1593 1395 = true := by decide +kernel
theorem part4861 : scan (.fork 59 deck) 1 7 6 f4861 3 1693 1396 = true := by decide +kernel
theorem part4862 : scan (.fork 59 deck) 1 7 6 f4862 3 1793 1397 = true := by decide +kernel
theorem part4863 : scan (.fork 59 deck) 1 7 6 f4863 3 1893 1398 = true := by decide +kernel
theorem part255 : scan (.fork 59 deck) 1 7 7 f255 2 93 138 = true := by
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
    · exact part4860
  · apply takeCell
    · decide +kernel
    · exact part4861
  · apply takeCell
    · decide +kernel
    · exact part4862
  · apply takeCell
    · decide +kernel
    · exact part4863

theorem part4871 : scan (.fork 59 deck) 1 7 6 f4871 3 803 1397 = true := by decide +kernel
theorem part4872 : scan (.fork 59 deck) 1 7 6 f4872 3 903 1398 = true := by decide +kernel
theorem part92596 : scan (.fork 59 deck) 1 7 5 f92596 4 10003 13999 = true := by decide +kernel
theorem part92597 : scan (.fork 59 deck) 1 7 5 f92597 4 11003 14000 = true := by decide +kernel
theorem part92598 : scan (.fork 59 deck) 1 7 5 f92598 4 12003 14001 = true := by decide +kernel
theorem part1759383 : scan (.fork 59 deck) 1 7 4 f1759383 5 33003 140022 = true := by decide +kernel
theorem part1759391 : scan (.fork 59 deck) 1 7 4 f1759391 5 113003 140030 = true := by decide +kernel
theorem part1759392 : scan (.fork 59 deck) 1 7 4 f1759392 5 123003 140031 = true := by decide +kernel
theorem part1759393 : scan (.fork 59 deck) 1 7 4 f1759393 5 133003 140032 = true := by decide +kernel
theorem part1759394 : scan (.fork 59 deck) 1 7 4 f1759394 5 143003 140033 = true := by decide +kernel
theorem part1759396 : scan (.fork 59 deck) 1 7 4 f1759396 5 163003 140035 = true := by decide +kernel
theorem part92599 : scan (.fork 59 deck) 1 7 5 f92599 4 13003 14002 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759383
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759391
  · apply takeCell
    · decide +kernel
    · exact part1759392
  · apply takeCell
    · decide +kernel
    · exact part1759393
  · apply takeCell
    · decide +kernel
    · exact part1759394
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759396
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1759400 : scan (.fork 59 deck) 1 7 4 f1759400 5 14003 140030 = true := by decide +kernel
theorem part1759402 : scan (.fork 59 deck) 1 7 4 f1759402 5 34003 140032 = true := by decide +kernel
theorem part1759404 : scan (.fork 59 deck) 1 7 4 f1759404 5 54003 140034 = true := by decide +kernel
theorem part1759409 : scan (.fork 59 deck) 1 7 4 f1759409 5 104003 140039 = true := by decide +kernel
theorem part1759412 : scan (.fork 59 deck) 1 7 4 f1759412 5 134003 140042 = true := by decide +kernel
theorem part1759417 : scan (.fork 59 deck) 1 7 4 f1759417 5 184003 140047 = true := by decide +kernel
theorem part92600 : scan (.fork 59 deck) 1 7 5 f92600 4 14003 14003 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1759400
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759402
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759404
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759409
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759412
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759417
  · decide +kernel

theorem part92601 : scan (.fork 59 deck) 1 7 5 f92601 4 15003 14004 = true := by decide +kernel
theorem part92602 : scan (.fork 59 deck) 1 7 5 f92602 4 16003 14005 = true := by decide +kernel
theorem part92603 : scan (.fork 59 deck) 1 7 5 f92603 4 17003 14006 = true := by decide +kernel
theorem part92604 : scan (.fork 59 deck) 1 7 5 f92604 4 18003 14007 = true := by decide +kernel
theorem part92605 : scan (.fork 59 deck) 1 7 5 f92605 4 19003 14008 = true := by decide +kernel
theorem part4873 : scan (.fork 59 deck) 1 7 6 f4873 3 1003 1399 = true := by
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
    · exact part92596
  · apply takeCell
    · decide +kernel
    · exact part92597
  · apply takeCell
    · decide +kernel
    · exact part92598
  · apply takeCell
    · decide +kernel
    · exact part92599
  · apply takeCell
    · decide +kernel
    · exact part92600
  · apply takeCell
    · decide +kernel
    · exact part92601
  · apply takeCell
    · decide +kernel
    · exact part92602
  · apply takeCell
    · decide +kernel
    · exact part92603
  · apply takeCell
    · decide +kernel
    · exact part92604
  · apply takeCell
    · decide +kernel
    · exact part92605

theorem part92607 : scan (.fork 59 deck) 1 7 5 f92607 4 2103 14001 = true := by decide +kernel
theorem part92608 : scan (.fork 59 deck) 1 7 5 f92608 4 3103 14002 = true := by decide +kernel
theorem part92609 : scan (.fork 59 deck) 1 7 5 f92609 4 4103 14003 = true := by decide +kernel
theorem part92610 : scan (.fork 59 deck) 1 7 5 f92610 4 5103 14004 = true := by decide +kernel
theorem part92611 : scan (.fork 59 deck) 1 7 5 f92611 4 6103 14005 = true := by decide +kernel
theorem part92612 : scan (.fork 59 deck) 1 7 5 f92612 4 7103 14006 = true := by decide +kernel
theorem part92613 : scan (.fork 59 deck) 1 7 5 f92613 4 8103 14007 = true := by decide +kernel
theorem part92614 : scan (.fork 59 deck) 1 7 5 f92614 4 9103 14008 = true := by decide +kernel
theorem part92615 : scan (.fork 59 deck) 1 7 5 f92615 4 10103 14009 = true := by decide +kernel
theorem part1759704 : scan (.fork 59 deck) 1 7 4 f1759704 5 11103 140100 = true := by decide +kernel
theorem part1759705 : scan (.fork 59 deck) 1 7 4 f1759705 5 21103 140101 = true := by decide +kernel
theorem part1759706 : scan (.fork 59 deck) 1 7 4 f1759706 5 31103 140102 = true := by decide +kernel
theorem part1759707 : scan (.fork 59 deck) 1 7 4 f1759707 5 41103 140103 = true := by decide +kernel
theorem part1759710 : scan (.fork 59 deck) 1 7 4 f1759710 5 71103 140106 = true := by decide +kernel
theorem part1759712 : scan (.fork 59 deck) 1 7 4 f1759712 5 91103 140108 = true := by decide +kernel
theorem part1759713 : scan (.fork 59 deck) 1 7 4 f1759713 5 101103 140109 = true := by decide +kernel
theorem part1759714 : scan (.fork 59 deck) 1 7 4 f1759714 5 111103 140110 = true := by decide +kernel
theorem part1759715 : scan (.fork 59 deck) 1 7 4 f1759715 5 121103 140111 = true := by decide +kernel
theorem part1759716 : scan (.fork 59 deck) 1 7 4 f1759716 5 131103 140112 = true := by decide +kernel
theorem part1759720 : scan (.fork 59 deck) 1 7 4 f1759720 5 171103 140116 = true := by decide +kernel
theorem part92616 : scan (.fork 59 deck) 1 7 5 f92616 4 11103 14010 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1759704
  · apply takeCell
    · decide +kernel
    · exact part1759705
  · apply takeCell
    · decide +kernel
    · exact part1759706
  · apply takeCell
    · decide +kernel
    · exact part1759707
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759710
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759712
  · apply takeCell
    · decide +kernel
    · exact part1759713
  · apply takeCell
    · decide +kernel
    · exact part1759714
  · apply takeCell
    · decide +kernel
    · exact part1759715
  · apply takeCell
    · decide +kernel
    · exact part1759716
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1759720
  · decide +kernel
  · decide +kernel

theorem part92618 : scan (.fork 59 deck) 1 7 5 f92618 4 13103 14012 = true := by decide +kernel
theorem part4874 : scan (.fork 59 deck) 1 7 6 f4874 3 1103 1400 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92607
  · apply takeCell
    · decide +kernel
    · exact part92608
  · apply takeCell
    · decide +kernel
    · exact part92609
  · apply takeCell
    · decide +kernel
    · exact part92610
  · apply takeCell
    · decide +kernel
    · exact part92611
  · apply takeCell
    · decide +kernel
    · exact part92612
  · apply takeCell
    · decide +kernel
    · exact part92613
  · apply takeCell
    · decide +kernel
    · exact part92614
  · apply takeCell
    · decide +kernel
    · exact part92615
  · apply takeCell
    · decide +kernel
    · exact part92616
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92618
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part92627 : scan (.fork 59 deck) 1 7 5 f92627 4 3203 14012 = true := by decide +kernel
theorem part92636 : scan (.fork 59 deck) 1 7 5 f92636 4 12203 14021 = true := by decide +kernel
theorem part92639 : scan (.fork 59 deck) 1 7 5 f92639 4 15203 14024 = true := by decide +kernel
theorem part92640 : scan (.fork 59 deck) 1 7 5 f92640 4 16203 14025 = true := by decide +kernel
theorem part4875 : scan (.fork 59 deck) 1 7 6 f4875 3 1203 1401 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92627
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
    · exact part92636
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92639
  · apply takeCell
    · decide +kernel
    · exact part92640
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part92672 : scan (.fork 59 deck) 1 7 5 f92672 4 10403 14039 = true := by decide +kernel
theorem part92679 : scan (.fork 59 deck) 1 7 5 f92679 4 17403 14046 = true := by decide +kernel
theorem part92680 : scan (.fork 59 deck) 1 7 5 f92680 4 18403 14047 = true := by decide +kernel
theorem part92681 : scan (.fork 59 deck) 1 7 5 f92681 4 19403 14048 = true := by decide +kernel
theorem part4877 : scan (.fork 59 deck) 1 7 6 f4877 3 1403 1403 = true := by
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
    · exact part92672
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92679
  · apply takeCell
    · decide +kernel
    · exact part92680
  · apply takeCell
    · decide +kernel
    · exact part92681

theorem part92683 : scan (.fork 59 deck) 1 7 5 f92683 4 2503 14041 = true := by decide +kernel
theorem part92684 : scan (.fork 59 deck) 1 7 5 f92684 4 3503 14042 = true := by decide +kernel
theorem part92685 : scan (.fork 59 deck) 1 7 5 f92685 4 4503 14043 = true := by decide +kernel
theorem part92686 : scan (.fork 59 deck) 1 7 5 f92686 4 5503 14044 = true := by decide +kernel
theorem part92687 : scan (.fork 59 deck) 1 7 5 f92687 4 6503 14045 = true := by decide +kernel
theorem part92688 : scan (.fork 59 deck) 1 7 5 f92688 4 7503 14046 = true := by decide +kernel
theorem part92689 : scan (.fork 59 deck) 1 7 5 f92689 4 8503 14047 = true := by decide +kernel
theorem part92690 : scan (.fork 59 deck) 1 7 5 f92690 4 9503 14048 = true := by decide +kernel
theorem part92691 : scan (.fork 59 deck) 1 7 5 f92691 4 10503 14049 = true := by decide +kernel
theorem part92692 : scan (.fork 59 deck) 1 7 5 f92692 4 11503 14050 = true := by decide +kernel
theorem part92695 : scan (.fork 59 deck) 1 7 5 f92695 4 14503 14053 = true := by decide +kernel
theorem part92696 : scan (.fork 59 deck) 1 7 5 f92696 4 15503 14054 = true := by decide +kernel
theorem part4878 : scan (.fork 59 deck) 1 7 6 f4878 3 1503 1404 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92683
  · apply takeCell
    · decide +kernel
    · exact part92684
  · apply takeCell
    · decide +kernel
    · exact part92685
  · apply takeCell
    · decide +kernel
    · exact part92686
  · apply takeCell
    · decide +kernel
    · exact part92687
  · apply takeCell
    · decide +kernel
    · exact part92688
  · apply takeCell
    · decide +kernel
    · exact part92689
  · apply takeCell
    · decide +kernel
    · exact part92690
  · apply takeCell
    · decide +kernel
    · exact part92691
  · apply takeCell
    · decide +kernel
    · exact part92692
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92695
  · apply takeCell
    · decide +kernel
    · exact part92696
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4879 : scan (.fork 59 deck) 1 7 6 f4879 3 1603 1405 = true := by decide +kernel
theorem part92721 : scan (.fork 59 deck) 1 7 5 f92721 4 2703 14061 = true := by decide +kernel
theorem part92722 : scan (.fork 59 deck) 1 7 5 f92722 4 3703 14062 = true := by decide +kernel
theorem part92727 : scan (.fork 59 deck) 1 7 5 f92727 4 8703 14067 = true := by decide +kernel
theorem part92728 : scan (.fork 59 deck) 1 7 5 f92728 4 9703 14068 = true := by decide +kernel
theorem part92729 : scan (.fork 59 deck) 1 7 5 f92729 4 10703 14069 = true := by decide +kernel
theorem part92730 : scan (.fork 59 deck) 1 7 5 f92730 4 11703 14070 = true := by decide +kernel
theorem part92731 : scan (.fork 59 deck) 1 7 5 f92731 4 12703 14071 = true := by decide +kernel
theorem part92736 : scan (.fork 59 deck) 1 7 5 f92736 4 17703 14076 = true := by decide +kernel
theorem part92738 : scan (.fork 59 deck) 1 7 5 f92738 4 19703 14078 = true := by decide +kernel
theorem part4880 : scan (.fork 59 deck) 1 7 6 f4880 3 1703 1406 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92721
  · apply takeCell
    · decide +kernel
    · exact part92722
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92727
  · apply takeCell
    · decide +kernel
    · exact part92728
  · apply takeCell
    · decide +kernel
    · exact part92729
  · apply takeCell
    · decide +kernel
    · exact part92730
  · apply takeCell
    · decide +kernel
    · exact part92731
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92736
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92738

theorem part92740 : scan (.fork 59 deck) 1 7 5 f92740 4 2803 14071 = true := by decide +kernel
theorem part92742 : scan (.fork 59 deck) 1 7 5 f92742 4 4803 14073 = true := by decide +kernel
theorem part92744 : scan (.fork 59 deck) 1 7 5 f92744 4 6803 14075 = true := by decide +kernel
theorem part92746 : scan (.fork 59 deck) 1 7 5 f92746 4 8803 14077 = true := by decide +kernel
theorem part92747 : scan (.fork 59 deck) 1 7 5 f92747 4 9803 14078 = true := by decide +kernel
theorem part1762217 : scan (.fork 59 deck) 1 7 4 f1762217 5 60803 140795 = true := by decide +kernel
theorem part1762221 : scan (.fork 59 deck) 1 7 4 f1762221 5 100803 140799 = true := by decide +kernel
theorem part1762222 : scan (.fork 59 deck) 1 7 4 f1762222 5 110803 140800 = true := by decide +kernel
theorem part1762223 : scan (.fork 59 deck) 1 7 4 f1762223 5 120803 140801 = true := by decide +kernel
theorem part1762224 : scan (.fork 59 deck) 1 7 4 f1762224 5 130803 140802 = true := by decide +kernel
theorem part1762225 : scan (.fork 59 deck) 1 7 4 f1762225 5 140803 140803 = true := by decide +kernel
theorem part1762227 : scan (.fork 59 deck) 1 7 4 f1762227 5 160803 140805 = true := by decide +kernel
theorem part1762228 : scan (.fork 59 deck) 1 7 4 f1762228 5 170803 140806 = true := by decide +kernel
theorem part1762230 : scan (.fork 59 deck) 1 7 4 f1762230 5 190803 140808 = true := by decide +kernel
theorem part92748 : scan (.fork 59 deck) 1 7 5 f92748 4 10803 14079 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1762217
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1762221
  · apply takeCell
    · decide +kernel
    · exact part1762222
  · apply takeCell
    · decide +kernel
    · exact part1762223
  · apply takeCell
    · decide +kernel
    · exact part1762224
  · apply takeCell
    · decide +kernel
    · exact part1762225
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1762227
  · apply takeCell
    · decide +kernel
    · exact part1762228
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1762230

theorem part92749 : scan (.fork 59 deck) 1 7 5 f92749 4 11803 14080 = true := by decide +kernel
theorem part92755 : scan (.fork 59 deck) 1 7 5 f92755 4 17803 14086 = true := by decide +kernel
theorem part92756 : scan (.fork 59 deck) 1 7 5 f92756 4 18803 14087 = true := by decide +kernel
theorem part92757 : scan (.fork 59 deck) 1 7 5 f92757 4 19803 14088 = true := by decide +kernel
theorem part4881 : scan (.fork 59 deck) 1 7 6 f4881 3 1803 1407 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92740
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92742
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92744
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92746
  · apply takeCell
    · decide +kernel
    · exact part92747
  · apply takeCell
    · decide +kernel
    · exact part92748
  · apply takeCell
    · decide +kernel
    · exact part92749
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92755
  · apply takeCell
    · decide +kernel
    · exact part92756
  · apply takeCell
    · decide +kernel
    · exact part92757

theorem part92763 : scan (.fork 59 deck) 1 7 5 f92763 4 6903 14085 = true := by decide +kernel
theorem part92767 : scan (.fork 59 deck) 1 7 5 f92767 4 10903 14089 = true := by decide +kernel
theorem part92772 : scan (.fork 59 deck) 1 7 5 f92772 4 15903 14094 = true := by decide +kernel
theorem part4882 : scan (.fork 59 deck) 1 7 6 f4882 3 1903 1408 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92763
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92767
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92772
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part256 : scan (.fork 59 deck) 1 7 7 f256 2 103 139 = true := by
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
    · exact part4871
  · apply takeCell
    · decide +kernel
    · exact part4872
  · apply takeCell
    · decide +kernel
    · exact part4873
  · apply takeCell
    · decide +kernel
    · exact part4874
  · apply takeCell
    · decide +kernel
    · exact part4875
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4877
  · apply takeCell
    · decide +kernel
    · exact part4878
  · apply takeCell
    · decide +kernel
    · exact part4879
  · apply takeCell
    · decide +kernel
    · exact part4880
  · apply takeCell
    · decide +kernel
    · exact part4881
  · apply takeCell
    · decide +kernel
    · exact part4882

theorem part4885 : scan (.fork 59 deck) 1 7 6 f4885 3 313 1402 = true := by decide +kernel
theorem part4886 : scan (.fork 59 deck) 1 7 6 f4886 3 413 1403 = true := by decide +kernel
theorem part4887 : scan (.fork 59 deck) 1 7 6 f4887 3 513 1404 = true := by decide +kernel
theorem part4889 : scan (.fork 59 deck) 1 7 6 f4889 3 713 1406 = true := by decide +kernel
theorem part4890 : scan (.fork 59 deck) 1 7 6 f4890 3 813 1407 = true := by decide +kernel
theorem part4891 : scan (.fork 59 deck) 1 7 6 f4891 3 913 1408 = true := by decide +kernel
theorem part92957 : scan (.fork 59 deck) 1 7 5 f92957 4 10013 14099 = true := by decide +kernel
theorem part92964 : scan (.fork 59 deck) 1 7 5 f92964 4 17013 14106 = true := by decide +kernel
theorem part4892 : scan (.fork 59 deck) 1 7 6 f4892 3 1013 1409 = true := by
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
    · exact part92957
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92964
  · decide +kernel
  · decide +kernel

theorem part4893 : scan (.fork 59 deck) 1 7 6 f4893 3 1113 1410 = true := by decide +kernel
theorem part4894 : scan (.fork 59 deck) 1 7 6 f4894 3 1213 1411 = true := by decide +kernel
theorem part4895 : scan (.fork 59 deck) 1 7 6 f4895 3 1313 1412 = true := by decide +kernel
theorem part257 : scan (.fork 59 deck) 1 7 7 f257 2 113 140 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4885
  · apply takeCell
    · decide +kernel
    · exact part4886
  · apply takeCell
    · decide +kernel
    · exact part4887
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4889
  · apply takeCell
    · decide +kernel
    · exact part4890
  · apply takeCell
    · decide +kernel
    · exact part4891
  · apply takeCell
    · decide +kernel
    · exact part4892
  · apply takeCell
    · decide +kernel
    · exact part4893
  · apply takeCell
    · decide +kernel
    · exact part4894
  · apply takeCell
    · decide +kernel
    · exact part4895
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part258 : scan (.fork 59 deck) 1 7 7 f258 2 123 141 = true := by decide +kernel
theorem part4945 : scan (.fork 59 deck) 1 7 6 f4945 3 643 1435 = true := by decide +kernel
theorem part4946 : scan (.fork 59 deck) 1 7 6 f4946 3 743 1436 = true := by decide +kernel
theorem part94040 : scan (.fork 59 deck) 1 7 5 f94040 4 10043 14399 = true := by decide +kernel
theorem part94041 : scan (.fork 59 deck) 1 7 5 f94041 4 11043 14400 = true := by decide +kernel
theorem part94044 : scan (.fork 59 deck) 1 7 5 f94044 4 14043 14403 = true := by decide +kernel
theorem part94045 : scan (.fork 59 deck) 1 7 5 f94045 4 15043 14404 = true := by decide +kernel
theorem part94049 : scan (.fork 59 deck) 1 7 5 f94049 4 19043 14408 = true := by decide +kernel
theorem part4949 : scan (.fork 59 deck) 1 7 6 f4949 3 1043 1439 = true := by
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
    · exact part94040
  · apply takeCell
    · decide +kernel
    · exact part94041
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94044
  · apply takeCell
    · decide +kernel
    · exact part94045
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94049

theorem part4950 : scan (.fork 59 deck) 1 7 6 f4950 3 1143 1440 = true := by decide +kernel
theorem part4951 : scan (.fork 59 deck) 1 7 6 f4951 3 1243 1441 = true := by decide +kernel
theorem part4954 : scan (.fork 59 deck) 1 7 6 f4954 3 1543 1444 = true := by decide +kernel
theorem part4957 : scan (.fork 59 deck) 1 7 6 f4957 3 1843 1447 = true := by decide +kernel
theorem part4958 : scan (.fork 59 deck) 1 7 6 f4958 3 1943 1448 = true := by decide +kernel
theorem part260 : scan (.fork 59 deck) 1 7 7 f260 2 143 143 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4945
  · apply takeCell
    · decide +kernel
    · exact part4946
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4949
  · apply takeCell
    · decide +kernel
    · exact part4950
  · apply takeCell
    · decide +kernel
    · exact part4951
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4954
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4957
  · apply takeCell
    · decide +kernel
    · exact part4958

theorem part4962 : scan (.fork 59 deck) 1 7 6 f4962 3 453 1443 = true := by decide +kernel
theorem part4965 : scan (.fork 59 deck) 1 7 6 f4965 3 753 1446 = true := by decide +kernel
theorem part4966 : scan (.fork 59 deck) 1 7 6 f4966 3 853 1447 = true := by decide +kernel
theorem part4967 : scan (.fork 59 deck) 1 7 6 f4967 3 953 1448 = true := by decide +kernel
theorem part94441 : scan (.fork 59 deck) 1 7 5 f94441 4 12253 14521 = true := by decide +kernel
theorem part1794398 : scan (.fork 59 deck) 1 7 4 f1794398 5 13253 145220 = true := by decide +kernel
theorem part1794401 : scan (.fork 59 deck) 1 7 4 f1794401 5 43253 145223 = true := by decide +kernel
theorem part1794402 : scan (.fork 59 deck) 1 7 4 f1794402 5 53253 145224 = true := by decide +kernel
theorem part1794405 : scan (.fork 59 deck) 1 7 4 f1794405 5 83253 145227 = true := by decide +kernel
theorem part1794406 : scan (.fork 59 deck) 1 7 4 f1794406 5 93253 145228 = true := by decide +kernel
theorem part1794407 : scan (.fork 59 deck) 1 7 4 f1794407 5 103253 145229 = true := by decide +kernel
theorem part94442 : scan (.fork 59 deck) 1 7 5 f94442 4 13253 14522 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1794398
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1794401
  · apply takeCell
    · decide +kernel
    · exact part1794402
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1794405
  · apply takeCell
    · decide +kernel
    · exact part1794406
  · apply takeCell
    · decide +kernel
    · exact part1794407
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4970 : scan (.fork 59 deck) 1 7 6 f4970 3 1253 1451 = true := by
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
    · exact part94441
  · apply takeCell
    · decide +kernel
    · exact part94442
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4971 : scan (.fork 59 deck) 1 7 6 f4971 3 1353 1452 = true := by decide +kernel
theorem part4973 : scan (.fork 59 deck) 1 7 6 f4973 3 1553 1454 = true := by decide +kernel
theorem part94509 : scan (.fork 59 deck) 1 7 5 f94509 4 4653 14553 = true := by decide +kernel
theorem part94510 : scan (.fork 59 deck) 1 7 5 f94510 4 5653 14554 = true := by decide +kernel
theorem part94518 : scan (.fork 59 deck) 1 7 5 f94518 4 13653 14562 = true := by decide +kernel
theorem part94521 : scan (.fork 59 deck) 1 7 5 f94521 4 16653 14565 = true := by decide +kernel
theorem part4974 : scan (.fork 59 deck) 1 7 6 f4974 3 1653 1455 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94509
  · apply takeCell
    · decide +kernel
    · exact part94510
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94518
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94521
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part94526 : scan (.fork 59 deck) 1 7 5 f94526 4 2753 14561 = true := by decide +kernel
theorem part94528 : scan (.fork 59 deck) 1 7 5 f94528 4 4753 14563 = true := by decide +kernel
theorem part94529 : scan (.fork 59 deck) 1 7 5 f94529 4 5753 14564 = true := by decide +kernel
theorem part94530 : scan (.fork 59 deck) 1 7 5 f94530 4 6753 14565 = true := by decide +kernel
theorem part94538 : scan (.fork 59 deck) 1 7 5 f94538 4 14753 14573 = true := by decide +kernel
theorem part4975 : scan (.fork 59 deck) 1 7 6 f4975 3 1753 1456 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94528
  · apply takeCell
    · decide +kernel
    · exact part94529
  · apply takeCell
    · decide +kernel
    · exact part94530
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94538
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part261 : scan (.fork 59 deck) 1 7 7 f261 2 153 144 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4962
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4965
  · apply takeCell
    · decide +kernel
    · exact part4966
  · apply takeCell
    · decide +kernel
    · exact part4967
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4970
  · apply takeCell
    · decide +kernel
    · exact part4971
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4973
  · apply takeCell
    · decide +kernel
    · exact part4974
  · apply takeCell
    · decide +kernel
    · exact part4975
  · decide +kernel
  · decide +kernel

theorem part1797230 : scan (.fork 59 deck) 1 7 4 f1797230 5 19163 145091 = true := by decide +kernel
theorem part1797237 : scan (.fork 59 deck) 1 7 4 f1797237 5 89163 145098 = true := by decide +kernel
theorem part1797238 : scan (.fork 59 deck) 1 7 4 f1797238 5 99163 145099 = true := by decide +kernel
theorem part1797246 : scan (.fork 59 deck) 1 7 4 f1797246 5 179163 145107 = true := by decide +kernel
theorem part1797247 : scan (.fork 59 deck) 1 7 4 f1797247 5 189163 145108 = true := by decide +kernel
theorem part94591 : scan (.fork 59 deck) 1 7 5 f94591 4 9163 14509 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1797230
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1797237
  · apply takeCell
    · decide +kernel
    · exact part1797238
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1797246
  · apply takeCell
    · decide +kernel
    · exact part1797247

theorem part94600 : scan (.fork 59 deck) 1 7 5 f94600 4 18163 14518 = true := by decide +kernel
theorem part4978 : scan (.fork 59 deck) 1 7 6 f4978 3 163 1450 = true := by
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
    · exact part94591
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
    · exact part94600

theorem part4979 : scan (.fork 59 deck) 1 7 6 f4979 3 263 1451 = true := by decide +kernel
theorem part4980 : scan (.fork 59 deck) 1 7 6 f4980 3 363 1452 = true := by decide +kernel
theorem part262 : scan (.fork 59 deck) 1 7 7 f262 2 163 145 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4978
  · apply takeCell
    · decide +kernel
    · exact part4979
  · apply takeCell
    · decide +kernel
    · exact part4980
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

theorem part94983 : scan (.fork 59 deck) 1 7 5 f94983 4 2373 14622 = true := by decide +kernel
theorem part94989 : scan (.fork 59 deck) 1 7 5 f94989 4 8373 14628 = true := by decide +kernel
theorem part94990 : scan (.fork 59 deck) 1 7 5 f94990 4 9373 14629 = true := by decide +kernel
theorem part94993 : scan (.fork 59 deck) 1 7 5 f94993 4 12373 14632 = true := by decide +kernel
theorem part94997 : scan (.fork 59 deck) 1 7 5 f94997 4 16373 14636 = true := by decide +kernel
theorem part94998 : scan (.fork 59 deck) 1 7 5 f94998 4 17373 14637 = true := by decide +kernel
theorem part4999 : scan (.fork 59 deck) 1 7 6 f4999 3 373 1462 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94983
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94989
  · apply takeCell
    · decide +kernel
    · exact part94990
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94993
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part94997
  · apply takeCell
    · decide +kernel
    · exact part94998
  · decide +kernel

theorem part95005 : scan (.fork 59 deck) 1 7 5 f95005 4 5473 14635 = true := by decide +kernel
theorem part95006 : scan (.fork 59 deck) 1 7 5 f95006 4 6473 14636 = true := by decide +kernel
theorem part95007 : scan (.fork 59 deck) 1 7 5 f95007 4 7473 14637 = true := by decide +kernel
theorem part95008 : scan (.fork 59 deck) 1 7 5 f95008 4 8473 14638 = true := by decide +kernel
theorem part95009 : scan (.fork 59 deck) 1 7 5 f95009 4 9473 14639 = true := by decide +kernel
theorem part95014 : scan (.fork 59 deck) 1 7 5 f95014 4 14473 14644 = true := by decide +kernel
theorem part95015 : scan (.fork 59 deck) 1 7 5 f95015 4 15473 14645 = true := by decide +kernel
theorem part95018 : scan (.fork 59 deck) 1 7 5 f95018 4 18473 14648 = true := by decide +kernel
theorem part5000 : scan (.fork 59 deck) 1 7 6 f5000 3 473 1463 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95005
  · apply takeCell
    · decide +kernel
    · exact part95006
  · apply takeCell
    · decide +kernel
    · exact part95007
  · apply takeCell
    · decide +kernel
    · exact part95008
  · apply takeCell
    · decide +kernel
    · exact part95009
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95014
  · apply takeCell
    · decide +kernel
    · exact part95015
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95018

theorem part5001 : scan (.fork 59 deck) 1 7 6 f5001 3 573 1464 = true := by decide +kernel
theorem part5002 : scan (.fork 59 deck) 1 7 6 f5002 3 673 1465 = true := by decide +kernel
theorem part5006 : scan (.fork 59 deck) 1 7 6 f5006 3 1073 1469 = true := by decide +kernel
theorem part5007 : scan (.fork 59 deck) 1 7 6 f5007 3 1173 1470 = true := by decide +kernel
theorem part5008 : scan (.fork 59 deck) 1 7 6 f5008 3 1273 1471 = true := by decide +kernel
theorem part5009 : scan (.fork 59 deck) 1 7 6 f5009 3 1373 1472 = true := by decide +kernel
theorem part95190 : scan (.fork 59 deck) 1 7 5 f95190 4 1473 14730 = true := by decide +kernel
theorem part95192 : scan (.fork 59 deck) 1 7 5 f95192 4 3473 14732 = true := by decide +kernel
theorem part95198 : scan (.fork 59 deck) 1 7 5 f95198 4 9473 14738 = true := by decide +kernel
theorem part95199 : scan (.fork 59 deck) 1 7 5 f95199 4 10473 14739 = true := by decide +kernel
theorem part95206 : scan (.fork 59 deck) 1 7 5 f95206 4 17473 14746 = true := by decide +kernel
theorem part95207 : scan (.fork 59 deck) 1 7 5 f95207 4 18473 14747 = true := by decide +kernel
theorem part95208 : scan (.fork 59 deck) 1 7 5 f95208 4 19473 14748 = true := by decide +kernel
theorem part5010 : scan (.fork 59 deck) 1 7 6 f5010 3 1473 1473 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part95190
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95192
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95198
  · apply takeCell
    · decide +kernel
    · exact part95199
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95206
  · apply takeCell
    · decide +kernel
    · exact part95207
  · apply takeCell
    · decide +kernel
    · exact part95208

theorem part263 : scan (.fork 59 deck) 1 7 7 f263 2 173 146 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4999
  · apply takeCell
    · decide +kernel
    · exact part5000
  · apply takeCell
    · decide +kernel
    · exact part5001
  · apply takeCell
    · decide +kernel
    · exact part5002
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5006
  · apply takeCell
    · decide +kernel
    · exact part5007
  · apply takeCell
    · decide +kernel
    · exact part5008
  · apply takeCell
    · decide +kernel
    · exact part5009
  · apply takeCell
    · decide +kernel
    · exact part5010
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5016 : scan (.fork 59 deck) 1 7 6 f5016 3 183 1470 = true := by decide +kernel
theorem part95325 : scan (.fork 59 deck) 1 7 5 f95325 4 2283 14712 = true := by decide +kernel
theorem part95332 : scan (.fork 59 deck) 1 7 5 f95332 4 9283 14719 = true := by decide +kernel
theorem part95340 : scan (.fork 59 deck) 1 7 5 f95340 4 17283 14727 = true := by decide +kernel
theorem part95341 : scan (.fork 59 deck) 1 7 5 f95341 4 18283 14728 = true := by decide +kernel
theorem part5017 : scan (.fork 59 deck) 1 7 6 f5017 3 283 1471 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95325
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95332
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95340
  · apply takeCell
    · decide +kernel
    · exact part95341

theorem part5018 : scan (.fork 59 deck) 1 7 6 f5018 3 383 1472 = true := by decide +kernel
theorem part95362 : scan (.fork 59 deck) 1 7 5 f95362 4 1483 14731 = true := by decide +kernel
theorem part95367 : scan (.fork 59 deck) 1 7 5 f95367 4 6483 14736 = true := by decide +kernel
theorem part95370 : scan (.fork 59 deck) 1 7 5 f95370 4 9483 14739 = true := by decide +kernel
theorem part95379 : scan (.fork 59 deck) 1 7 5 f95379 4 18483 14748 = true := by decide +kernel
theorem part5019 : scan (.fork 59 deck) 1 7 6 f5019 3 483 1473 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95362
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95367
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95370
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
    · exact part95379

theorem part95380 : scan (.fork 59 deck) 1 7 5 f95380 4 583 14740 = true := by decide +kernel
theorem part95383 : scan (.fork 59 deck) 1 7 5 f95383 4 3583 14743 = true := by decide +kernel
theorem part95387 : scan (.fork 59 deck) 1 7 5 f95387 4 7583 14747 = true := by decide +kernel
theorem part95388 : scan (.fork 59 deck) 1 7 5 f95388 4 8583 14748 = true := by decide +kernel
theorem part95395 : scan (.fork 59 deck) 1 7 5 f95395 4 15583 14755 = true := by decide +kernel
theorem part95396 : scan (.fork 59 deck) 1 7 5 f95396 4 16583 14756 = true := by decide +kernel
theorem part5020 : scan (.fork 59 deck) 1 7 6 f5020 3 583 1474 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part95380
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95383
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95387
  · apply takeCell
    · decide +kernel
    · exact part95388
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95395
  · apply takeCell
    · decide +kernel
    · exact part95396
  · decide +kernel
  · decide +kernel

theorem part95405 : scan (.fork 59 deck) 1 7 5 f95405 4 6683 14756 = true := by decide +kernel
theorem part95408 : scan (.fork 59 deck) 1 7 5 f95408 4 9683 14759 = true := by decide +kernel
theorem part95417 : scan (.fork 59 deck) 1 7 5 f95417 4 18683 14768 = true := by decide +kernel
theorem part5021 : scan (.fork 59 deck) 1 7 6 f5021 3 683 1475 = true := by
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
    · exact part95405
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95408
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
    · exact part95417

theorem part5022 : scan (.fork 59 deck) 1 7 6 f5022 3 783 1476 = true := by decide +kernel
theorem part5023 : scan (.fork 59 deck) 1 7 6 f5023 3 883 1477 = true := by decide +kernel
theorem part5024 : scan (.fork 59 deck) 1 7 6 f5024 3 983 1478 = true := by decide +kernel
theorem part95476 : scan (.fork 59 deck) 1 7 5 f95476 4 2083 14791 = true := by decide +kernel
theorem part95477 : scan (.fork 59 deck) 1 7 5 f95477 4 3083 14792 = true := by decide +kernel
theorem part95480 : scan (.fork 59 deck) 1 7 5 f95480 4 6083 14795 = true := by decide +kernel
theorem part95483 : scan (.fork 59 deck) 1 7 5 f95483 4 9083 14798 = true := by decide +kernel
theorem part95484 : scan (.fork 59 deck) 1 7 5 f95484 4 10083 14799 = true := by decide +kernel
theorem part95485 : scan (.fork 59 deck) 1 7 5 f95485 4 11083 14800 = true := by decide +kernel
theorem part95486 : scan (.fork 59 deck) 1 7 5 f95486 4 12083 14801 = true := by decide +kernel
theorem part95488 : scan (.fork 59 deck) 1 7 5 f95488 4 14083 14803 = true := by decide +kernel
theorem part95489 : scan (.fork 59 deck) 1 7 5 f95489 4 15083 14804 = true := by decide +kernel
theorem part95490 : scan (.fork 59 deck) 1 7 5 f95490 4 16083 14805 = true := by decide +kernel
theorem part95491 : scan (.fork 59 deck) 1 7 5 f95491 4 17083 14806 = true := by decide +kernel
theorem part95492 : scan (.fork 59 deck) 1 7 5 f95492 4 18083 14807 = true := by decide +kernel
theorem part95493 : scan (.fork 59 deck) 1 7 5 f95493 4 19083 14808 = true := by decide +kernel
theorem part5025 : scan (.fork 59 deck) 1 7 6 f5025 3 1083 1479 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95476
  · apply takeCell
    · decide +kernel
    · exact part95477
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95480
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95483
  · apply takeCell
    · decide +kernel
    · exact part95484
  · apply takeCell
    · decide +kernel
    · exact part95485
  · apply takeCell
    · decide +kernel
    · exact part95486
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95488
  · apply takeCell
    · decide +kernel
    · exact part95489
  · apply takeCell
    · decide +kernel
    · exact part95490
  · apply takeCell
    · decide +kernel
    · exact part95491
  · apply takeCell
    · decide +kernel
    · exact part95492
  · apply takeCell
    · decide +kernel
    · exact part95493

theorem part95500 : scan (.fork 59 deck) 1 7 5 f95500 4 7183 14806 = true := by decide +kernel
theorem part95504 : scan (.fork 59 deck) 1 7 5 f95504 4 11183 14810 = true := by decide +kernel
theorem part95507 : scan (.fork 59 deck) 1 7 5 f95507 4 14183 14813 = true := by decide +kernel
theorem part95509 : scan (.fork 59 deck) 1 7 5 f95509 4 16183 14815 = true := by decide +kernel
theorem part95510 : scan (.fork 59 deck) 1 7 5 f95510 4 17183 14816 = true := by decide +kernel
theorem part5026 : scan (.fork 59 deck) 1 7 6 f5026 3 1183 1480 = true := by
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
    · exact part95500
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95504
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95507
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95509
  · apply takeCell
    · decide +kernel
    · exact part95510
  · decide +kernel
  · decide +kernel

theorem part5029 : scan (.fork 59 deck) 1 7 6 f5029 3 1483 1483 = true := by decide +kernel
theorem part5030 : scan (.fork 59 deck) 1 7 6 f5030 3 1583 1484 = true := by decide +kernel
theorem part5031 : scan (.fork 59 deck) 1 7 6 f5031 3 1683 1485 = true := by decide +kernel
theorem part5032 : scan (.fork 59 deck) 1 7 6 f5032 3 1783 1486 = true := by decide +kernel
theorem part5033 : scan (.fork 59 deck) 1 7 6 f5033 3 1883 1487 = true := by decide +kernel
theorem part95651 : scan (.fork 59 deck) 1 7 5 f95651 4 6983 14885 = true := by decide +kernel
theorem part95659 : scan (.fork 59 deck) 1 7 5 f95659 4 14983 14893 = true := by decide +kernel
theorem part95660 : scan (.fork 59 deck) 1 7 5 f95660 4 15983 14894 = true := by decide +kernel
theorem part95663 : scan (.fork 59 deck) 1 7 5 f95663 4 18983 14897 = true := by decide +kernel
theorem part95664 : scan (.fork 59 deck) 1 7 5 f95664 4 19983 14898 = true := by decide +kernel
theorem part5034 : scan (.fork 59 deck) 1 7 6 f5034 3 1983 1488 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95651
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95659
  · apply takeCell
    · decide +kernel
    · exact part95660
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part95663
  · apply takeCell
    · decide +kernel
    · exact part95664

theorem part264 : scan (.fork 59 deck) 1 7 7 f264 2 183 147 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5016
  · apply takeCell
    · decide +kernel
    · exact part5017
  · apply takeCell
    · decide +kernel
    · exact part5018
  · apply takeCell
    · decide +kernel
    · exact part5019
  · apply takeCell
    · decide +kernel
    · exact part5020
  · apply takeCell
    · decide +kernel
    · exact part5021
  · apply takeCell
    · decide +kernel
    · exact part5022
  · apply takeCell
    · decide +kernel
    · exact part5023
  · apply takeCell
    · decide +kernel
    · exact part5024
  · apply takeCell
    · decide +kernel
    · exact part5025
  · apply takeCell
    · decide +kernel
    · exact part5026
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5029
  · apply takeCell
    · decide +kernel
    · exact part5030
  · apply takeCell
    · decide +kernel
    · exact part5031
  · apply takeCell
    · decide +kernel
    · exact part5032
  · apply takeCell
    · decide +kernel
    · exact part5033
  · apply takeCell
    · decide +kernel
    · exact part5034

theorem part13 : scan (.fork 59 deck) 1 7 8 f13 1 13 13 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part247
  · apply takeCell
    · decide +kernel
    · exact part248
  · apply takeCell
    · decide +kernel
    · exact part249
  · apply takeCell
    · decide +kernel
    · exact part250
  · apply takeCell
    · decide +kernel
    · exact part251
  · apply takeCell
    · decide +kernel
    · exact part252
  · apply takeCell
    · decide +kernel
    · exact part253
  · apply takeCell
    · decide +kernel
    · exact part254
  · apply takeCell
    · decide +kernel
    · exact part255
  · apply takeCell
    · decide +kernel
    · exact part256
  · apply takeCell
    · decide +kernel
    · exact part257
  · apply takeCell
    · decide +kernel
    · exact part258
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part260
  · apply takeCell
    · decide +kernel
    · exact part261
  · apply takeCell
    · decide +kernel
    · exact part262
  · apply takeCell
    · decide +kernel
    · exact part263
  · apply takeCell
    · decide +kernel
    · exact part264
  · decide +kernel

end FourPhase.Prefix.Numeric.CardsSeven
