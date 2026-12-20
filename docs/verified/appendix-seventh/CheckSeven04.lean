import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part76 : scan (.fork 59 deck) 1 7 7 f76 2 4 40 = true := by decide +kernel
theorem part28161 : scan (.fork 59 deck) 1 7 5 f28161 4 3024 4203 = true := by decide +kernel
theorem part28162 : scan (.fork 59 deck) 1 7 5 f28162 4 4024 4204 = true := by decide +kernel
theorem part28165 : scan (.fork 59 deck) 1 7 5 f28165 4 7024 4207 = true := by decide +kernel
theorem part28167 : scan (.fork 59 deck) 1 7 5 f28167 4 9024 4209 = true := by decide +kernel
theorem part28170 : scan (.fork 59 deck) 1 7 5 f28170 4 12024 4212 = true := by decide +kernel
theorem part28174 : scan (.fork 59 deck) 1 7 5 f28174 4 16024 4216 = true := by decide +kernel
theorem part1482 : scan (.fork 59 deck) 1 7 6 f1482 3 24 420 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28161
  · apply takeCell
    · decide +kernel
    · exact part28162
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28165
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28167
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28170
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28174
  · decide +kernel
  · decide +kernel

theorem part1483 : scan (.fork 59 deck) 1 7 6 f1483 3 124 421 = true := by decide +kernel
theorem part1484 : scan (.fork 59 deck) 1 7 6 f1484 3 224 422 = true := by decide +kernel
theorem part1486 : scan (.fork 59 deck) 1 7 6 f1486 3 424 424 = true := by decide +kernel
theorem part1487 : scan (.fork 59 deck) 1 7 6 f1487 3 524 425 = true := by decide +kernel
theorem part28500 : scan (.fork 59 deck) 1 7 5 f28500 4 1824 4380 = true := by decide +kernel
theorem part28501 : scan (.fork 59 deck) 1 7 5 f28501 4 2824 4381 = true := by decide +kernel
theorem part28502 : scan (.fork 59 deck) 1 7 5 f28502 4 3824 4382 = true := by decide +kernel
theorem part28504 : scan (.fork 59 deck) 1 7 5 f28504 4 5824 4384 = true := by decide +kernel
theorem part28510 : scan (.fork 59 deck) 1 7 5 f28510 4 11824 4390 = true := by decide +kernel
theorem part28517 : scan (.fork 59 deck) 1 7 5 f28517 4 18824 4397 = true := by decide +kernel
theorem part28518 : scan (.fork 59 deck) 1 7 5 f28518 4 19824 4398 = true := by decide +kernel
theorem part1500 : scan (.fork 59 deck) 1 7 6 f1500 3 1824 438 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part28500
  · apply takeCell
    · decide +kernel
    · exact part28501
  · apply takeCell
    · decide +kernel
    · exact part28502
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28504
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28510
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28517
  · apply takeCell
    · decide +kernel
    · exact part28518

theorem part78 : scan (.fork 59 deck) 1 7 7 f78 2 24 42 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1482
  · apply takeCell
    · decide +kernel
    · exact part1483
  · apply takeCell
    · decide +kernel
    · exact part1484
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1486
  · apply takeCell
    · decide +kernel
    · exact part1487
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part1500

theorem part28520 : scan (.fork 59 deck) 1 7 5 f28520 4 1034 4301 = true := by decide +kernel
theorem part28521 : scan (.fork 59 deck) 1 7 5 f28521 4 2034 4302 = true := by decide +kernel
theorem part28528 : scan (.fork 59 deck) 1 7 5 f28528 4 9034 4309 = true := by decide +kernel
theorem part28529 : scan (.fork 59 deck) 1 7 5 f28529 4 10034 4310 = true := by decide +kernel
theorem part28530 : scan (.fork 59 deck) 1 7 5 f28530 4 11034 4311 = true := by decide +kernel
theorem part28531 : scan (.fork 59 deck) 1 7 5 f28531 4 12034 4312 = true := by decide +kernel
theorem part28532 : scan (.fork 59 deck) 1 7 5 f28532 4 13034 4313 = true := by decide +kernel
theorem part28533 : scan (.fork 59 deck) 1 7 5 f28533 4 14034 4314 = true := by decide +kernel
theorem part28537 : scan (.fork 59 deck) 1 7 5 f28537 4 18034 4318 = true := by decide +kernel
theorem part1501 : scan (.fork 59 deck) 1 7 6 f1501 3 34 430 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28520
  · apply takeCell
    · decide +kernel
    · exact part28521
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28528
  · apply takeCell
    · decide +kernel
    · exact part28529
  · apply takeCell
    · decide +kernel
    · exact part28530
  · apply takeCell
    · decide +kernel
    · exact part28531
  · apply takeCell
    · decide +kernel
    · exact part28532
  · apply takeCell
    · decide +kernel
    · exact part28533
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28537

theorem part1502 : scan (.fork 59 deck) 1 7 6 f1502 3 134 431 = true := by decide +kernel
theorem part28558 : scan (.fork 59 deck) 1 7 5 f28558 4 1234 4321 = true := by decide +kernel
theorem part28561 : scan (.fork 59 deck) 1 7 5 f28561 4 4234 4324 = true := by decide +kernel
theorem part28562 : scan (.fork 59 deck) 1 7 5 f28562 4 5234 4325 = true := by decide +kernel
theorem part28563 : scan (.fork 59 deck) 1 7 5 f28563 4 6234 4326 = true := by decide +kernel
theorem part28564 : scan (.fork 59 deck) 1 7 5 f28564 4 7234 4327 = true := by decide +kernel
theorem part28565 : scan (.fork 59 deck) 1 7 5 f28565 4 8234 4328 = true := by decide +kernel
theorem part28566 : scan (.fork 59 deck) 1 7 5 f28566 4 9234 4329 = true := by decide +kernel
theorem part28567 : scan (.fork 59 deck) 1 7 5 f28567 4 10234 4330 = true := by decide +kernel
theorem part28568 : scan (.fork 59 deck) 1 7 5 f28568 4 11234 4331 = true := by decide +kernel
theorem part28570 : scan (.fork 59 deck) 1 7 5 f28570 4 13234 4333 = true := by decide +kernel
theorem part28571 : scan (.fork 59 deck) 1 7 5 f28571 4 14234 4334 = true := by decide +kernel
theorem part1503 : scan (.fork 59 deck) 1 7 6 f1503 3 234 432 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28558
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28561
  · apply takeCell
    · decide +kernel
    · exact part28562
  · apply takeCell
    · decide +kernel
    · exact part28563
  · apply takeCell
    · decide +kernel
    · exact part28564
  · apply takeCell
    · decide +kernel
    · exact part28565
  · apply takeCell
    · decide +kernel
    · exact part28566
  · apply takeCell
    · decide +kernel
    · exact part28567
  · apply takeCell
    · decide +kernel
    · exact part28568
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28570
  · apply takeCell
    · decide +kernel
    · exact part28571
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1504 : scan (.fork 59 deck) 1 7 6 f1504 3 334 433 = true := by decide +kernel
theorem part1505 : scan (.fork 59 deck) 1 7 6 f1505 3 434 434 = true := by decide +kernel
theorem part1506 : scan (.fork 59 deck) 1 7 6 f1506 3 534 435 = true := by decide +kernel
theorem part28640 : scan (.fork 59 deck) 1 7 5 f28640 4 7634 4367 = true := by decide +kernel
theorem part28641 : scan (.fork 59 deck) 1 7 5 f28641 4 8634 4368 = true := by decide +kernel
theorem part28642 : scan (.fork 59 deck) 1 7 5 f28642 4 9634 4369 = true := by decide +kernel
theorem part28644 : scan (.fork 59 deck) 1 7 5 f28644 4 11634 4371 = true := by decide +kernel
theorem part28645 : scan (.fork 59 deck) 1 7 5 f28645 4 12634 4372 = true := by decide +kernel
theorem part28647 : scan (.fork 59 deck) 1 7 5 f28647 4 14634 4374 = true := by decide +kernel
theorem part28650 : scan (.fork 59 deck) 1 7 5 f28650 4 17634 4377 = true := by decide +kernel
theorem part28651 : scan (.fork 59 deck) 1 7 5 f28651 4 18634 4378 = true := by decide +kernel
theorem part1507 : scan (.fork 59 deck) 1 7 6 f1507 3 634 436 = true := by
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
    · exact part28640
  · apply takeCell
    · decide +kernel
    · exact part28641
  · apply takeCell
    · decide +kernel
    · exact part28642
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28644
  · apply takeCell
    · decide +kernel
    · exact part28645
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28647
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28650
  · apply takeCell
    · decide +kernel
    · exact part28651

theorem part1508 : scan (.fork 59 deck) 1 7 6 f1508 3 734 437 = true := by decide +kernel
theorem part1509 : scan (.fork 59 deck) 1 7 6 f1509 3 834 438 = true := by decide +kernel
theorem part28690 : scan (.fork 59 deck) 1 7 5 f28690 4 934 4390 = true := by decide +kernel
theorem part28691 : scan (.fork 59 deck) 1 7 5 f28691 4 1934 4391 = true := by decide +kernel
theorem part28692 : scan (.fork 59 deck) 1 7 5 f28692 4 2934 4392 = true := by decide +kernel
theorem part28693 : scan (.fork 59 deck) 1 7 5 f28693 4 3934 4393 = true := by decide +kernel
theorem part28694 : scan (.fork 59 deck) 1 7 5 f28694 4 4934 4394 = true := by decide +kernel
theorem part28695 : scan (.fork 59 deck) 1 7 5 f28695 4 5934 4395 = true := by decide +kernel
theorem part28696 : scan (.fork 59 deck) 1 7 5 f28696 4 6934 4396 = true := by decide +kernel
theorem part28697 : scan (.fork 59 deck) 1 7 5 f28697 4 7934 4397 = true := by decide +kernel
theorem part28699 : scan (.fork 59 deck) 1 7 5 f28699 4 9934 4399 = true := by decide +kernel
theorem part28700 : scan (.fork 59 deck) 1 7 5 f28700 4 10934 4400 = true := by decide +kernel
theorem part28701 : scan (.fork 59 deck) 1 7 5 f28701 4 11934 4401 = true := by decide +kernel
theorem part28702 : scan (.fork 59 deck) 1 7 5 f28702 4 12934 4402 = true := by decide +kernel
theorem part28703 : scan (.fork 59 deck) 1 7 5 f28703 4 13934 4403 = true := by decide +kernel
theorem part28704 : scan (.fork 59 deck) 1 7 5 f28704 4 14934 4404 = true := by decide +kernel
theorem part1510 : scan (.fork 59 deck) 1 7 6 f1510 3 934 439 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part28690
  · apply takeCell
    · decide +kernel
    · exact part28691
  · apply takeCell
    · decide +kernel
    · exact part28692
  · apply takeCell
    · decide +kernel
    · exact part28693
  · apply takeCell
    · decide +kernel
    · exact part28694
  · apply takeCell
    · decide +kernel
    · exact part28695
  · apply takeCell
    · decide +kernel
    · exact part28696
  · apply takeCell
    · decide +kernel
    · exact part28697
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28699
  · apply takeCell
    · decide +kernel
    · exact part28700
  · apply takeCell
    · decide +kernel
    · exact part28701
  · apply takeCell
    · decide +kernel
    · exact part28702
  · apply takeCell
    · decide +kernel
    · exact part28703
  · apply takeCell
    · decide +kernel
    · exact part28704
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28713 : scan (.fork 59 deck) 1 7 5 f28713 4 5034 4404 = true := by decide +kernel
theorem part28718 : scan (.fork 59 deck) 1 7 5 f28718 4 10034 4409 = true := by decide +kernel
theorem part28721 : scan (.fork 59 deck) 1 7 5 f28721 4 13034 4412 = true := by decide +kernel
theorem part28722 : scan (.fork 59 deck) 1 7 5 f28722 4 14034 4413 = true := by decide +kernel
theorem part28724 : scan (.fork 59 deck) 1 7 5 f28724 4 16034 4415 = true := by decide +kernel
theorem part1511 : scan (.fork 59 deck) 1 7 6 f1511 3 1034 440 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28713
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28718
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28721
  · apply takeCell
    · decide +kernel
    · exact part28722
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28724
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1512 : scan (.fork 59 deck) 1 7 6 f1512 3 1134 441 = true := by decide +kernel
theorem part1513 : scan (.fork 59 deck) 1 7 6 f1513 3 1234 442 = true := by decide +kernel
theorem part1514 : scan (.fork 59 deck) 1 7 6 f1514 3 1334 443 = true := by decide +kernel
theorem part1515 : scan (.fork 59 deck) 1 7 6 f1515 3 1434 444 = true := by decide +kernel
theorem part1516 : scan (.fork 59 deck) 1 7 6 f1516 3 1534 445 = true := by decide +kernel
theorem part1517 : scan (.fork 59 deck) 1 7 6 f1517 3 1634 446 = true := by decide +kernel
theorem part28848 : scan (.fork 59 deck) 1 7 5 f28848 4 7734 4476 = true := by decide +kernel
theorem part28850 : scan (.fork 59 deck) 1 7 5 f28850 4 9734 4478 = true := by decide +kernel
theorem part28851 : scan (.fork 59 deck) 1 7 5 f28851 4 10734 4479 = true := by decide +kernel
theorem part28852 : scan (.fork 59 deck) 1 7 5 f28852 4 11734 4480 = true := by decide +kernel
theorem part28853 : scan (.fork 59 deck) 1 7 5 f28853 4 12734 4481 = true := by decide +kernel
theorem part28854 : scan (.fork 59 deck) 1 7 5 f28854 4 13734 4482 = true := by decide +kernel
theorem part28855 : scan (.fork 59 deck) 1 7 5 f28855 4 14734 4483 = true := by decide +kernel
theorem part1518 : scan (.fork 59 deck) 1 7 6 f1518 3 1734 447 = true := by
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
    · exact part28848
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28850
  · apply takeCell
    · decide +kernel
    · exact part28851
  · apply takeCell
    · decide +kernel
    · exact part28852
  · apply takeCell
    · decide +kernel
    · exact part28853
  · apply takeCell
    · decide +kernel
    · exact part28854
  · apply takeCell
    · decide +kernel
    · exact part28855
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1519 : scan (.fork 59 deck) 1 7 6 f1519 3 1834 448 = true := by decide +kernel
theorem part79 : scan (.fork 59 deck) 1 7 7 f79 2 34 43 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1501
  · apply takeCell
    · decide +kernel
    · exact part1502
  · apply takeCell
    · decide +kernel
    · exact part1503
  · apply takeCell
    · decide +kernel
    · exact part1504
  · apply takeCell
    · decide +kernel
    · exact part1505
  · apply takeCell
    · decide +kernel
    · exact part1506
  · apply takeCell
    · decide +kernel
    · exact part1507
  · apply takeCell
    · decide +kernel
    · exact part1508
  · apply takeCell
    · decide +kernel
    · exact part1509
  · apply takeCell
    · decide +kernel
    · exact part1510
  · apply takeCell
    · decide +kernel
    · exact part1511
  · apply takeCell
    · decide +kernel
    · exact part1512
  · apply takeCell
    · decide +kernel
    · exact part1513
  · apply takeCell
    · decide +kernel
    · exact part1514
  · apply takeCell
    · decide +kernel
    · exact part1515
  · apply takeCell
    · decide +kernel
    · exact part1516
  · apply takeCell
    · decide +kernel
    · exact part1517
  · apply takeCell
    · decide +kernel
    · exact part1518
  · apply takeCell
    · decide +kernel
    · exact part1519

theorem part548720 : scan (.fork 59 deck) 1 7 4 f548720 5 44 44000 = true := by decide +kernel
theorem part548722 : scan (.fork 59 deck) 1 7 4 f548722 5 20044 44002 = true := by decide +kernel
theorem part548724 : scan (.fork 59 deck) 1 7 4 f548724 5 40044 44004 = true := by decide +kernel
theorem part548732 : scan (.fork 59 deck) 1 7 4 f548732 5 120044 44012 = true := by decide +kernel
theorem part28880 : scan (.fork 59 deck) 1 7 5 f28880 4 44 4400 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part548720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part548722
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part548724
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part548732
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28881 : scan (.fork 59 deck) 1 7 5 f28881 4 1044 4401 = true := by decide +kernel
theorem part28882 : scan (.fork 59 deck) 1 7 5 f28882 4 2044 4402 = true := by decide +kernel
theorem part28883 : scan (.fork 59 deck) 1 7 5 f28883 4 3044 4403 = true := by decide +kernel
theorem part548799 : scan (.fork 59 deck) 1 7 4 f548799 5 34044 44043 = true := by decide +kernel
theorem part548800 : scan (.fork 59 deck) 1 7 4 f548800 5 44044 44044 = true := by decide +kernel
theorem part548801 : scan (.fork 59 deck) 1 7 4 f548801 5 54044 44045 = true := by decide +kernel
theorem part548802 : scan (.fork 59 deck) 1 7 4 f548802 5 64044 44046 = true := by decide +kernel
theorem part548803 : scan (.fork 59 deck) 1 7 4 f548803 5 74044 44047 = true := by decide +kernel
theorem part548804 : scan (.fork 59 deck) 1 7 4 f548804 5 84044 44048 = true := by decide +kernel
theorem part548806 : scan (.fork 59 deck) 1 7 4 f548806 5 104044 44050 = true := by decide +kernel
theorem part548808 : scan (.fork 59 deck) 1 7 4 f548808 5 124044 44052 = true := by decide +kernel
theorem part28884 : scan (.fork 59 deck) 1 7 5 f28884 4 4044 4404 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part548799
  · apply takeCell
    · decide +kernel
    · exact part548800
  · apply takeCell
    · decide +kernel
    · exact part548801
  · apply takeCell
    · decide +kernel
    · exact part548802
  · apply takeCell
    · decide +kernel
    · exact part548803
  · apply takeCell
    · decide +kernel
    · exact part548804
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part548806
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part548808
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28885 : scan (.fork 59 deck) 1 7 5 f28885 4 5044 4405 = true := by decide +kernel
theorem part28886 : scan (.fork 59 deck) 1 7 5 f28886 4 6044 4406 = true := by decide +kernel
theorem part28887 : scan (.fork 59 deck) 1 7 5 f28887 4 7044 4407 = true := by decide +kernel
theorem part28888 : scan (.fork 59 deck) 1 7 5 f28888 4 8044 4408 = true := by decide +kernel
theorem part28889 : scan (.fork 59 deck) 1 7 5 f28889 4 9044 4409 = true := by decide +kernel
theorem part28890 : scan (.fork 59 deck) 1 7 5 f28890 4 10044 4410 = true := by decide +kernel
theorem part28892 : scan (.fork 59 deck) 1 7 5 f28892 4 12044 4412 = true := by decide +kernel
theorem part28893 : scan (.fork 59 deck) 1 7 5 f28893 4 13044 4413 = true := by decide +kernel
theorem part28894 : scan (.fork 59 deck) 1 7 5 f28894 4 14044 4414 = true := by decide +kernel
theorem part28896 : scan (.fork 59 deck) 1 7 5 f28896 4 16044 4416 = true := by decide +kernel
theorem part28897 : scan (.fork 59 deck) 1 7 5 f28897 4 17044 4417 = true := by decide +kernel
theorem part28898 : scan (.fork 59 deck) 1 7 5 f28898 4 18044 4418 = true := by decide +kernel
theorem part1520 : scan (.fork 59 deck) 1 7 6 f1520 3 44 440 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part28880
  · apply takeCell
    · decide +kernel
    · exact part28881
  · apply takeCell
    · decide +kernel
    · exact part28882
  · apply takeCell
    · decide +kernel
    · exact part28883
  · apply takeCell
    · decide +kernel
    · exact part28884
  · apply takeCell
    · decide +kernel
    · exact part28885
  · apply takeCell
    · decide +kernel
    · exact part28886
  · apply takeCell
    · decide +kernel
    · exact part28887
  · apply takeCell
    · decide +kernel
    · exact part28888
  · apply takeCell
    · decide +kernel
    · exact part28889
  · apply takeCell
    · decide +kernel
    · exact part28890
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28892
  · apply takeCell
    · decide +kernel
    · exact part28893
  · apply takeCell
    · decide +kernel
    · exact part28894
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28896
  · apply takeCell
    · decide +kernel
    · exact part28897
  · apply takeCell
    · decide +kernel
    · exact part28898

theorem part28899 : scan (.fork 59 deck) 1 7 5 f28899 4 144 4410 = true := by decide +kernel
theorem part28900 : scan (.fork 59 deck) 1 7 5 f28900 4 1144 4411 = true := by decide +kernel
theorem part549120 : scan (.fork 59 deck) 1 7 4 f549120 5 12144 44121 = true := by decide +kernel
theorem part549121 : scan (.fork 59 deck) 1 7 4 f549121 5 22144 44122 = true := by decide +kernel
theorem part549122 : scan (.fork 59 deck) 1 7 4 f549122 5 32144 44123 = true := by decide +kernel
theorem part549123 : scan (.fork 59 deck) 1 7 4 f549123 5 42144 44124 = true := by decide +kernel
theorem part549126 : scan (.fork 59 deck) 1 7 4 f549126 5 72144 44127 = true := by decide +kernel
theorem part549127 : scan (.fork 59 deck) 1 7 4 f549127 5 82144 44128 = true := by decide +kernel
theorem part549128 : scan (.fork 59 deck) 1 7 4 f549128 5 92144 44129 = true := by decide +kernel
theorem part549129 : scan (.fork 59 deck) 1 7 4 f549129 5 102144 44130 = true := by decide +kernel
theorem part28901 : scan (.fork 59 deck) 1 7 5 f28901 4 2144 4412 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part549120
  · apply takeCell
    · decide +kernel
    · exact part549121
  · apply takeCell
    · decide +kernel
    · exact part549122
  · apply takeCell
    · decide +kernel
    · exact part549123
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part549126
  · apply takeCell
    · decide +kernel
    · exact part549127
  · apply takeCell
    · decide +kernel
    · exact part549128
  · apply takeCell
    · decide +kernel
    · exact part549129
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28902 : scan (.fork 59 deck) 1 7 5 f28902 4 3144 4413 = true := by decide +kernel
theorem part28903 : scan (.fork 59 deck) 1 7 5 f28903 4 4144 4414 = true := by decide +kernel
theorem part28904 : scan (.fork 59 deck) 1 7 5 f28904 4 5144 4415 = true := by decide +kernel
theorem part28905 : scan (.fork 59 deck) 1 7 5 f28905 4 6144 4416 = true := by decide +kernel
theorem part28906 : scan (.fork 59 deck) 1 7 5 f28906 4 7144 4417 = true := by decide +kernel
theorem part28907 : scan (.fork 59 deck) 1 7 5 f28907 4 8144 4418 = true := by decide +kernel
theorem part28908 : scan (.fork 59 deck) 1 7 5 f28908 4 9144 4419 = true := by decide +kernel
theorem part28909 : scan (.fork 59 deck) 1 7 5 f28909 4 10144 4420 = true := by decide +kernel
theorem part1521 : scan (.fork 59 deck) 1 7 6 f1521 3 144 441 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part28899
  · apply takeCell
    · decide +kernel
    · exact part28900
  · apply takeCell
    · decide +kernel
    · exact part28901
  · apply takeCell
    · decide +kernel
    · exact part28902
  · apply takeCell
    · decide +kernel
    · exact part28903
  · apply takeCell
    · decide +kernel
    · exact part28904
  · apply takeCell
    · decide +kernel
    · exact part28905
  · apply takeCell
    · decide +kernel
    · exact part28906
  · apply takeCell
    · decide +kernel
    · exact part28907
  · apply takeCell
    · decide +kernel
    · exact part28908
  · apply takeCell
    · decide +kernel
    · exact part28909
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28918 : scan (.fork 59 deck) 1 7 5 f28918 4 244 4420 = true := by decide +kernel
theorem part28919 : scan (.fork 59 deck) 1 7 5 f28919 4 1244 4421 = true := by decide +kernel
theorem part28920 : scan (.fork 59 deck) 1 7 5 f28920 4 2244 4422 = true := by decide +kernel
theorem part28921 : scan (.fork 59 deck) 1 7 5 f28921 4 3244 4423 = true := by decide +kernel
theorem part549520 : scan (.fork 59 deck) 1 7 4 f549520 5 24244 44242 = true := by decide +kernel
theorem part549521 : scan (.fork 59 deck) 1 7 4 f549521 5 34244 44243 = true := by decide +kernel
theorem part549522 : scan (.fork 59 deck) 1 7 4 f549522 5 44244 44244 = true := by decide +kernel
theorem part549524 : scan (.fork 59 deck) 1 7 4 f549524 5 64244 44246 = true := by decide +kernel
theorem part549526 : scan (.fork 59 deck) 1 7 4 f549526 5 84244 44248 = true := by decide +kernel
theorem part28922 : scan (.fork 59 deck) 1 7 5 f28922 4 4244 4424 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part549520
  · apply takeCell
    · decide +kernel
    · exact part549521
  · apply takeCell
    · decide +kernel
    · exact part549522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part549524
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part549526
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28924 : scan (.fork 59 deck) 1 7 5 f28924 4 6244 4426 = true := by decide +kernel
theorem part28925 : scan (.fork 59 deck) 1 7 5 f28925 4 7244 4427 = true := by decide +kernel
theorem part28926 : scan (.fork 59 deck) 1 7 5 f28926 4 8244 4428 = true := by decide +kernel
theorem part28927 : scan (.fork 59 deck) 1 7 5 f28927 4 9244 4429 = true := by decide +kernel
theorem part28928 : scan (.fork 59 deck) 1 7 5 f28928 4 10244 4430 = true := by decide +kernel
theorem part28929 : scan (.fork 59 deck) 1 7 5 f28929 4 11244 4431 = true := by decide +kernel
theorem part28931 : scan (.fork 59 deck) 1 7 5 f28931 4 13244 4433 = true := by decide +kernel
theorem part28932 : scan (.fork 59 deck) 1 7 5 f28932 4 14244 4434 = true := by decide +kernel
theorem part28935 : scan (.fork 59 deck) 1 7 5 f28935 4 17244 4437 = true := by decide +kernel
theorem part28936 : scan (.fork 59 deck) 1 7 5 f28936 4 18244 4438 = true := by decide +kernel
theorem part1522 : scan (.fork 59 deck) 1 7 6 f1522 3 244 442 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part28918
  · apply takeCell
    · decide +kernel
    · exact part28919
  · apply takeCell
    · decide +kernel
    · exact part28920
  · apply takeCell
    · decide +kernel
    · exact part28921
  · apply takeCell
    · decide +kernel
    · exact part28922
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28924
  · apply takeCell
    · decide +kernel
    · exact part28925
  · apply takeCell
    · decide +kernel
    · exact part28926
  · apply takeCell
    · decide +kernel
    · exact part28927
  · apply takeCell
    · decide +kernel
    · exact part28928
  · apply takeCell
    · decide +kernel
    · exact part28929
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28931
  · apply takeCell
    · decide +kernel
    · exact part28932
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28935
  · apply takeCell
    · decide +kernel
    · exact part28936

theorem part28939 : scan (.fork 59 deck) 1 7 5 f28939 4 2344 4432 = true := by decide +kernel
theorem part28940 : scan (.fork 59 deck) 1 7 5 f28940 4 3344 4433 = true := by decide +kernel
theorem part28941 : scan (.fork 59 deck) 1 7 5 f28941 4 4344 4434 = true := by decide +kernel
theorem part28942 : scan (.fork 59 deck) 1 7 5 f28942 4 5344 4435 = true := by decide +kernel
theorem part28946 : scan (.fork 59 deck) 1 7 5 f28946 4 9344 4439 = true := by decide +kernel
theorem part1523 : scan (.fork 59 deck) 1 7 6 f1523 3 344 443 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28939
  · apply takeCell
    · decide +kernel
    · exact part28940
  · apply takeCell
    · decide +kernel
    · exact part28941
  · apply takeCell
    · decide +kernel
    · exact part28942
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28946
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28959 : scan (.fork 59 deck) 1 7 5 f28959 4 3444 4443 = true := by decide +kernel
theorem part550240 : scan (.fork 59 deck) 1 7 4 f550240 5 4444 44440 = true := by decide +kernel
theorem part550241 : scan (.fork 59 deck) 1 7 4 f550241 5 14444 44441 = true := by decide +kernel
theorem part550244 : scan (.fork 59 deck) 1 7 4 f550244 5 44444 44444 = true := by decide +kernel
theorem part550253 : scan (.fork 59 deck) 1 7 4 f550253 5 134444 44453 = true := by decide +kernel
theorem part28960 : scan (.fork 59 deck) 1 7 5 f28960 4 4444 4444 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part550240
  · apply takeCell
    · decide +kernel
    · exact part550241
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part550244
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
    · exact part550253
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28961 : scan (.fork 59 deck) 1 7 5 f28961 4 5444 4445 = true := by decide +kernel
theorem part28962 : scan (.fork 59 deck) 1 7 5 f28962 4 6444 4446 = true := by decide +kernel
theorem part28963 : scan (.fork 59 deck) 1 7 5 f28963 4 7444 4447 = true := by decide +kernel
theorem part550320 : scan (.fork 59 deck) 1 7 4 f550320 5 48444 44484 = true := by decide +kernel
theorem part550321 : scan (.fork 59 deck) 1 7 4 f550321 5 58444 44485 = true := by decide +kernel
theorem part550322 : scan (.fork 59 deck) 1 7 4 f550322 5 68444 44486 = true := by decide +kernel
theorem part550324 : scan (.fork 59 deck) 1 7 4 f550324 5 88444 44488 = true := by decide +kernel
theorem part550325 : scan (.fork 59 deck) 1 7 4 f550325 5 98444 44489 = true := by decide +kernel
theorem part28964 : scan (.fork 59 deck) 1 7 5 f28964 4 8444 4448 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part550320
  · apply takeCell
    · decide +kernel
    · exact part550321
  · apply takeCell
    · decide +kernel
    · exact part550322
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part550324
  · apply takeCell
    · decide +kernel
    · exact part550325
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28965 : scan (.fork 59 deck) 1 7 5 f28965 4 9444 4449 = true := by decide +kernel
theorem part28966 : scan (.fork 59 deck) 1 7 5 f28966 4 10444 4450 = true := by decide +kernel
theorem part28967 : scan (.fork 59 deck) 1 7 5 f28967 4 11444 4451 = true := by decide +kernel
theorem part28968 : scan (.fork 59 deck) 1 7 5 f28968 4 12444 4452 = true := by decide +kernel
theorem part28969 : scan (.fork 59 deck) 1 7 5 f28969 4 13444 4453 = true := by decide +kernel
theorem part28970 : scan (.fork 59 deck) 1 7 5 f28970 4 14444 4454 = true := by decide +kernel
theorem part28972 : scan (.fork 59 deck) 1 7 5 f28972 4 16444 4456 = true := by decide +kernel
theorem part28974 : scan (.fork 59 deck) 1 7 5 f28974 4 18444 4458 = true := by decide +kernel
theorem part1524 : scan (.fork 59 deck) 1 7 6 f1524 3 444 444 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28959
  · apply takeCell
    · decide +kernel
    · exact part28960
  · apply takeCell
    · decide +kernel
    · exact part28961
  · apply takeCell
    · decide +kernel
    · exact part28962
  · apply takeCell
    · decide +kernel
    · exact part28963
  · apply takeCell
    · decide +kernel
    · exact part28964
  · apply takeCell
    · decide +kernel
    · exact part28965
  · apply takeCell
    · decide +kernel
    · exact part28966
  · apply takeCell
    · decide +kernel
    · exact part28967
  · apply takeCell
    · decide +kernel
    · exact part28968
  · apply takeCell
    · decide +kernel
    · exact part28969
  · apply takeCell
    · decide +kernel
    · exact part28970
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28972
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28974

theorem part28976 : scan (.fork 59 deck) 1 7 5 f28976 4 1544 4451 = true := by decide +kernel
theorem part28978 : scan (.fork 59 deck) 1 7 5 f28978 4 3544 4453 = true := by decide +kernel
theorem part28980 : scan (.fork 59 deck) 1 7 5 f28980 4 5544 4455 = true := by decide +kernel
theorem part28981 : scan (.fork 59 deck) 1 7 5 f28981 4 6544 4456 = true := by decide +kernel
theorem part28982 : scan (.fork 59 deck) 1 7 5 f28982 4 7544 4457 = true := by decide +kernel
theorem part28983 : scan (.fork 59 deck) 1 7 5 f28983 4 8544 4458 = true := by decide +kernel
theorem part550696 : scan (.fork 59 deck) 1 7 4 f550696 5 9544 44590 = true := by decide +kernel
theorem part550699 : scan (.fork 59 deck) 1 7 4 f550699 5 39544 44593 = true := by decide +kernel
theorem part550700 : scan (.fork 59 deck) 1 7 4 f550700 5 49544 44594 = true := by decide +kernel
theorem part550702 : scan (.fork 59 deck) 1 7 4 f550702 5 69544 44596 = true := by decide +kernel
theorem part550704 : scan (.fork 59 deck) 1 7 4 f550704 5 89544 44598 = true := by decide +kernel
theorem part28984 : scan (.fork 59 deck) 1 7 5 f28984 4 9544 4459 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part550696
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part550699
  · apply takeCell
    · decide +kernel
    · exact part550700
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part550702
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part550704
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28985 : scan (.fork 59 deck) 1 7 5 f28985 4 10544 4460 = true := by decide +kernel
theorem part28986 : scan (.fork 59 deck) 1 7 5 f28986 4 11544 4461 = true := by decide +kernel
theorem part28987 : scan (.fork 59 deck) 1 7 5 f28987 4 12544 4462 = true := by decide +kernel
theorem part28988 : scan (.fork 59 deck) 1 7 5 f28988 4 13544 4463 = true := by decide +kernel
theorem part28992 : scan (.fork 59 deck) 1 7 5 f28992 4 17544 4467 = true := by decide +kernel
theorem part1525 : scan (.fork 59 deck) 1 7 6 f1525 3 544 445 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28976
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28978
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28980
  · apply takeCell
    · decide +kernel
    · exact part28981
  · apply takeCell
    · decide +kernel
    · exact part28982
  · apply takeCell
    · decide +kernel
    · exact part28983
  · apply takeCell
    · decide +kernel
    · exact part28984
  · apply takeCell
    · decide +kernel
    · exact part28985
  · apply takeCell
    · decide +kernel
    · exact part28986
  · apply takeCell
    · decide +kernel
    · exact part28987
  · apply takeCell
    · decide +kernel
    · exact part28988
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28992
  · decide +kernel

theorem part28998 : scan (.fork 59 deck) 1 7 5 f28998 4 4644 4464 = true := by decide +kernel
theorem part29000 : scan (.fork 59 deck) 1 7 5 f29000 4 6644 4466 = true := by decide +kernel
theorem part29001 : scan (.fork 59 deck) 1 7 5 f29001 4 7644 4467 = true := by decide +kernel
theorem part29002 : scan (.fork 59 deck) 1 7 5 f29002 4 8644 4468 = true := by decide +kernel
theorem part29003 : scan (.fork 59 deck) 1 7 5 f29003 4 9644 4469 = true := by decide +kernel
theorem part29004 : scan (.fork 59 deck) 1 7 5 f29004 4 10644 4470 = true := by decide +kernel
theorem part29005 : scan (.fork 59 deck) 1 7 5 f29005 4 11644 4471 = true := by decide +kernel
theorem part29006 : scan (.fork 59 deck) 1 7 5 f29006 4 12644 4472 = true := by decide +kernel
theorem part29007 : scan (.fork 59 deck) 1 7 5 f29007 4 13644 4473 = true := by decide +kernel
theorem part551161 : scan (.fork 59 deck) 1 7 4 f551161 5 104644 44749 = true := by decide +kernel
theorem part551162 : scan (.fork 59 deck) 1 7 4 f551162 5 114644 44750 = true := by decide +kernel
theorem part551163 : scan (.fork 59 deck) 1 7 4 f551163 5 124644 44751 = true := by decide +kernel
theorem part551164 : scan (.fork 59 deck) 1 7 4 f551164 5 134644 44752 = true := by decide +kernel
theorem part551165 : scan (.fork 59 deck) 1 7 4 f551165 5 144644 44753 = true := by decide +kernel
theorem part29008 : scan (.fork 59 deck) 1 7 5 f29008 4 14644 4474 = true := by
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
    · exact part551161
  · apply takeCell
    · decide +kernel
    · exact part551162
  · apply takeCell
    · decide +kernel
    · exact part551163
  · apply takeCell
    · decide +kernel
    · exact part551164
  · apply takeCell
    · decide +kernel
    · exact part551165
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29009 : scan (.fork 59 deck) 1 7 5 f29009 4 15644 4475 = true := by decide +kernel
theorem part29010 : scan (.fork 59 deck) 1 7 5 f29010 4 16644 4476 = true := by decide +kernel
theorem part29012 : scan (.fork 59 deck) 1 7 5 f29012 4 18644 4478 = true := by decide +kernel
theorem part1526 : scan (.fork 59 deck) 1 7 6 f1526 3 644 446 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28998
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29000
  · apply takeCell
    · decide +kernel
    · exact part29001
  · apply takeCell
    · decide +kernel
    · exact part29002
  · apply takeCell
    · decide +kernel
    · exact part29003
  · apply takeCell
    · decide +kernel
    · exact part29004
  · apply takeCell
    · decide +kernel
    · exact part29005
  · apply takeCell
    · decide +kernel
    · exact part29006
  · apply takeCell
    · decide +kernel
    · exact part29007
  · apply takeCell
    · decide +kernel
    · exact part29008
  · apply takeCell
    · decide +kernel
    · exact part29009
  · apply takeCell
    · decide +kernel
    · exact part29010
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29012

theorem part29014 : scan (.fork 59 deck) 1 7 5 f29014 4 1744 4471 = true := by decide +kernel
theorem part29016 : scan (.fork 59 deck) 1 7 5 f29016 4 3744 4473 = true := by decide +kernel
theorem part29019 : scan (.fork 59 deck) 1 7 5 f29019 4 6744 4476 = true := by decide +kernel
theorem part29020 : scan (.fork 59 deck) 1 7 5 f29020 4 7744 4477 = true := by decide +kernel
theorem part29021 : scan (.fork 59 deck) 1 7 5 f29021 4 8744 4478 = true := by decide +kernel
theorem part29022 : scan (.fork 59 deck) 1 7 5 f29022 4 9744 4479 = true := by decide +kernel
theorem part29023 : scan (.fork 59 deck) 1 7 5 f29023 4 10744 4480 = true := by decide +kernel
theorem part29025 : scan (.fork 59 deck) 1 7 5 f29025 4 12744 4482 = true := by decide +kernel
theorem part29027 : scan (.fork 59 deck) 1 7 5 f29027 4 14744 4484 = true := by decide +kernel
theorem part29028 : scan (.fork 59 deck) 1 7 5 f29028 4 15744 4485 = true := by decide +kernel
theorem part29029 : scan (.fork 59 deck) 1 7 5 f29029 4 16744 4486 = true := by decide +kernel
theorem part29030 : scan (.fork 59 deck) 1 7 5 f29030 4 17744 4487 = true := by decide +kernel
theorem part1527 : scan (.fork 59 deck) 1 7 6 f1527 3 744 447 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29014
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29016
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29019
  · apply takeCell
    · decide +kernel
    · exact part29020
  · apply takeCell
    · decide +kernel
    · exact part29021
  · apply takeCell
    · decide +kernel
    · exact part29022
  · apply takeCell
    · decide +kernel
    · exact part29023
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29025
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29027
  · apply takeCell
    · decide +kernel
    · exact part29028
  · apply takeCell
    · decide +kernel
    · exact part29029
  · apply takeCell
    · decide +kernel
    · exact part29030
  · decide +kernel

theorem part29039 : scan (.fork 59 deck) 1 7 5 f29039 4 7844 4487 = true := by decide +kernel
theorem part551760 : scan (.fork 59 deck) 1 7 4 f551760 5 8844 44880 = true := by decide +kernel
theorem part551761 : scan (.fork 59 deck) 1 7 4 f551761 5 18844 44881 = true := by decide +kernel
theorem part551762 : scan (.fork 59 deck) 1 7 4 f551762 5 28844 44882 = true := by decide +kernel
theorem part551763 : scan (.fork 59 deck) 1 7 4 f551763 5 38844 44883 = true := by decide +kernel
theorem part551764 : scan (.fork 59 deck) 1 7 4 f551764 5 48844 44884 = true := by decide +kernel
theorem part551765 : scan (.fork 59 deck) 1 7 4 f551765 5 58844 44885 = true := by decide +kernel
theorem part551766 : scan (.fork 59 deck) 1 7 4 f551766 5 68844 44886 = true := by decide +kernel
theorem part551768 : scan (.fork 59 deck) 1 7 4 f551768 5 88844 44888 = true := by decide +kernel
theorem part551769 : scan (.fork 59 deck) 1 7 4 f551769 5 98844 44889 = true := by decide +kernel
theorem part551772 : scan (.fork 59 deck) 1 7 4 f551772 5 128844 44892 = true := by decide +kernel
theorem part551773 : scan (.fork 59 deck) 1 7 4 f551773 5 138844 44893 = true := by decide +kernel
theorem part551774 : scan (.fork 59 deck) 1 7 4 f551774 5 148844 44894 = true := by decide +kernel
theorem part551777 : scan (.fork 59 deck) 1 7 4 f551777 5 178844 44897 = true := by decide +kernel
theorem part29040 : scan (.fork 59 deck) 1 7 5 f29040 4 8844 4488 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part551760
  · apply takeCell
    · decide +kernel
    · exact part551761
  · apply takeCell
    · decide +kernel
    · exact part551762
  · apply takeCell
    · decide +kernel
    · exact part551763
  · apply takeCell
    · decide +kernel
    · exact part551764
  · apply takeCell
    · decide +kernel
    · exact part551765
  · apply takeCell
    · decide +kernel
    · exact part551766
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551768
  · apply takeCell
    · decide +kernel
    · exact part551769
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551772
  · apply takeCell
    · decide +kernel
    · exact part551773
  · apply takeCell
    · decide +kernel
    · exact part551774
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551777
  · decide +kernel

theorem part551780 : scan (.fork 59 deck) 1 7 4 f551780 5 19844 44891 = true := by decide +kernel
theorem part551781 : scan (.fork 59 deck) 1 7 4 f551781 5 29844 44892 = true := by decide +kernel
theorem part551782 : scan (.fork 59 deck) 1 7 4 f551782 5 39844 44893 = true := by decide +kernel
theorem part551784 : scan (.fork 59 deck) 1 7 4 f551784 5 59844 44895 = true := by decide +kernel
theorem part551788 : scan (.fork 59 deck) 1 7 4 f551788 5 99844 44899 = true := by decide +kernel
theorem part29041 : scan (.fork 59 deck) 1 7 5 f29041 4 9844 4489 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551780
  · apply takeCell
    · decide +kernel
    · exact part551781
  · apply takeCell
    · decide +kernel
    · exact part551782
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551784
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551788
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29043 : scan (.fork 59 deck) 1 7 5 f29043 4 11844 4491 = true := by decide +kernel
theorem part29044 : scan (.fork 59 deck) 1 7 5 f29044 4 12844 4492 = true := by decide +kernel
theorem part29045 : scan (.fork 59 deck) 1 7 5 f29045 4 13844 4493 = true := by decide +kernel
theorem part29046 : scan (.fork 59 deck) 1 7 5 f29046 4 14844 4494 = true := by decide +kernel
theorem part551901 : scan (.fork 59 deck) 1 7 4 f551901 5 95844 44958 = true := by decide +kernel
theorem part551903 : scan (.fork 59 deck) 1 7 4 f551903 5 115844 44960 = true := by decide +kernel
theorem part551904 : scan (.fork 59 deck) 1 7 4 f551904 5 125844 44961 = true := by decide +kernel
theorem part551905 : scan (.fork 59 deck) 1 7 4 f551905 5 135844 44962 = true := by decide +kernel
theorem part551906 : scan (.fork 59 deck) 1 7 4 f551906 5 145844 44963 = true := by decide +kernel
theorem part551907 : scan (.fork 59 deck) 1 7 4 f551907 5 155844 44964 = true := by decide +kernel
theorem part551909 : scan (.fork 59 deck) 1 7 4 f551909 5 175844 44966 = true := by decide +kernel
theorem part29047 : scan (.fork 59 deck) 1 7 5 f29047 4 15844 4495 = true := by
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
    · exact part551901
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551903
  · apply takeCell
    · decide +kernel
    · exact part551904
  · apply takeCell
    · decide +kernel
    · exact part551905
  · apply takeCell
    · decide +kernel
    · exact part551906
  · apply takeCell
    · decide +kernel
    · exact part551907
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551909
  · decide +kernel
  · decide +kernel

theorem part551920 : scan (.fork 59 deck) 1 7 4 f551920 5 96844 44968 = true := by decide +kernel
theorem part551921 : scan (.fork 59 deck) 1 7 4 f551921 5 106844 44969 = true := by decide +kernel
theorem part551922 : scan (.fork 59 deck) 1 7 4 f551922 5 116844 44970 = true := by decide +kernel
theorem part551928 : scan (.fork 59 deck) 1 7 4 f551928 5 176844 44976 = true := by decide +kernel
theorem part551929 : scan (.fork 59 deck) 1 7 4 f551929 5 186844 44977 = true := by decide +kernel
theorem part551930 : scan (.fork 59 deck) 1 7 4 f551930 5 196844 44978 = true := by decide +kernel
theorem part29048 : scan (.fork 59 deck) 1 7 5 f29048 4 16844 4496 = true := by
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
    · exact part551920
  · apply takeCell
    · decide +kernel
    · exact part551921
  · apply takeCell
    · decide +kernel
    · exact part551922
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part551928
  · apply takeCell
    · decide +kernel
    · exact part551929
  · apply takeCell
    · decide +kernel
    · exact part551930

theorem part29049 : scan (.fork 59 deck) 1 7 5 f29049 4 17844 4497 = true := by decide +kernel
theorem part29050 : scan (.fork 59 deck) 1 7 5 f29050 4 18844 4498 = true := by decide +kernel
theorem part1528 : scan (.fork 59 deck) 1 7 6 f1528 3 844 448 = true := by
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
    · exact part29039
  · apply takeCell
    · decide +kernel
    · exact part29040
  · apply takeCell
    · decide +kernel
    · exact part29041
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29043
  · apply takeCell
    · decide +kernel
    · exact part29044
  · apply takeCell
    · decide +kernel
    · exact part29045
  · apply takeCell
    · decide +kernel
    · exact part29046
  · apply takeCell
    · decide +kernel
    · exact part29047
  · apply takeCell
    · decide +kernel
    · exact part29048
  · apply takeCell
    · decide +kernel
    · exact part29049
  · apply takeCell
    · decide +kernel
    · exact part29050

theorem part29051 : scan (.fork 59 deck) 1 7 5 f29051 4 944 4490 = true := by decide +kernel
theorem part29052 : scan (.fork 59 deck) 1 7 5 f29052 4 1944 4491 = true := by decide +kernel
theorem part29056 : scan (.fork 59 deck) 1 7 5 f29056 4 5944 4495 = true := by decide +kernel
theorem part29057 : scan (.fork 59 deck) 1 7 5 f29057 4 6944 4496 = true := by decide +kernel
theorem part29059 : scan (.fork 59 deck) 1 7 5 f29059 4 8944 4498 = true := by decide +kernel
theorem part552140 : scan (.fork 59 deck) 1 7 4 f552140 5 9944 44990 = true := by decide +kernel
theorem part552141 : scan (.fork 59 deck) 1 7 4 f552141 5 19944 44991 = true := by decide +kernel
theorem part552142 : scan (.fork 59 deck) 1 7 4 f552142 5 29944 44992 = true := by decide +kernel
theorem part552143 : scan (.fork 59 deck) 1 7 4 f552143 5 39944 44993 = true := by decide +kernel
theorem part552144 : scan (.fork 59 deck) 1 7 4 f552144 5 49944 44994 = true := by decide +kernel
theorem part552145 : scan (.fork 59 deck) 1 7 4 f552145 5 59944 44995 = true := by decide +kernel
theorem part552149 : scan (.fork 59 deck) 1 7 4 f552149 5 99944 44999 = true := by decide +kernel
theorem part29060 : scan (.fork 59 deck) 1 7 5 f29060 4 9944 4499 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part552140
  · apply takeCell
    · decide +kernel
    · exact part552141
  · apply takeCell
    · decide +kernel
    · exact part552142
  · apply takeCell
    · decide +kernel
    · exact part552143
  · apply takeCell
    · decide +kernel
    · exact part552144
  · apply takeCell
    · decide +kernel
    · exact part552145
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part552149
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29061 : scan (.fork 59 deck) 1 7 5 f29061 4 10944 4500 = true := by decide +kernel
theorem part29064 : scan (.fork 59 deck) 1 7 5 f29064 4 13944 4503 = true := by decide +kernel
theorem part29065 : scan (.fork 59 deck) 1 7 5 f29065 4 14944 4504 = true := by decide +kernel
theorem part29068 : scan (.fork 59 deck) 1 7 5 f29068 4 17944 4507 = true := by decide +kernel
theorem part29069 : scan (.fork 59 deck) 1 7 5 f29069 4 18944 4508 = true := by decide +kernel
theorem part1529 : scan (.fork 59 deck) 1 7 6 f1529 3 944 449 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part29051
  · apply takeCell
    · decide +kernel
    · exact part29052
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29056
  · apply takeCell
    · decide +kernel
    · exact part29057
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29059
  · apply takeCell
    · decide +kernel
    · exact part29060
  · apply takeCell
    · decide +kernel
    · exact part29061
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29064
  · apply takeCell
    · decide +kernel
    · exact part29065
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29068
  · apply takeCell
    · decide +kernel
    · exact part29069

theorem part29070 : scan (.fork 59 deck) 1 7 5 f29070 4 1044 4500 = true := by decide +kernel
theorem part29071 : scan (.fork 59 deck) 1 7 5 f29071 4 2044 4501 = true := by decide +kernel
theorem part29072 : scan (.fork 59 deck) 1 7 5 f29072 4 3044 4502 = true := by decide +kernel
theorem part552387 : scan (.fork 59 deck) 1 7 4 f552387 5 4044 45030 = true := by decide +kernel
theorem part552390 : scan (.fork 59 deck) 1 7 4 f552390 5 34044 45033 = true := by decide +kernel
theorem part552391 : scan (.fork 59 deck) 1 7 4 f552391 5 44044 45034 = true := by decide +kernel
theorem part552392 : scan (.fork 59 deck) 1 7 4 f552392 5 54044 45035 = true := by decide +kernel
theorem part552393 : scan (.fork 59 deck) 1 7 4 f552393 5 64044 45036 = true := by decide +kernel
theorem part552394 : scan (.fork 59 deck) 1 7 4 f552394 5 74044 45037 = true := by decide +kernel
theorem part552395 : scan (.fork 59 deck) 1 7 4 f552395 5 84044 45038 = true := by decide +kernel
theorem part552396 : scan (.fork 59 deck) 1 7 4 f552396 5 94044 45039 = true := by decide +kernel
theorem part552398 : scan (.fork 59 deck) 1 7 4 f552398 5 114044 45041 = true := by decide +kernel
theorem part29073 : scan (.fork 59 deck) 1 7 5 f29073 4 4044 4503 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part552387
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part552390
  · apply takeCell
    · decide +kernel
    · exact part552391
  · apply takeCell
    · decide +kernel
    · exact part552392
  · apply takeCell
    · decide +kernel
    · exact part552393
  · apply takeCell
    · decide +kernel
    · exact part552394
  · apply takeCell
    · decide +kernel
    · exact part552395
  · apply takeCell
    · decide +kernel
    · exact part552396
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part552398
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29074 : scan (.fork 59 deck) 1 7 5 f29074 4 5044 4504 = true := by decide +kernel
theorem part29075 : scan (.fork 59 deck) 1 7 5 f29075 4 6044 4505 = true := by decide +kernel
theorem part29076 : scan (.fork 59 deck) 1 7 5 f29076 4 7044 4506 = true := by decide +kernel
theorem part29077 : scan (.fork 59 deck) 1 7 5 f29077 4 8044 4507 = true := by decide +kernel
theorem part29078 : scan (.fork 59 deck) 1 7 5 f29078 4 9044 4508 = true := by decide +kernel
theorem part29079 : scan (.fork 59 deck) 1 7 5 f29079 4 10044 4509 = true := by decide +kernel
theorem part29082 : scan (.fork 59 deck) 1 7 5 f29082 4 13044 4512 = true := by decide +kernel
theorem part29084 : scan (.fork 59 deck) 1 7 5 f29084 4 15044 4514 = true := by decide +kernel
theorem part29086 : scan (.fork 59 deck) 1 7 5 f29086 4 17044 4516 = true := by decide +kernel
theorem part29088 : scan (.fork 59 deck) 1 7 5 f29088 4 19044 4518 = true := by decide +kernel
theorem part1530 : scan (.fork 59 deck) 1 7 6 f1530 3 1044 450 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part29070
  · apply takeCell
    · decide +kernel
    · exact part29071
  · apply takeCell
    · decide +kernel
    · exact part29072
  · apply takeCell
    · decide +kernel
    · exact part29073
  · apply takeCell
    · decide +kernel
    · exact part29074
  · apply takeCell
    · decide +kernel
    · exact part29075
  · apply takeCell
    · decide +kernel
    · exact part29076
  · apply takeCell
    · decide +kernel
    · exact part29077
  · apply takeCell
    · decide +kernel
    · exact part29078
  · apply takeCell
    · decide +kernel
    · exact part29079
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29082
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29084
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29086
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29088

theorem part1531 : scan (.fork 59 deck) 1 7 6 f1531 3 1144 451 = true := by decide +kernel
theorem part1532 : scan (.fork 59 deck) 1 7 6 f1532 3 1244 452 = true := by decide +kernel
theorem part29128 : scan (.fork 59 deck) 1 7 5 f29128 4 2344 4531 = true := by decide +kernel
theorem part29130 : scan (.fork 59 deck) 1 7 5 f29130 4 4344 4533 = true := by decide +kernel
theorem part29131 : scan (.fork 59 deck) 1 7 5 f29131 4 5344 4534 = true := by decide +kernel
theorem part29132 : scan (.fork 59 deck) 1 7 5 f29132 4 6344 4535 = true := by decide +kernel
theorem part29133 : scan (.fork 59 deck) 1 7 5 f29133 4 7344 4536 = true := by decide +kernel
theorem part29134 : scan (.fork 59 deck) 1 7 5 f29134 4 8344 4537 = true := by decide +kernel
theorem part29135 : scan (.fork 59 deck) 1 7 5 f29135 4 9344 4538 = true := by decide +kernel
theorem part553586 : scan (.fork 59 deck) 1 7 4 f553586 5 30344 45392 = true := by decide +kernel
theorem part553587 : scan (.fork 59 deck) 1 7 4 f553587 5 40344 45393 = true := by decide +kernel
theorem part553590 : scan (.fork 59 deck) 1 7 4 f553590 5 70344 45396 = true := by decide +kernel
theorem part553596 : scan (.fork 59 deck) 1 7 4 f553596 5 130344 45402 = true := by decide +kernel
theorem part29136 : scan (.fork 59 deck) 1 7 5 f29136 4 10344 4539 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part553586
  · apply takeCell
    · decide +kernel
    · exact part553587
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part553590
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part553596
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29137 : scan (.fork 59 deck) 1 7 5 f29137 4 11344 4540 = true := by decide +kernel
theorem part29138 : scan (.fork 59 deck) 1 7 5 f29138 4 12344 4541 = true := by decide +kernel
theorem part29140 : scan (.fork 59 deck) 1 7 5 f29140 4 14344 4543 = true := by decide +kernel
theorem part29144 : scan (.fork 59 deck) 1 7 5 f29144 4 18344 4547 = true := by decide +kernel
theorem part1533 : scan (.fork 59 deck) 1 7 6 f1533 3 1344 453 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29128
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29130
  · apply takeCell
    · decide +kernel
    · exact part29131
  · apply takeCell
    · decide +kernel
    · exact part29132
  · apply takeCell
    · decide +kernel
    · exact part29133
  · apply takeCell
    · decide +kernel
    · exact part29134
  · apply takeCell
    · decide +kernel
    · exact part29135
  · apply takeCell
    · decide +kernel
    · exact part29136
  · apply takeCell
    · decide +kernel
    · exact part29137
  · apply takeCell
    · decide +kernel
    · exact part29138
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29140
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29144
  · decide +kernel

theorem part29148 : scan (.fork 59 deck) 1 7 5 f29148 4 3444 4542 = true := by decide +kernel
theorem part29149 : scan (.fork 59 deck) 1 7 5 f29149 4 4444 4543 = true := by decide +kernel
theorem part29160 : scan (.fork 59 deck) 1 7 5 f29160 4 15444 4554 = true := by decide +kernel
theorem part29162 : scan (.fork 59 deck) 1 7 5 f29162 4 17444 4556 = true := by decide +kernel
theorem part29163 : scan (.fork 59 deck) 1 7 5 f29163 4 18444 4557 = true := by decide +kernel
theorem part29164 : scan (.fork 59 deck) 1 7 5 f29164 4 19444 4558 = true := by decide +kernel
theorem part1534 : scan (.fork 59 deck) 1 7 6 f1534 3 1444 454 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29148
  · apply takeCell
    · decide +kernel
    · exact part29149
  · decide +kernel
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
    · exact part29160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29162
  · apply takeCell
    · decide +kernel
    · exact part29163
  · apply takeCell
    · decide +kernel
    · exact part29164

theorem part1535 : scan (.fork 59 deck) 1 7 6 f1535 3 1544 455 = true := by decide +kernel
theorem part29199 : scan (.fork 59 deck) 1 7 5 f29199 4 16644 4575 = true := by decide +kernel
theorem part29200 : scan (.fork 59 deck) 1 7 5 f29200 4 17644 4576 = true := by decide +kernel
theorem part29202 : scan (.fork 59 deck) 1 7 5 f29202 4 19644 4578 = true := by decide +kernel
theorem part1536 : scan (.fork 59 deck) 1 7 6 f1536 3 1644 456 = true := by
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
    · exact part29199
  · apply takeCell
    · decide +kernel
    · exact part29200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29202

theorem part29203 : scan (.fork 59 deck) 1 7 5 f29203 4 1744 4570 = true := by decide +kernel
theorem part29209 : scan (.fork 59 deck) 1 7 5 f29209 4 7744 4576 = true := by decide +kernel
theorem part29212 : scan (.fork 59 deck) 1 7 5 f29212 4 10744 4579 = true := by decide +kernel
theorem part29213 : scan (.fork 59 deck) 1 7 5 f29213 4 11744 4580 = true := by decide +kernel
theorem part29215 : scan (.fork 59 deck) 1 7 5 f29215 4 13744 4582 = true := by decide +kernel
theorem part29216 : scan (.fork 59 deck) 1 7 5 f29216 4 14744 4583 = true := by decide +kernel
theorem part29217 : scan (.fork 59 deck) 1 7 5 f29217 4 15744 4584 = true := by decide +kernel
theorem part29218 : scan (.fork 59 deck) 1 7 5 f29218 4 16744 4585 = true := by decide +kernel
theorem part29220 : scan (.fork 59 deck) 1 7 5 f29220 4 18744 4587 = true := by decide +kernel
theorem part1537 : scan (.fork 59 deck) 1 7 6 f1537 3 1744 457 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part29203
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29209
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29212
  · apply takeCell
    · decide +kernel
    · exact part29213
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29215
  · apply takeCell
    · decide +kernel
    · exact part29216
  · apply takeCell
    · decide +kernel
    · exact part29217
  · apply takeCell
    · decide +kernel
    · exact part29218
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29220
  · decide +kernel

theorem part1538 : scan (.fork 59 deck) 1 7 6 f1538 3 1844 458 = true := by decide +kernel
theorem part80 : scan (.fork 59 deck) 1 7 7 f80 2 44 44 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1520
  · apply takeCell
    · decide +kernel
    · exact part1521
  · apply takeCell
    · decide +kernel
    · exact part1522
  · apply takeCell
    · decide +kernel
    · exact part1523
  · apply takeCell
    · decide +kernel
    · exact part1524
  · apply takeCell
    · decide +kernel
    · exact part1525
  · apply takeCell
    · decide +kernel
    · exact part1526
  · apply takeCell
    · decide +kernel
    · exact part1527
  · apply takeCell
    · decide +kernel
    · exact part1528
  · apply takeCell
    · decide +kernel
    · exact part1529
  · apply takeCell
    · decide +kernel
    · exact part1530
  · apply takeCell
    · decide +kernel
    · exact part1531
  · apply takeCell
    · decide +kernel
    · exact part1532
  · apply takeCell
    · decide +kernel
    · exact part1533
  · apply takeCell
    · decide +kernel
    · exact part1534
  · apply takeCell
    · decide +kernel
    · exact part1535
  · apply takeCell
    · decide +kernel
    · exact part1536
  · apply takeCell
    · decide +kernel
    · exact part1537
  · apply takeCell
    · decide +kernel
    · exact part1538

theorem part29247 : scan (.fork 59 deck) 1 7 5 f29247 4 6054 4506 = true := by decide +kernel
theorem part29249 : scan (.fork 59 deck) 1 7 5 f29249 4 8054 4508 = true := by decide +kernel
theorem part29250 : scan (.fork 59 deck) 1 7 5 f29250 4 9054 4509 = true := by decide +kernel
theorem part29253 : scan (.fork 59 deck) 1 7 5 f29253 4 12054 4512 = true := by decide +kernel
theorem part29257 : scan (.fork 59 deck) 1 7 5 f29257 4 16054 4516 = true := by decide +kernel
theorem part29258 : scan (.fork 59 deck) 1 7 5 f29258 4 17054 4517 = true := by decide +kernel
theorem part29259 : scan (.fork 59 deck) 1 7 5 f29259 4 18054 4518 = true := by decide +kernel
theorem part1539 : scan (.fork 59 deck) 1 7 6 f1539 3 54 450 = true := by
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
    · exact part29247
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29249
  · apply takeCell
    · decide +kernel
    · exact part29250
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29253
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29257
  · apply takeCell
    · decide +kernel
    · exact part29258
  · apply takeCell
    · decide +kernel
    · exact part29259

theorem part29260 : scan (.fork 59 deck) 1 7 5 f29260 4 154 4510 = true := by decide +kernel
theorem part29261 : scan (.fork 59 deck) 1 7 5 f29261 4 1154 4511 = true := by decide +kernel
theorem part29262 : scan (.fork 59 deck) 1 7 5 f29262 4 2154 4512 = true := by decide +kernel
theorem part29263 : scan (.fork 59 deck) 1 7 5 f29263 4 3154 4513 = true := by decide +kernel
theorem part29265 : scan (.fork 59 deck) 1 7 5 f29265 4 5154 4515 = true := by decide +kernel
theorem part29266 : scan (.fork 59 deck) 1 7 5 f29266 4 6154 4516 = true := by decide +kernel
theorem part29267 : scan (.fork 59 deck) 1 7 5 f29267 4 7154 4517 = true := by decide +kernel
theorem part29269 : scan (.fork 59 deck) 1 7 5 f29269 4 9154 4519 = true := by decide +kernel
theorem part29270 : scan (.fork 59 deck) 1 7 5 f29270 4 10154 4520 = true := by decide +kernel
theorem part29274 : scan (.fork 59 deck) 1 7 5 f29274 4 14154 4524 = true := by decide +kernel
theorem part1540 : scan (.fork 59 deck) 1 7 6 f1540 3 154 451 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part29260
  · apply takeCell
    · decide +kernel
    · exact part29261
  · apply takeCell
    · decide +kernel
    · exact part29262
  · apply takeCell
    · decide +kernel
    · exact part29263
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29265
  · apply takeCell
    · decide +kernel
    · exact part29266
  · apply takeCell
    · decide +kernel
    · exact part29267
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29269
  · apply takeCell
    · decide +kernel
    · exact part29270
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29274
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29280 : scan (.fork 59 deck) 1 7 5 f29280 4 1254 4521 = true := by decide +kernel
theorem part29281 : scan (.fork 59 deck) 1 7 5 f29281 4 2254 4522 = true := by decide +kernel
theorem part29282 : scan (.fork 59 deck) 1 7 5 f29282 4 3254 4523 = true := by decide +kernel
theorem part29283 : scan (.fork 59 deck) 1 7 5 f29283 4 4254 4524 = true := by decide +kernel
theorem part29284 : scan (.fork 59 deck) 1 7 5 f29284 4 5254 4525 = true := by decide +kernel
theorem part29285 : scan (.fork 59 deck) 1 7 5 f29285 4 6254 4526 = true := by decide +kernel
theorem part29286 : scan (.fork 59 deck) 1 7 5 f29286 4 7254 4527 = true := by decide +kernel
theorem part29287 : scan (.fork 59 deck) 1 7 5 f29287 4 8254 4528 = true := by decide +kernel
theorem part29288 : scan (.fork 59 deck) 1 7 5 f29288 4 9254 4529 = true := by decide +kernel
theorem part29289 : scan (.fork 59 deck) 1 7 5 f29289 4 10254 4530 = true := by decide +kernel
theorem part29290 : scan (.fork 59 deck) 1 7 5 f29290 4 11254 4531 = true := by decide +kernel
theorem part1541 : scan (.fork 59 deck) 1 7 6 f1541 3 254 452 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29280
  · apply takeCell
    · decide +kernel
    · exact part29281
  · apply takeCell
    · decide +kernel
    · exact part29282
  · apply takeCell
    · decide +kernel
    · exact part29283
  · apply takeCell
    · decide +kernel
    · exact part29284
  · apply takeCell
    · decide +kernel
    · exact part29285
  · apply takeCell
    · decide +kernel
    · exact part29286
  · apply takeCell
    · decide +kernel
    · exact part29287
  · apply takeCell
    · decide +kernel
    · exact part29288
  · apply takeCell
    · decide +kernel
    · exact part29289
  · apply takeCell
    · decide +kernel
    · exact part29290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29298 : scan (.fork 59 deck) 1 7 5 f29298 4 354 4530 = true := by decide +kernel
theorem part29300 : scan (.fork 59 deck) 1 7 5 f29300 4 2354 4532 = true := by decide +kernel
theorem part29301 : scan (.fork 59 deck) 1 7 5 f29301 4 3354 4533 = true := by decide +kernel
theorem part29302 : scan (.fork 59 deck) 1 7 5 f29302 4 4354 4534 = true := by decide +kernel
theorem part29303 : scan (.fork 59 deck) 1 7 5 f29303 4 5354 4535 = true := by decide +kernel
theorem part29305 : scan (.fork 59 deck) 1 7 5 f29305 4 7354 4537 = true := by decide +kernel
theorem part29306 : scan (.fork 59 deck) 1 7 5 f29306 4 8354 4538 = true := by decide +kernel
theorem part29308 : scan (.fork 59 deck) 1 7 5 f29308 4 10354 4540 = true := by decide +kernel
theorem part29310 : scan (.fork 59 deck) 1 7 5 f29310 4 12354 4542 = true := by decide +kernel
theorem part1542 : scan (.fork 59 deck) 1 7 6 f1542 3 354 453 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part29298
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29300
  · apply takeCell
    · decide +kernel
    · exact part29301
  · apply takeCell
    · decide +kernel
    · exact part29302
  · apply takeCell
    · decide +kernel
    · exact part29303
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29305
  · apply takeCell
    · decide +kernel
    · exact part29306
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29308
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29310
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29321 : scan (.fork 59 deck) 1 7 5 f29321 4 4454 4544 = true := by decide +kernel
theorem part29322 : scan (.fork 59 deck) 1 7 5 f29322 4 5454 4545 = true := by decide +kernel
theorem part29323 : scan (.fork 59 deck) 1 7 5 f29323 4 6454 4546 = true := by decide +kernel
theorem part29325 : scan (.fork 59 deck) 1 7 5 f29325 4 8454 4548 = true := by decide +kernel
theorem part29326 : scan (.fork 59 deck) 1 7 5 f29326 4 9454 4549 = true := by decide +kernel
theorem part29327 : scan (.fork 59 deck) 1 7 5 f29327 4 10454 4550 = true := by decide +kernel
theorem part29328 : scan (.fork 59 deck) 1 7 5 f29328 4 11454 4551 = true := by decide +kernel
theorem part29329 : scan (.fork 59 deck) 1 7 5 f29329 4 12454 4552 = true := by decide +kernel
theorem part1543 : scan (.fork 59 deck) 1 7 6 f1543 3 454 454 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29321
  · apply takeCell
    · decide +kernel
    · exact part29322
  · apply takeCell
    · decide +kernel
    · exact part29323
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29325
  · apply takeCell
    · decide +kernel
    · exact part29326
  · apply takeCell
    · decide +kernel
    · exact part29327
  · apply takeCell
    · decide +kernel
    · exact part29328
  · apply takeCell
    · decide +kernel
    · exact part29329
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29340 : scan (.fork 59 deck) 1 7 5 f29340 4 4554 4554 = true := by decide +kernel
theorem part29341 : scan (.fork 59 deck) 1 7 5 f29341 4 5554 4555 = true := by decide +kernel
theorem part29342 : scan (.fork 59 deck) 1 7 5 f29342 4 6554 4556 = true := by decide +kernel
theorem part557520 : scan (.fork 59 deck) 1 7 4 f557520 5 37554 45573 = true := by decide +kernel
theorem part557521 : scan (.fork 59 deck) 1 7 4 f557521 5 47554 45574 = true := by decide +kernel
theorem part557522 : scan (.fork 59 deck) 1 7 4 f557522 5 57554 45575 = true := by decide +kernel
theorem part557523 : scan (.fork 59 deck) 1 7 4 f557523 5 67554 45576 = true := by decide +kernel
theorem part557524 : scan (.fork 59 deck) 1 7 4 f557524 5 77554 45577 = true := by decide +kernel
theorem part557525 : scan (.fork 59 deck) 1 7 4 f557525 5 87554 45578 = true := by decide +kernel
theorem part29343 : scan (.fork 59 deck) 1 7 5 f29343 4 7554 4557 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part557520
  · apply takeCell
    · decide +kernel
    · exact part557521
  · apply takeCell
    · decide +kernel
    · exact part557522
  · apply takeCell
    · decide +kernel
    · exact part557523
  · apply takeCell
    · decide +kernel
    · exact part557524
  · apply takeCell
    · decide +kernel
    · exact part557525
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29344 : scan (.fork 59 deck) 1 7 5 f29344 4 8554 4558 = true := by decide +kernel
theorem part29345 : scan (.fork 59 deck) 1 7 5 f29345 4 9554 4559 = true := by decide +kernel
theorem part29346 : scan (.fork 59 deck) 1 7 5 f29346 4 10554 4560 = true := by decide +kernel
theorem part29348 : scan (.fork 59 deck) 1 7 5 f29348 4 12554 4562 = true := by decide +kernel
theorem part29353 : scan (.fork 59 deck) 1 7 5 f29353 4 17554 4567 = true := by decide +kernel
theorem part29354 : scan (.fork 59 deck) 1 7 5 f29354 4 18554 4568 = true := by decide +kernel
theorem part1544 : scan (.fork 59 deck) 1 7 6 f1544 3 554 455 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29340
  · apply takeCell
    · decide +kernel
    · exact part29341
  · apply takeCell
    · decide +kernel
    · exact part29342
  · apply takeCell
    · decide +kernel
    · exact part29343
  · apply takeCell
    · decide +kernel
    · exact part29344
  · apply takeCell
    · decide +kernel
    · exact part29345
  · apply takeCell
    · decide +kernel
    · exact part29346
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29348
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29353
  · apply takeCell
    · decide +kernel
    · exact part29354

theorem part29358 : scan (.fork 59 deck) 1 7 5 f29358 4 3654 4563 = true := by decide +kernel
theorem part29360 : scan (.fork 59 deck) 1 7 5 f29360 4 5654 4565 = true := by decide +kernel
theorem part29361 : scan (.fork 59 deck) 1 7 5 f29361 4 6654 4566 = true := by decide +kernel
theorem part29364 : scan (.fork 59 deck) 1 7 5 f29364 4 9654 4569 = true := by decide +kernel
theorem part29365 : scan (.fork 59 deck) 1 7 5 f29365 4 10654 4570 = true := by decide +kernel
theorem part29367 : scan (.fork 59 deck) 1 7 5 f29367 4 12654 4572 = true := by decide +kernel
theorem part29368 : scan (.fork 59 deck) 1 7 5 f29368 4 13654 4573 = true := by decide +kernel
theorem part29369 : scan (.fork 59 deck) 1 7 5 f29369 4 14654 4574 = true := by decide +kernel
theorem part1545 : scan (.fork 59 deck) 1 7 6 f1545 3 654 456 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29358
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29360
  · apply takeCell
    · decide +kernel
    · exact part29361
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29364
  · apply takeCell
    · decide +kernel
    · exact part29365
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29367
  · apply takeCell
    · decide +kernel
    · exact part29368
  · apply takeCell
    · decide +kernel
    · exact part29369
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29379 : scan (.fork 59 deck) 1 7 5 f29379 4 5754 4575 = true := by decide +kernel
theorem part29380 : scan (.fork 59 deck) 1 7 5 f29380 4 6754 4576 = true := by decide +kernel
theorem part558241 : scan (.fork 59 deck) 1 7 4 f558241 5 27754 45772 = true := by decide +kernel
theorem part558242 : scan (.fork 59 deck) 1 7 4 f558242 5 37754 45773 = true := by decide +kernel
theorem part558244 : scan (.fork 59 deck) 1 7 4 f558244 5 57754 45775 = true := by decide +kernel
theorem part558246 : scan (.fork 59 deck) 1 7 4 f558246 5 77754 45777 = true := by decide +kernel
theorem part558248 : scan (.fork 59 deck) 1 7 4 f558248 5 97754 45779 = true := by decide +kernel
theorem part29381 : scan (.fork 59 deck) 1 7 5 f29381 4 7754 4577 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part558241
  · apply takeCell
    · decide +kernel
    · exact part558242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part558244
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part558246
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part558248
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part29382 : scan (.fork 59 deck) 1 7 5 f29382 4 8754 4578 = true := by decide +kernel
theorem part29383 : scan (.fork 59 deck) 1 7 5 f29383 4 9754 4579 = true := by decide +kernel
theorem part29384 : scan (.fork 59 deck) 1 7 5 f29384 4 10754 4580 = true := by decide +kernel
theorem part29385 : scan (.fork 59 deck) 1 7 5 f29385 4 11754 4581 = true := by decide +kernel
theorem part29386 : scan (.fork 59 deck) 1 7 5 f29386 4 12754 4582 = true := by decide +kernel
theorem part29387 : scan (.fork 59 deck) 1 7 5 f29387 4 13754 4583 = true := by decide +kernel
theorem part29389 : scan (.fork 59 deck) 1 7 5 f29389 4 15754 4585 = true := by decide +kernel
theorem part29390 : scan (.fork 59 deck) 1 7 5 f29390 4 16754 4586 = true := by decide +kernel
theorem part1546 : scan (.fork 59 deck) 1 7 6 f1546 3 754 457 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29379
  · apply takeCell
    · decide +kernel
    · exact part29380
  · apply takeCell
    · decide +kernel
    · exact part29381
  · apply takeCell
    · decide +kernel
    · exact part29382
  · apply takeCell
    · decide +kernel
    · exact part29383
  · apply takeCell
    · decide +kernel
    · exact part29384
  · apply takeCell
    · decide +kernel
    · exact part29385
  · apply takeCell
    · decide +kernel
    · exact part29386
  · apply takeCell
    · decide +kernel
    · exact part29387
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29389
  · apply takeCell
    · decide +kernel
    · exact part29390
  · decide +kernel
  · decide +kernel

theorem part29400 : scan (.fork 59 deck) 1 7 5 f29400 4 7854 4587 = true := by decide +kernel
theorem part29401 : scan (.fork 59 deck) 1 7 5 f29401 4 8854 4588 = true := by decide +kernel
theorem part29402 : scan (.fork 59 deck) 1 7 5 f29402 4 9854 4589 = true := by decide +kernel
theorem part29403 : scan (.fork 59 deck) 1 7 5 f29403 4 10854 4590 = true := by decide +kernel
theorem part29406 : scan (.fork 59 deck) 1 7 5 f29406 4 13854 4593 = true := by decide +kernel
theorem part29407 : scan (.fork 59 deck) 1 7 5 f29407 4 14854 4594 = true := by decide +kernel
theorem part29408 : scan (.fork 59 deck) 1 7 5 f29408 4 15854 4595 = true := by decide +kernel
theorem part29409 : scan (.fork 59 deck) 1 7 5 f29409 4 16854 4596 = true := by decide +kernel
theorem part29410 : scan (.fork 59 deck) 1 7 5 f29410 4 17854 4597 = true := by decide +kernel
theorem part1547 : scan (.fork 59 deck) 1 7 6 f1547 3 854 458 = true := by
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
    · exact part29400
  · apply takeCell
    · decide +kernel
    · exact part29401
  · apply takeCell
    · decide +kernel
    · exact part29402
  · apply takeCell
    · decide +kernel
    · exact part29403
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29406
  · apply takeCell
    · decide +kernel
    · exact part29407
  · apply takeCell
    · decide +kernel
    · exact part29408
  · apply takeCell
    · decide +kernel
    · exact part29409
  · apply takeCell
    · decide +kernel
    · exact part29410
  · decide +kernel

theorem part29414 : scan (.fork 59 deck) 1 7 5 f29414 4 2954 4592 = true := by decide +kernel
theorem part29417 : scan (.fork 59 deck) 1 7 5 f29417 4 5954 4595 = true := by decide +kernel
theorem part29421 : scan (.fork 59 deck) 1 7 5 f29421 4 9954 4599 = true := by decide +kernel
theorem part29422 : scan (.fork 59 deck) 1 7 5 f29422 4 10954 4600 = true := by decide +kernel
theorem part29423 : scan (.fork 59 deck) 1 7 5 f29423 4 11954 4601 = true := by decide +kernel
theorem part29424 : scan (.fork 59 deck) 1 7 5 f29424 4 12954 4602 = true := by decide +kernel
theorem part29425 : scan (.fork 59 deck) 1 7 5 f29425 4 13954 4603 = true := by decide +kernel
theorem part29427 : scan (.fork 59 deck) 1 7 5 f29427 4 15954 4605 = true := by decide +kernel
theorem part29429 : scan (.fork 59 deck) 1 7 5 f29429 4 17954 4607 = true := by decide +kernel
theorem part1548 : scan (.fork 59 deck) 1 7 6 f1548 3 954 459 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29414
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29417
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29421
  · apply takeCell
    · decide +kernel
    · exact part29422
  · apply takeCell
    · decide +kernel
    · exact part29423
  · apply takeCell
    · decide +kernel
    · exact part29424
  · apply takeCell
    · decide +kernel
    · exact part29425
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29427
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29429
  · decide +kernel

theorem part29439 : scan (.fork 59 deck) 1 7 5 f29439 4 9054 4608 = true := by decide +kernel
theorem part29440 : scan (.fork 59 deck) 1 7 5 f29440 4 10054 4609 = true := by decide +kernel
theorem part29441 : scan (.fork 59 deck) 1 7 5 f29441 4 11054 4610 = true := by decide +kernel
theorem part29445 : scan (.fork 59 deck) 1 7 5 f29445 4 15054 4614 = true := by decide +kernel
theorem part29446 : scan (.fork 59 deck) 1 7 5 f29446 4 16054 4615 = true := by decide +kernel
theorem part29448 : scan (.fork 59 deck) 1 7 5 f29448 4 18054 4617 = true := by decide +kernel
theorem part29449 : scan (.fork 59 deck) 1 7 5 f29449 4 19054 4618 = true := by decide +kernel
theorem part1549 : scan (.fork 59 deck) 1 7 6 f1549 3 1054 460 = true := by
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
    · exact part29439
  · apply takeCell
    · decide +kernel
    · exact part29440
  · apply takeCell
    · decide +kernel
    · exact part29441
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29445
  · apply takeCell
    · decide +kernel
    · exact part29446
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29448
  · apply takeCell
    · decide +kernel
    · exact part29449

theorem part1550 : scan (.fork 59 deck) 1 7 6 f1550 3 1154 461 = true := by decide +kernel
theorem part1552 : scan (.fork 59 deck) 1 7 6 f1552 3 1354 463 = true := by decide +kernel
theorem part1553 : scan (.fork 59 deck) 1 7 6 f1553 3 1454 464 = true := by decide +kernel
theorem part1554 : scan (.fork 59 deck) 1 7 6 f1554 3 1554 465 = true := by decide +kernel
theorem part81 : scan (.fork 59 deck) 1 7 7 f81 2 54 45 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1539
  · apply takeCell
    · decide +kernel
    · exact part1540
  · apply takeCell
    · decide +kernel
    · exact part1541
  · apply takeCell
    · decide +kernel
    · exact part1542
  · apply takeCell
    · decide +kernel
    · exact part1543
  · apply takeCell
    · decide +kernel
    · exact part1544
  · apply takeCell
    · decide +kernel
    · exact part1545
  · apply takeCell
    · decide +kernel
    · exact part1546
  · apply takeCell
    · decide +kernel
    · exact part1547
  · apply takeCell
    · decide +kernel
    · exact part1548
  · apply takeCell
    · decide +kernel
    · exact part1549
  · apply takeCell
    · decide +kernel
    · exact part1550
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1552
  · apply takeCell
    · decide +kernel
    · exact part1553
  · apply takeCell
    · decide +kernel
    · exact part1554
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1558 : scan (.fork 59 deck) 1 7 6 f1558 3 64 460 = true := by decide +kernel
theorem part1559 : scan (.fork 59 deck) 1 7 6 f1559 3 164 461 = true := by decide +kernel
theorem part1560 : scan (.fork 59 deck) 1 7 6 f1560 3 264 462 = true := by decide +kernel
theorem part1562 : scan (.fork 59 deck) 1 7 6 f1562 3 464 464 = true := by decide +kernel
theorem part1563 : scan (.fork 59 deck) 1 7 6 f1563 3 564 465 = true := by decide +kernel
theorem part29720 : scan (.fork 59 deck) 1 7 5 f29720 4 4664 4664 = true := by decide +kernel
theorem part29722 : scan (.fork 59 deck) 1 7 5 f29722 4 6664 4666 = true := by decide +kernel
theorem part29723 : scan (.fork 59 deck) 1 7 5 f29723 4 7664 4667 = true := by decide +kernel
theorem part29724 : scan (.fork 59 deck) 1 7 5 f29724 4 8664 4668 = true := by decide +kernel
theorem part29725 : scan (.fork 59 deck) 1 7 5 f29725 4 9664 4669 = true := by decide +kernel
theorem part1564 : scan (.fork 59 deck) 1 7 6 f1564 3 664 466 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29722
  · apply takeCell
    · decide +kernel
    · exact part29723
  · apply takeCell
    · decide +kernel
    · exact part29724
  · apply takeCell
    · decide +kernel
    · exact part29725
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1565 : scan (.fork 59 deck) 1 7 6 f1565 3 764 467 = true := by decide +kernel
theorem part1566 : scan (.fork 59 deck) 1 7 6 f1566 3 864 468 = true := by decide +kernel
theorem part1567 : scan (.fork 59 deck) 1 7 6 f1567 3 964 469 = true := by decide +kernel
theorem part1568 : scan (.fork 59 deck) 1 7 6 f1568 3 1064 470 = true := by decide +kernel
theorem part1569 : scan (.fork 59 deck) 1 7 6 f1569 3 1164 471 = true := by decide +kernel
theorem part1570 : scan (.fork 59 deck) 1 7 6 f1570 3 1264 472 = true := by decide +kernel
theorem part1572 : scan (.fork 59 deck) 1 7 6 f1572 3 1464 474 = true := by decide +kernel
theorem part1573 : scan (.fork 59 deck) 1 7 6 f1573 3 1564 475 = true := by decide +kernel
theorem part1574 : scan (.fork 59 deck) 1 7 6 f1574 3 1664 476 = true := by decide +kernel
theorem part1575 : scan (.fork 59 deck) 1 7 6 f1575 3 1764 477 = true := by decide +kernel
theorem part1576 : scan (.fork 59 deck) 1 7 6 f1576 3 1864 478 = true := by decide +kernel
theorem part82 : scan (.fork 59 deck) 1 7 7 f82 2 64 46 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1558
  · apply takeCell
    · decide +kernel
    · exact part1559
  · apply takeCell
    · decide +kernel
    · exact part1560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1562
  · apply takeCell
    · decide +kernel
    · exact part1563
  · apply takeCell
    · decide +kernel
    · exact part1564
  · apply takeCell
    · decide +kernel
    · exact part1565
  · apply takeCell
    · decide +kernel
    · exact part1566
  · apply takeCell
    · decide +kernel
    · exact part1567
  · apply takeCell
    · decide +kernel
    · exact part1568
  · apply takeCell
    · decide +kernel
    · exact part1569
  · apply takeCell
    · decide +kernel
    · exact part1570
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1572
  · apply takeCell
    · decide +kernel
    · exact part1573
  · apply takeCell
    · decide +kernel
    · exact part1574
  · apply takeCell
    · decide +kernel
    · exact part1575
  · apply takeCell
    · decide +kernel
    · exact part1576

theorem part1578 : scan (.fork 59 deck) 1 7 6 f1578 3 174 471 = true := by decide +kernel
theorem part1580 : scan (.fork 59 deck) 1 7 6 f1580 3 374 473 = true := by decide +kernel
theorem part1581 : scan (.fork 59 deck) 1 7 6 f1581 3 474 474 = true := by decide +kernel
theorem part1582 : scan (.fork 59 deck) 1 7 6 f1582 3 574 475 = true := by decide +kernel
theorem part1583 : scan (.fork 59 deck) 1 7 6 f1583 3 674 476 = true := by decide +kernel
theorem part1584 : scan (.fork 59 deck) 1 7 6 f1584 3 774 477 = true := by decide +kernel
theorem part30134 : scan (.fork 59 deck) 1 7 5 f30134 4 974 4790 = true := by decide +kernel
theorem part30135 : scan (.fork 59 deck) 1 7 5 f30135 4 1974 4791 = true := by decide +kernel
theorem part30136 : scan (.fork 59 deck) 1 7 5 f30136 4 2974 4792 = true := by decide +kernel
theorem part30139 : scan (.fork 59 deck) 1 7 5 f30139 4 5974 4795 = true := by decide +kernel
theorem part30143 : scan (.fork 59 deck) 1 7 5 f30143 4 9974 4799 = true := by decide +kernel
theorem part1586 : scan (.fork 59 deck) 1 7 6 f1586 3 974 479 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part30134
  · apply takeCell
    · decide +kernel
    · exact part30135
  · apply takeCell
    · decide +kernel
    · exact part30136
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30139
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30143
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1587 : scan (.fork 59 deck) 1 7 6 f1587 3 1074 480 = true := by decide +kernel
theorem part83 : scan (.fork 59 deck) 1 7 7 f83 2 74 47 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1578
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1580
  · apply takeCell
    · decide +kernel
    · exact part1581
  · apply takeCell
    · decide +kernel
    · exact part1582
  · apply takeCell
    · decide +kernel
    · exact part1583
  · apply takeCell
    · decide +kernel
    · exact part1584
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1586
  · apply takeCell
    · decide +kernel
    · exact part1587
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1599 : scan (.fork 59 deck) 1 7 6 f1599 3 384 483 = true := by decide +kernel
theorem part30400 : scan (.fork 59 deck) 1 7 5 f30400 4 484 4840 = true := by decide +kernel
theorem part30401 : scan (.fork 59 deck) 1 7 5 f30401 4 1484 4841 = true := by decide +kernel
theorem part30404 : scan (.fork 59 deck) 1 7 5 f30404 4 4484 4844 = true := by decide +kernel
theorem part30405 : scan (.fork 59 deck) 1 7 5 f30405 4 5484 4845 = true := by decide +kernel
theorem part30409 : scan (.fork 59 deck) 1 7 5 f30409 4 9484 4849 = true := by decide +kernel
theorem part1600 : scan (.fork 59 deck) 1 7 6 f1600 3 484 484 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part30400
  · apply takeCell
    · decide +kernel
    · exact part30401
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30404
  · apply takeCell
    · decide +kernel
    · exact part30405
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30409
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1601 : scan (.fork 59 deck) 1 7 6 f1601 3 584 485 = true := by decide +kernel
theorem part1602 : scan (.fork 59 deck) 1 7 6 f1602 3 684 486 = true := by decide +kernel
theorem part30478 : scan (.fork 59 deck) 1 7 5 f30478 4 2884 4882 = true := by decide +kernel
theorem part30480 : scan (.fork 59 deck) 1 7 5 f30480 4 4884 4884 = true := by decide +kernel
theorem part30481 : scan (.fork 59 deck) 1 7 5 f30481 4 5884 4885 = true := by decide +kernel
theorem part30484 : scan (.fork 59 deck) 1 7 5 f30484 4 8884 4888 = true := by decide +kernel
theorem part30486 : scan (.fork 59 deck) 1 7 5 f30486 4 10884 4890 = true := by decide +kernel
theorem part30492 : scan (.fork 59 deck) 1 7 5 f30492 4 16884 4896 = true := by decide +kernel
theorem part30493 : scan (.fork 59 deck) 1 7 5 f30493 4 17884 4897 = true := by decide +kernel
theorem part1604 : scan (.fork 59 deck) 1 7 6 f1604 3 884 488 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30478
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30480
  · apply takeCell
    · decide +kernel
    · exact part30481
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30484
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30486
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30492
  · apply takeCell
    · decide +kernel
    · exact part30493
  · decide +kernel

theorem part1605 : scan (.fork 59 deck) 1 7 6 f1605 3 984 489 = true := by decide +kernel
theorem part1606 : scan (.fork 59 deck) 1 7 6 f1606 3 1084 490 = true := by decide +kernel
theorem part30558 : scan (.fork 59 deck) 1 7 5 f30558 4 7284 4926 = true := by decide +kernel
theorem part30559 : scan (.fork 59 deck) 1 7 5 f30559 4 8284 4927 = true := by decide +kernel
theorem part30560 : scan (.fork 59 deck) 1 7 5 f30560 4 9284 4928 = true := by decide +kernel
theorem part30564 : scan (.fork 59 deck) 1 7 5 f30564 4 13284 4932 = true := by decide +kernel
theorem part30566 : scan (.fork 59 deck) 1 7 5 f30566 4 15284 4934 = true := by decide +kernel
theorem part30567 : scan (.fork 59 deck) 1 7 5 f30567 4 16284 4935 = true := by decide +kernel
theorem part580800 : scan (.fork 59 deck) 1 7 4 f580800 5 97284 49368 = true := by decide +kernel
theorem part580801 : scan (.fork 59 deck) 1 7 4 f580801 5 107284 49369 = true := by decide +kernel
theorem part580804 : scan (.fork 59 deck) 1 7 4 f580804 5 137284 49372 = true := by decide +kernel
theorem part580808 : scan (.fork 59 deck) 1 7 4 f580808 5 177284 49376 = true := by decide +kernel
theorem part580810 : scan (.fork 59 deck) 1 7 4 f580810 5 197284 49378 = true := by decide +kernel
theorem part30568 : scan (.fork 59 deck) 1 7 5 f30568 4 17284 4936 = true := by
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
    · exact part580800
  · apply takeCell
    · decide +kernel
    · exact part580801
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part580804
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part580808
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part580810

theorem part30569 : scan (.fork 59 deck) 1 7 5 f30569 4 18284 4937 = true := by decide +kernel
theorem part30570 : scan (.fork 59 deck) 1 7 5 f30570 4 19284 4938 = true := by decide +kernel
theorem part1608 : scan (.fork 59 deck) 1 7 6 f1608 3 1284 492 = true := by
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
    · exact part30558
  · apply takeCell
    · decide +kernel
    · exact part30559
  · apply takeCell
    · decide +kernel
    · exact part30560
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30564
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30566
  · apply takeCell
    · decide +kernel
    · exact part30567
  · apply takeCell
    · decide +kernel
    · exact part30568
  · apply takeCell
    · decide +kernel
    · exact part30569
  · apply takeCell
    · decide +kernel
    · exact part30570

theorem part30571 : scan (.fork 59 deck) 1 7 5 f30571 4 1384 4930 = true := by decide +kernel
theorem part30572 : scan (.fork 59 deck) 1 7 5 f30572 4 2384 4931 = true := by decide +kernel
theorem part30576 : scan (.fork 59 deck) 1 7 5 f30576 4 6384 4935 = true := by decide +kernel
theorem part30580 : scan (.fork 59 deck) 1 7 5 f30580 4 10384 4939 = true := by decide +kernel
theorem part30581 : scan (.fork 59 deck) 1 7 5 f30581 4 11384 4940 = true := by decide +kernel
theorem part30583 : scan (.fork 59 deck) 1 7 5 f30583 4 13384 4942 = true := by decide +kernel
theorem part30584 : scan (.fork 59 deck) 1 7 5 f30584 4 14384 4943 = true := by decide +kernel
theorem part30585 : scan (.fork 59 deck) 1 7 5 f30585 4 15384 4944 = true := by decide +kernel
theorem part30586 : scan (.fork 59 deck) 1 7 5 f30586 4 16384 4945 = true := by decide +kernel
theorem part30588 : scan (.fork 59 deck) 1 7 5 f30588 4 18384 4947 = true := by decide +kernel
theorem part1609 : scan (.fork 59 deck) 1 7 6 f1609 3 1384 493 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part30571
  · apply takeCell
    · decide +kernel
    · exact part30572
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30576
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30580
  · apply takeCell
    · decide +kernel
    · exact part30581
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30583
  · apply takeCell
    · decide +kernel
    · exact part30584
  · apply takeCell
    · decide +kernel
    · exact part30585
  · apply takeCell
    · decide +kernel
    · exact part30586
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30588
  · decide +kernel

theorem part1610 : scan (.fork 59 deck) 1 7 6 f1610 3 1484 494 = true := by decide +kernel
theorem part30640 : scan (.fork 59 deck) 1 7 5 f30640 4 13684 4972 = true := by decide +kernel
theorem part30644 : scan (.fork 59 deck) 1 7 5 f30644 4 17684 4976 = true := by decide +kernel
theorem part30645 : scan (.fork 59 deck) 1 7 5 f30645 4 18684 4977 = true := by decide +kernel
theorem part30646 : scan (.fork 59 deck) 1 7 5 f30646 4 19684 4978 = true := by decide +kernel
theorem part1612 : scan (.fork 59 deck) 1 7 6 f1612 3 1684 496 = true := by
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
    · exact part30640
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30644
  · apply takeCell
    · decide +kernel
    · exact part30645
  · apply takeCell
    · decide +kernel
    · exact part30646

theorem part1613 : scan (.fork 59 deck) 1 7 6 f1613 3 1784 497 = true := by decide +kernel
theorem part1614 : scan (.fork 59 deck) 1 7 6 f1614 3 1884 498 = true := by decide +kernel
theorem part84 : scan (.fork 59 deck) 1 7 7 f84 2 84 48 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1599
  · apply takeCell
    · decide +kernel
    · exact part1600
  · apply takeCell
    · decide +kernel
    · exact part1601
  · apply takeCell
    · decide +kernel
    · exact part1602
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1604
  · apply takeCell
    · decide +kernel
    · exact part1605
  · apply takeCell
    · decide +kernel
    · exact part1606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1608
  · apply takeCell
    · decide +kernel
    · exact part1609
  · apply takeCell
    · decide +kernel
    · exact part1610
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1612
  · apply takeCell
    · decide +kernel
    · exact part1613
  · apply takeCell
    · decide +kernel
    · exact part1614

theorem part1615 : scan (.fork 59 deck) 1 7 6 f1615 3 94 490 = true := by decide +kernel
theorem part30705 : scan (.fork 59 deck) 1 7 5 f30705 4 1194 4911 = true := by decide +kernel
theorem part30706 : scan (.fork 59 deck) 1 7 5 f30706 4 2194 4912 = true := by decide +kernel
theorem part30707 : scan (.fork 59 deck) 1 7 5 f30707 4 3194 4913 = true := by decide +kernel
theorem part30710 : scan (.fork 59 deck) 1 7 5 f30710 4 6194 4916 = true := by decide +kernel
theorem part30711 : scan (.fork 59 deck) 1 7 5 f30711 4 7194 4917 = true := by decide +kernel
theorem part30713 : scan (.fork 59 deck) 1 7 5 f30713 4 9194 4919 = true := by decide +kernel
theorem part30714 : scan (.fork 59 deck) 1 7 5 f30714 4 10194 4920 = true := by decide +kernel
theorem part1616 : scan (.fork 59 deck) 1 7 6 f1616 3 194 491 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30705
  · apply takeCell
    · decide +kernel
    · exact part30706
  · apply takeCell
    · decide +kernel
    · exact part30707
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30710
  · apply takeCell
    · decide +kernel
    · exact part30711
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30713
  · apply takeCell
    · decide +kernel
    · exact part30714
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1617 : scan (.fork 59 deck) 1 7 6 f1617 3 294 492 = true := by decide +kernel
theorem part1619 : scan (.fork 59 deck) 1 7 6 f1619 3 494 494 = true := by decide +kernel
theorem part30780 : scan (.fork 59 deck) 1 7 5 f30780 4 594 4950 = true := by decide +kernel
theorem part30781 : scan (.fork 59 deck) 1 7 5 f30781 4 1594 4951 = true := by decide +kernel
theorem part30782 : scan (.fork 59 deck) 1 7 5 f30782 4 2594 4952 = true := by decide +kernel
theorem part30783 : scan (.fork 59 deck) 1 7 5 f30783 4 3594 4953 = true := by decide +kernel
theorem part30785 : scan (.fork 59 deck) 1 7 5 f30785 4 5594 4955 = true := by decide +kernel
theorem part30786 : scan (.fork 59 deck) 1 7 5 f30786 4 6594 4956 = true := by decide +kernel
theorem part1620 : scan (.fork 59 deck) 1 7 6 f1620 3 594 495 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part30780
  · apply takeCell
    · decide +kernel
    · exact part30781
  · apply takeCell
    · decide +kernel
    · exact part30782
  · apply takeCell
    · decide +kernel
    · exact part30783
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30785
  · apply takeCell
    · decide +kernel
    · exact part30786
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part30801 : scan (.fork 59 deck) 1 7 5 f30801 4 2694 4962 = true := by decide +kernel
theorem part30802 : scan (.fork 59 deck) 1 7 5 f30802 4 3694 4963 = true := by decide +kernel
theorem part30803 : scan (.fork 59 deck) 1 7 5 f30803 4 4694 4964 = true := by decide +kernel
theorem part30804 : scan (.fork 59 deck) 1 7 5 f30804 4 5694 4965 = true := by decide +kernel
theorem part30805 : scan (.fork 59 deck) 1 7 5 f30805 4 6694 4966 = true := by decide +kernel
theorem part30806 : scan (.fork 59 deck) 1 7 5 f30806 4 7694 4967 = true := by decide +kernel
theorem part30809 : scan (.fork 59 deck) 1 7 5 f30809 4 10694 4970 = true := by decide +kernel
theorem part1621 : scan (.fork 59 deck) 1 7 6 f1621 3 694 496 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30801
  · apply takeCell
    · decide +kernel
    · exact part30802
  · apply takeCell
    · decide +kernel
    · exact part30803
  · apply takeCell
    · decide +kernel
    · exact part30804
  · apply takeCell
    · decide +kernel
    · exact part30805
  · apply takeCell
    · decide +kernel
    · exact part30806
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30809
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part30820 : scan (.fork 59 deck) 1 7 5 f30820 4 2794 4972 = true := by decide +kernel
theorem part30821 : scan (.fork 59 deck) 1 7 5 f30821 4 3794 4973 = true := by decide +kernel
theorem part30822 : scan (.fork 59 deck) 1 7 5 f30822 4 4794 4974 = true := by decide +kernel
theorem part585639 : scan (.fork 59 deck) 1 7 4 f585639 5 25794 49752 = true := by decide +kernel
theorem part585640 : scan (.fork 59 deck) 1 7 4 f585640 5 35794 49753 = true := by decide +kernel
theorem part585643 : scan (.fork 59 deck) 1 7 4 f585643 5 65794 49756 = true := by decide +kernel
theorem part585644 : scan (.fork 59 deck) 1 7 4 f585644 5 75794 49757 = true := by decide +kernel
theorem part585647 : scan (.fork 59 deck) 1 7 4 f585647 5 105794 49760 = true := by decide +kernel
theorem part30823 : scan (.fork 59 deck) 1 7 5 f30823 4 5794 4975 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part585639
  · apply takeCell
    · decide +kernel
    · exact part585640
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part585643
  · apply takeCell
    · decide +kernel
    · exact part585644
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part585647
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part30824 : scan (.fork 59 deck) 1 7 5 f30824 4 6794 4976 = true := by decide +kernel
theorem part30825 : scan (.fork 59 deck) 1 7 5 f30825 4 7794 4977 = true := by decide +kernel
theorem part30826 : scan (.fork 59 deck) 1 7 5 f30826 4 8794 4978 = true := by decide +kernel
theorem part30827 : scan (.fork 59 deck) 1 7 5 f30827 4 9794 4979 = true := by decide +kernel
theorem part1622 : scan (.fork 59 deck) 1 7 6 f1622 3 794 497 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30820
  · apply takeCell
    · decide +kernel
    · exact part30821
  · apply takeCell
    · decide +kernel
    · exact part30822
  · apply takeCell
    · decide +kernel
    · exact part30823
  · apply takeCell
    · decide +kernel
    · exact part30824
  · apply takeCell
    · decide +kernel
    · exact part30825
  · apply takeCell
    · decide +kernel
    · exact part30826
  · apply takeCell
    · decide +kernel
    · exact part30827
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1623 : scan (.fork 59 deck) 1 7 6 f1623 3 894 498 = true := by decide +kernel
theorem part30861 : scan (.fork 59 deck) 1 7 5 f30861 4 5994 4995 = true := by decide +kernel
theorem part30864 : scan (.fork 59 deck) 1 7 5 f30864 4 8994 4998 = true := by decide +kernel
theorem part30865 : scan (.fork 59 deck) 1 7 5 f30865 4 9994 4999 = true := by decide +kernel
theorem part30866 : scan (.fork 59 deck) 1 7 5 f30866 4 10994 5000 = true := by decide +kernel
theorem part30868 : scan (.fork 59 deck) 1 7 5 f30868 4 12994 5002 = true := by decide +kernel
theorem part30869 : scan (.fork 59 deck) 1 7 5 f30869 4 13994 5003 = true := by decide +kernel
theorem part30870 : scan (.fork 59 deck) 1 7 5 f30870 4 14994 5004 = true := by decide +kernel
theorem part30871 : scan (.fork 59 deck) 1 7 5 f30871 4 15994 5005 = true := by decide +kernel
theorem part30873 : scan (.fork 59 deck) 1 7 5 f30873 4 17994 5007 = true := by decide +kernel
theorem part30874 : scan (.fork 59 deck) 1 7 5 f30874 4 18994 5008 = true := by decide +kernel
theorem part1624 : scan (.fork 59 deck) 1 7 6 f1624 3 994 499 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30861
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30864
  · apply takeCell
    · decide +kernel
    · exact part30865
  · apply takeCell
    · decide +kernel
    · exact part30866
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30868
  · apply takeCell
    · decide +kernel
    · exact part30869
  · apply takeCell
    · decide +kernel
    · exact part30870
  · apply takeCell
    · decide +kernel
    · exact part30871
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30873
  · apply takeCell
    · decide +kernel
    · exact part30874

theorem part30878 : scan (.fork 59 deck) 1 7 5 f30878 4 4094 5003 = true := by decide +kernel
theorem part30882 : scan (.fork 59 deck) 1 7 5 f30882 4 8094 5007 = true := by decide +kernel
theorem part30883 : scan (.fork 59 deck) 1 7 5 f30883 4 9094 5008 = true := by decide +kernel
theorem part30884 : scan (.fork 59 deck) 1 7 5 f30884 4 10094 5009 = true := by decide +kernel
theorem part30885 : scan (.fork 59 deck) 1 7 5 f30885 4 11094 5010 = true := by decide +kernel
theorem part30886 : scan (.fork 59 deck) 1 7 5 f30886 4 12094 5011 = true := by decide +kernel
theorem part30887 : scan (.fork 59 deck) 1 7 5 f30887 4 13094 5012 = true := by decide +kernel
theorem part30888 : scan (.fork 59 deck) 1 7 5 f30888 4 14094 5013 = true := by decide +kernel
theorem part30889 : scan (.fork 59 deck) 1 7 5 f30889 4 15094 5014 = true := by decide +kernel
theorem part30890 : scan (.fork 59 deck) 1 7 5 f30890 4 16094 5015 = true := by decide +kernel
theorem part1625 : scan (.fork 59 deck) 1 7 6 f1625 3 1094 500 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30878
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30882
  · apply takeCell
    · decide +kernel
    · exact part30883
  · apply takeCell
    · decide +kernel
    · exact part30884
  · apply takeCell
    · decide +kernel
    · exact part30885
  · apply takeCell
    · decide +kernel
    · exact part30886
  · apply takeCell
    · decide +kernel
    · exact part30887
  · apply takeCell
    · decide +kernel
    · exact part30888
  · apply takeCell
    · decide +kernel
    · exact part30889
  · apply takeCell
    · decide +kernel
    · exact part30890
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part30894 : scan (.fork 59 deck) 1 7 5 f30894 4 1194 5010 = true := by decide +kernel
theorem part30897 : scan (.fork 59 deck) 1 7 5 f30897 4 4194 5013 = true := by decide +kernel
theorem part30898 : scan (.fork 59 deck) 1 7 5 f30898 4 5194 5014 = true := by decide +kernel
theorem part30902 : scan (.fork 59 deck) 1 7 5 f30902 4 9194 5018 = true := by decide +kernel
theorem part30903 : scan (.fork 59 deck) 1 7 5 f30903 4 10194 5019 = true := by decide +kernel
theorem part30904 : scan (.fork 59 deck) 1 7 5 f30904 4 11194 5020 = true := by decide +kernel
theorem part30905 : scan (.fork 59 deck) 1 7 5 f30905 4 12194 5021 = true := by decide +kernel
theorem part30906 : scan (.fork 59 deck) 1 7 5 f30906 4 13194 5022 = true := by decide +kernel
theorem part30907 : scan (.fork 59 deck) 1 7 5 f30907 4 14194 5023 = true := by decide +kernel
theorem part1626 : scan (.fork 59 deck) 1 7 6 f1626 3 1194 501 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part30894
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30897
  · apply takeCell
    · decide +kernel
    · exact part30898
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30902
  · apply takeCell
    · decide +kernel
    · exact part30903
  · apply takeCell
    · decide +kernel
    · exact part30904
  · apply takeCell
    · decide +kernel
    · exact part30905
  · apply takeCell
    · decide +kernel
    · exact part30906
  · apply takeCell
    · decide +kernel
    · exact part30907
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part30921 : scan (.fork 59 deck) 1 7 5 f30921 4 9294 5028 = true := by decide +kernel
theorem part30922 : scan (.fork 59 deck) 1 7 5 f30922 4 10294 5029 = true := by decide +kernel
theorem part30923 : scan (.fork 59 deck) 1 7 5 f30923 4 11294 5030 = true := by decide +kernel
theorem part30924 : scan (.fork 59 deck) 1 7 5 f30924 4 12294 5031 = true := by decide +kernel
theorem part30925 : scan (.fork 59 deck) 1 7 5 f30925 4 13294 5032 = true := by decide +kernel
theorem part30926 : scan (.fork 59 deck) 1 7 5 f30926 4 14294 5033 = true := by decide +kernel
theorem part1627 : scan (.fork 59 deck) 1 7 6 f1627 3 1294 502 = true := by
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
    · exact part30921
  · apply takeCell
    · decide +kernel
    · exact part30922
  · apply takeCell
    · decide +kernel
    · exact part30923
  · apply takeCell
    · decide +kernel
    · exact part30924
  · apply takeCell
    · decide +kernel
    · exact part30925
  · apply takeCell
    · decide +kernel
    · exact part30926
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part30941 : scan (.fork 59 deck) 1 7 5 f30941 4 10394 5039 = true := by decide +kernel
theorem part30942 : scan (.fork 59 deck) 1 7 5 f30942 4 11394 5040 = true := by decide +kernel
theorem part30945 : scan (.fork 59 deck) 1 7 5 f30945 4 14394 5043 = true := by decide +kernel
theorem part30946 : scan (.fork 59 deck) 1 7 5 f30946 4 15394 5044 = true := by decide +kernel
theorem part1628 : scan (.fork 59 deck) 1 7 6 f1628 3 1394 503 = true := by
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
    · exact part30941
  · apply takeCell
    · decide +kernel
    · exact part30942
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30945
  · apply takeCell
    · decide +kernel
    · exact part30946
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part30953 : scan (.fork 59 deck) 1 7 5 f30953 4 3494 5042 = true := by decide +kernel
theorem part30959 : scan (.fork 59 deck) 1 7 5 f30959 4 9494 5048 = true := by decide +kernel
theorem part30960 : scan (.fork 59 deck) 1 7 5 f30960 4 10494 5049 = true := by decide +kernel
theorem part30961 : scan (.fork 59 deck) 1 7 5 f30961 4 11494 5050 = true := by decide +kernel
theorem part30962 : scan (.fork 59 deck) 1 7 5 f30962 4 12494 5051 = true := by decide +kernel
theorem part30963 : scan (.fork 59 deck) 1 7 5 f30963 4 13494 5052 = true := by decide +kernel
theorem part30964 : scan (.fork 59 deck) 1 7 5 f30964 4 14494 5053 = true := by decide +kernel
theorem part30965 : scan (.fork 59 deck) 1 7 5 f30965 4 15494 5054 = true := by decide +kernel
theorem part30966 : scan (.fork 59 deck) 1 7 5 f30966 4 16494 5055 = true := by decide +kernel
theorem part30968 : scan (.fork 59 deck) 1 7 5 f30968 4 18494 5057 = true := by decide +kernel
theorem part30969 : scan (.fork 59 deck) 1 7 5 f30969 4 19494 5058 = true := by decide +kernel
theorem part1629 : scan (.fork 59 deck) 1 7 6 f1629 3 1494 504 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30953
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30959
  · apply takeCell
    · decide +kernel
    · exact part30960
  · apply takeCell
    · decide +kernel
    · exact part30961
  · apply takeCell
    · decide +kernel
    · exact part30962
  · apply takeCell
    · decide +kernel
    · exact part30963
  · apply takeCell
    · decide +kernel
    · exact part30964
  · apply takeCell
    · decide +kernel
    · exact part30965
  · apply takeCell
    · decide +kernel
    · exact part30966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30968
  · apply takeCell
    · decide +kernel
    · exact part30969

theorem part30970 : scan (.fork 59 deck) 1 7 5 f30970 4 1594 5050 = true := by decide +kernel
theorem part30973 : scan (.fork 59 deck) 1 7 5 f30973 4 4594 5053 = true := by decide +kernel
theorem part30974 : scan (.fork 59 deck) 1 7 5 f30974 4 5594 5054 = true := by decide +kernel
theorem part30976 : scan (.fork 59 deck) 1 7 5 f30976 4 7594 5056 = true := by decide +kernel
theorem part30977 : scan (.fork 59 deck) 1 7 5 f30977 4 8594 5057 = true := by decide +kernel
theorem part30978 : scan (.fork 59 deck) 1 7 5 f30978 4 9594 5058 = true := by decide +kernel
theorem part30979 : scan (.fork 59 deck) 1 7 5 f30979 4 10594 5059 = true := by decide +kernel
theorem part1630 : scan (.fork 59 deck) 1 7 6 f1630 3 1594 505 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part30970
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30973
  · apply takeCell
    · decide +kernel
    · exact part30974
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part30976
  · apply takeCell
    · decide +kernel
    · exact part30977
  · apply takeCell
    · decide +kernel
    · exact part30978
  · apply takeCell
    · decide +kernel
    · exact part30979
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part31021 : scan (.fork 59 deck) 1 7 5 f31021 4 14794 5083 = true := by decide +kernel
theorem part31022 : scan (.fork 59 deck) 1 7 5 f31022 4 15794 5084 = true := by decide +kernel
theorem part31025 : scan (.fork 59 deck) 1 7 5 f31025 4 18794 5087 = true := by decide +kernel
theorem part31026 : scan (.fork 59 deck) 1 7 5 f31026 4 19794 5088 = true := by decide +kernel
theorem part1632 : scan (.fork 59 deck) 1 7 6 f1632 3 1794 507 = true := by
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
    · exact part31021
  · apply takeCell
    · decide +kernel
    · exact part31022
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31025
  · apply takeCell
    · decide +kernel
    · exact part31026

theorem part85 : scan (.fork 59 deck) 1 7 7 f85 2 94 49 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1615
  · apply takeCell
    · decide +kernel
    · exact part1616
  · apply takeCell
    · decide +kernel
    · exact part1617
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1619
  · apply takeCell
    · decide +kernel
    · exact part1620
  · apply takeCell
    · decide +kernel
    · exact part1621
  · apply takeCell
    · decide +kernel
    · exact part1622
  · apply takeCell
    · decide +kernel
    · exact part1623
  · apply takeCell
    · decide +kernel
    · exact part1624
  · apply takeCell
    · decide +kernel
    · exact part1625
  · apply takeCell
    · decide +kernel
    · exact part1626
  · apply takeCell
    · decide +kernel
    · exact part1627
  · apply takeCell
    · decide +kernel
    · exact part1628
  · apply takeCell
    · decide +kernel
    · exact part1629
  · apply takeCell
    · decide +kernel
    · exact part1630
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1632
  · decide +kernel

theorem part31103 : scan (.fork 59 deck) 1 7 5 f31103 4 404 5030 = true := by decide +kernel
theorem part31104 : scan (.fork 59 deck) 1 7 5 f31104 4 1404 5031 = true := by decide +kernel
theorem part31113 : scan (.fork 59 deck) 1 7 5 f31113 4 10404 5040 = true := by decide +kernel
theorem part31115 : scan (.fork 59 deck) 1 7 5 f31115 4 12404 5042 = true := by decide +kernel
theorem part31117 : scan (.fork 59 deck) 1 7 5 f31117 4 14404 5044 = true := by decide +kernel
theorem part31120 : scan (.fork 59 deck) 1 7 5 f31120 4 17404 5047 = true := by decide +kernel
theorem part1637 : scan (.fork 59 deck) 1 7 6 f1637 3 404 503 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part31103
  · apply takeCell
    · decide +kernel
    · exact part31104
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
    · exact part31113
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31115
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31117
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31120
  · decide +kernel

theorem part31124 : scan (.fork 59 deck) 1 7 5 f31124 4 2504 5042 = true := by decide +kernel
theorem part31128 : scan (.fork 59 deck) 1 7 5 f31128 4 6504 5046 = true := by decide +kernel
theorem part31132 : scan (.fork 59 deck) 1 7 5 f31132 4 10504 5050 = true := by decide +kernel
theorem part31134 : scan (.fork 59 deck) 1 7 5 f31134 4 12504 5052 = true := by decide +kernel
theorem part31138 : scan (.fork 59 deck) 1 7 5 f31138 4 16504 5056 = true := by decide +kernel
theorem part31140 : scan (.fork 59 deck) 1 7 5 f31140 4 18504 5058 = true := by decide +kernel
theorem part1638 : scan (.fork 59 deck) 1 7 6 f1638 3 504 504 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31124
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31128
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31132
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31134
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31138
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31140

theorem part1639 : scan (.fork 59 deck) 1 7 6 f1639 3 604 505 = true := by decide +kernel
theorem part31169 : scan (.fork 59 deck) 1 7 5 f31169 4 9704 5069 = true := by decide +kernel
theorem part31170 : scan (.fork 59 deck) 1 7 5 f31170 4 10704 5070 = true := by decide +kernel
theorem part31172 : scan (.fork 59 deck) 1 7 5 f31172 4 12704 5072 = true := by decide +kernel
theorem part1640 : scan (.fork 59 deck) 1 7 6 f1640 3 704 506 = true := by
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
    · exact part31169
  · apply takeCell
    · decide +kernel
    · exact part31170
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31172
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1641 : scan (.fork 59 deck) 1 7 6 f1641 3 804 507 = true := by decide +kernel
theorem part1642 : scan (.fork 59 deck) 1 7 6 f1642 3 904 508 = true := by decide +kernel
theorem part31220 : scan (.fork 59 deck) 1 7 5 f31220 4 4004 5093 = true := by decide +kernel
theorem part31222 : scan (.fork 59 deck) 1 7 5 f31222 4 6004 5095 = true := by decide +kernel
theorem part31223 : scan (.fork 59 deck) 1 7 5 f31223 4 7004 5096 = true := by decide +kernel
theorem part31224 : scan (.fork 59 deck) 1 7 5 f31224 4 8004 5097 = true := by decide +kernel
theorem part31226 : scan (.fork 59 deck) 1 7 5 f31226 4 10004 5099 = true := by decide +kernel
theorem part1643 : scan (.fork 59 deck) 1 7 6 f1643 3 1004 509 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31220
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31222
  · apply takeCell
    · decide +kernel
    · exact part31223
  · apply takeCell
    · decide +kernel
    · exact part31224
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31226
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1644 : scan (.fork 59 deck) 1 7 6 f1644 3 1104 510 = true := by decide +kernel
theorem part1646 : scan (.fork 59 deck) 1 7 6 f1646 3 1304 512 = true := by decide +kernel
theorem part1647 : scan (.fork 59 deck) 1 7 6 f1647 3 1404 513 = true := by decide +kernel
theorem part31321 : scan (.fork 59 deck) 1 7 5 f31321 4 10504 5149 = true := by decide +kernel
theorem part31323 : scan (.fork 59 deck) 1 7 5 f31323 4 12504 5151 = true := by decide +kernel
theorem part31324 : scan (.fork 59 deck) 1 7 5 f31324 4 13504 5152 = true := by decide +kernel
theorem part31325 : scan (.fork 59 deck) 1 7 5 f31325 4 14504 5153 = true := by decide +kernel
theorem part31326 : scan (.fork 59 deck) 1 7 5 f31326 4 15504 5154 = true := by decide +kernel
theorem part31327 : scan (.fork 59 deck) 1 7 5 f31327 4 16504 5155 = true := by decide +kernel
theorem part31329 : scan (.fork 59 deck) 1 7 5 f31329 4 18504 5157 = true := by decide +kernel
theorem part1648 : scan (.fork 59 deck) 1 7 6 f1648 3 1504 514 = true := by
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
    · exact part31321
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31323
  · apply takeCell
    · decide +kernel
    · exact part31324
  · apply takeCell
    · decide +kernel
    · exact part31325
  · apply takeCell
    · decide +kernel
    · exact part31326
  · apply takeCell
    · decide +kernel
    · exact part31327
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31329
  · decide +kernel

theorem part31339 : scan (.fork 59 deck) 1 7 5 f31339 4 9604 5158 = true := by decide +kernel
theorem part31342 : scan (.fork 59 deck) 1 7 5 f31342 4 12604 5161 = true := by decide +kernel
theorem part31345 : scan (.fork 59 deck) 1 7 5 f31345 4 15604 5164 = true := by decide +kernel
theorem part31346 : scan (.fork 59 deck) 1 7 5 f31346 4 16604 5165 = true := by decide +kernel
theorem part31347 : scan (.fork 59 deck) 1 7 5 f31347 4 17604 5166 = true := by decide +kernel
theorem part31348 : scan (.fork 59 deck) 1 7 5 f31348 4 18604 5167 = true := by decide +kernel
theorem part31349 : scan (.fork 59 deck) 1 7 5 f31349 4 19604 5168 = true := by decide +kernel
theorem part1649 : scan (.fork 59 deck) 1 7 6 f1649 3 1604 515 = true := by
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
    · exact part31339
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31342
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31345
  · apply takeCell
    · decide +kernel
    · exact part31346
  · apply takeCell
    · decide +kernel
    · exact part31347
  · apply takeCell
    · decide +kernel
    · exact part31348
  · apply takeCell
    · decide +kernel
    · exact part31349

theorem part31350 : scan (.fork 59 deck) 1 7 5 f31350 4 1704 5160 = true := by decide +kernel
theorem part31351 : scan (.fork 59 deck) 1 7 5 f31351 4 2704 5161 = true := by decide +kernel
theorem part31352 : scan (.fork 59 deck) 1 7 5 f31352 4 3704 5162 = true := by decide +kernel
theorem part31353 : scan (.fork 59 deck) 1 7 5 f31353 4 4704 5163 = true := by decide +kernel
theorem part31355 : scan (.fork 59 deck) 1 7 5 f31355 4 6704 5165 = true := by decide +kernel
theorem part31356 : scan (.fork 59 deck) 1 7 5 f31356 4 7704 5166 = true := by decide +kernel
theorem part31357 : scan (.fork 59 deck) 1 7 5 f31357 4 8704 5167 = true := by decide +kernel
theorem part31358 : scan (.fork 59 deck) 1 7 5 f31358 4 9704 5168 = true := by decide +kernel
theorem part31359 : scan (.fork 59 deck) 1 7 5 f31359 4 10704 5169 = true := by decide +kernel
theorem part1650 : scan (.fork 59 deck) 1 7 6 f1650 3 1704 516 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part31350
  · apply takeCell
    · decide +kernel
    · exact part31351
  · apply takeCell
    · decide +kernel
    · exact part31352
  · apply takeCell
    · decide +kernel
    · exact part31353
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31355
  · apply takeCell
    · decide +kernel
    · exact part31356
  · apply takeCell
    · decide +kernel
    · exact part31357
  · apply takeCell
    · decide +kernel
    · exact part31358
  · apply takeCell
    · decide +kernel
    · exact part31359
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part31389 : scan (.fork 59 deck) 1 7 5 f31389 4 2904 5181 = true := by decide +kernel
theorem part31390 : scan (.fork 59 deck) 1 7 5 f31390 4 3904 5182 = true := by decide +kernel
theorem part31394 : scan (.fork 59 deck) 1 7 5 f31394 4 7904 5186 = true := by decide +kernel
theorem part31398 : scan (.fork 59 deck) 1 7 5 f31398 4 11904 5190 = true := by decide +kernel
theorem part31402 : scan (.fork 59 deck) 1 7 5 f31402 4 15904 5194 = true := by decide +kernel
theorem part31406 : scan (.fork 59 deck) 1 7 5 f31406 4 19904 5198 = true := by decide +kernel
theorem part1652 : scan (.fork 59 deck) 1 7 6 f1652 3 1904 518 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31389
  · apply takeCell
    · decide +kernel
    · exact part31390
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31394
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31398
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31402
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31406

theorem part86 : scan (.fork 59 deck) 1 7 7 f86 2 104 50 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1637
  · apply takeCell
    · decide +kernel
    · exact part1638
  · apply takeCell
    · decide +kernel
    · exact part1639
  · apply takeCell
    · decide +kernel
    · exact part1640
  · apply takeCell
    · decide +kernel
    · exact part1641
  · apply takeCell
    · decide +kernel
    · exact part1642
  · apply takeCell
    · decide +kernel
    · exact part1643
  · apply takeCell
    · decide +kernel
    · exact part1644
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1646
  · apply takeCell
    · decide +kernel
    · exact part1647
  · apply takeCell
    · decide +kernel
    · exact part1648
  · apply takeCell
    · decide +kernel
    · exact part1649
  · apply takeCell
    · decide +kernel
    · exact part1650
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1652

theorem part1656 : scan (.fork 59 deck) 1 7 6 f1656 3 414 513 = true := by decide +kernel
theorem part1659 : scan (.fork 59 deck) 1 7 6 f1659 3 714 516 = true := by decide +kernel
theorem part599260 : scan (.fork 59 deck) 1 7 4 f599260 5 814 51700 = true := by decide +kernel
theorem part599261 : scan (.fork 59 deck) 1 7 4 f599261 5 10814 51701 = true := by decide +kernel
theorem part599264 : scan (.fork 59 deck) 1 7 4 f599264 5 40814 51704 = true := by decide +kernel
theorem part599266 : scan (.fork 59 deck) 1 7 4 f599266 5 60814 51706 = true := by decide +kernel
theorem part599268 : scan (.fork 59 deck) 1 7 4 f599268 5 80814 51708 = true := by decide +kernel
theorem part31540 : scan (.fork 59 deck) 1 7 5 f31540 4 814 5170 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part599260
  · apply takeCell
    · decide +kernel
    · exact part599261
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part599264
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part599266
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part599268
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part31541 : scan (.fork 59 deck) 1 7 5 f31541 4 1814 5171 = true := by decide +kernel
theorem part31542 : scan (.fork 59 deck) 1 7 5 f31542 4 2814 5172 = true := by decide +kernel
theorem part31543 : scan (.fork 59 deck) 1 7 5 f31543 4 3814 5173 = true := by decide +kernel
theorem part31544 : scan (.fork 59 deck) 1 7 5 f31544 4 4814 5174 = true := by decide +kernel
theorem part31545 : scan (.fork 59 deck) 1 7 5 f31545 4 5814 5175 = true := by decide +kernel
theorem part31547 : scan (.fork 59 deck) 1 7 5 f31547 4 7814 5177 = true := by decide +kernel
theorem part1660 : scan (.fork 59 deck) 1 7 6 f1660 3 814 517 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part31540
  · apply takeCell
    · decide +kernel
    · exact part31541
  · apply takeCell
    · decide +kernel
    · exact part31542
  · apply takeCell
    · decide +kernel
    · exact part31543
  · apply takeCell
    · decide +kernel
    · exact part31544
  · apply takeCell
    · decide +kernel
    · exact part31545
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31547
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1661 : scan (.fork 59 deck) 1 7 6 f1661 3 914 518 = true := by decide +kernel
theorem part31579 : scan (.fork 59 deck) 1 7 5 f31579 4 2014 5191 = true := by decide +kernel
theorem part31580 : scan (.fork 59 deck) 1 7 5 f31580 4 3014 5192 = true := by decide +kernel
theorem part31581 : scan (.fork 59 deck) 1 7 5 f31581 4 4014 5193 = true := by decide +kernel
theorem part31583 : scan (.fork 59 deck) 1 7 5 f31583 4 6014 5195 = true := by decide +kernel
theorem part31584 : scan (.fork 59 deck) 1 7 5 f31584 4 7014 5196 = true := by decide +kernel
theorem part31585 : scan (.fork 59 deck) 1 7 5 f31585 4 8014 5197 = true := by decide +kernel
theorem part31586 : scan (.fork 59 deck) 1 7 5 f31586 4 9014 5198 = true := by decide +kernel
theorem part31587 : scan (.fork 59 deck) 1 7 5 f31587 4 10014 5199 = true := by decide +kernel
theorem part31588 : scan (.fork 59 deck) 1 7 5 f31588 4 11014 5200 = true := by decide +kernel
theorem part31589 : scan (.fork 59 deck) 1 7 5 f31589 4 12014 5201 = true := by decide +kernel
theorem part31590 : scan (.fork 59 deck) 1 7 5 f31590 4 13014 5202 = true := by decide +kernel
theorem part1662 : scan (.fork 59 deck) 1 7 6 f1662 3 1014 519 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31579
  · apply takeCell
    · decide +kernel
    · exact part31580
  · apply takeCell
    · decide +kernel
    · exact part31581
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31583
  · apply takeCell
    · decide +kernel
    · exact part31584
  · apply takeCell
    · decide +kernel
    · exact part31585
  · apply takeCell
    · decide +kernel
    · exact part31586
  · apply takeCell
    · decide +kernel
    · exact part31587
  · apply takeCell
    · decide +kernel
    · exact part31588
  · apply takeCell
    · decide +kernel
    · exact part31589
  · apply takeCell
    · decide +kernel
    · exact part31590
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part31599 : scan (.fork 59 deck) 1 7 5 f31599 4 3114 5202 = true := by decide +kernel
theorem part31600 : scan (.fork 59 deck) 1 7 5 f31600 4 4114 5203 = true := by decide +kernel
theorem part31601 : scan (.fork 59 deck) 1 7 5 f31601 4 5114 5204 = true := by decide +kernel
theorem part31603 : scan (.fork 59 deck) 1 7 5 f31603 4 7114 5206 = true := by decide +kernel
theorem part31604 : scan (.fork 59 deck) 1 7 5 f31604 4 8114 5207 = true := by decide +kernel
theorem part31605 : scan (.fork 59 deck) 1 7 5 f31605 4 9114 5208 = true := by decide +kernel
theorem part31606 : scan (.fork 59 deck) 1 7 5 f31606 4 10114 5209 = true := by decide +kernel
theorem part31607 : scan (.fork 59 deck) 1 7 5 f31607 4 11114 5210 = true := by decide +kernel
theorem part31608 : scan (.fork 59 deck) 1 7 5 f31608 4 12114 5211 = true := by decide +kernel
theorem part31609 : scan (.fork 59 deck) 1 7 5 f31609 4 13114 5212 = true := by decide +kernel
theorem part31610 : scan (.fork 59 deck) 1 7 5 f31610 4 14114 5213 = true := by decide +kernel
theorem part1663 : scan (.fork 59 deck) 1 7 6 f1663 3 1114 520 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31599
  · apply takeCell
    · decide +kernel
    · exact part31600
  · apply takeCell
    · decide +kernel
    · exact part31601
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31603
  · apply takeCell
    · decide +kernel
    · exact part31604
  · apply takeCell
    · decide +kernel
    · exact part31605
  · apply takeCell
    · decide +kernel
    · exact part31606
  · apply takeCell
    · decide +kernel
    · exact part31607
  · apply takeCell
    · decide +kernel
    · exact part31608
  · apply takeCell
    · decide +kernel
    · exact part31609
  · apply takeCell
    · decide +kernel
    · exact part31610
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part31619 : scan (.fork 59 deck) 1 7 5 f31619 4 4214 5213 = true := by decide +kernel
theorem part31620 : scan (.fork 59 deck) 1 7 5 f31620 4 5214 5214 = true := by decide +kernel
theorem part31622 : scan (.fork 59 deck) 1 7 5 f31622 4 7214 5216 = true := by decide +kernel
theorem part31624 : scan (.fork 59 deck) 1 7 5 f31624 4 9214 5218 = true := by decide +kernel
theorem part31625 : scan (.fork 59 deck) 1 7 5 f31625 4 10214 5219 = true := by decide +kernel
theorem part31626 : scan (.fork 59 deck) 1 7 5 f31626 4 11214 5220 = true := by decide +kernel
theorem part31627 : scan (.fork 59 deck) 1 7 5 f31627 4 12214 5221 = true := by decide +kernel
theorem part31628 : scan (.fork 59 deck) 1 7 5 f31628 4 13214 5222 = true := by decide +kernel
theorem part31629 : scan (.fork 59 deck) 1 7 5 f31629 4 14214 5223 = true := by decide +kernel
theorem part31630 : scan (.fork 59 deck) 1 7 5 f31630 4 15214 5224 = true := by decide +kernel
theorem part1664 : scan (.fork 59 deck) 1 7 6 f1664 3 1214 521 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31619
  · apply takeCell
    · decide +kernel
    · exact part31620
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31622
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31624
  · apply takeCell
    · decide +kernel
    · exact part31625
  · apply takeCell
    · decide +kernel
    · exact part31626
  · apply takeCell
    · decide +kernel
    · exact part31627
  · apply takeCell
    · decide +kernel
    · exact part31628
  · apply takeCell
    · decide +kernel
    · exact part31629
  · apply takeCell
    · decide +kernel
    · exact part31630
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1665 : scan (.fork 59 deck) 1 7 6 f1665 3 1314 522 = true := by decide +kernel
theorem part31659 : scan (.fork 59 deck) 1 7 5 f31659 4 6414 5235 = true := by decide +kernel
theorem part31660 : scan (.fork 59 deck) 1 7 5 f31660 4 7414 5236 = true := by decide +kernel
theorem part31661 : scan (.fork 59 deck) 1 7 5 f31661 4 8414 5237 = true := by decide +kernel
theorem part31662 : scan (.fork 59 deck) 1 7 5 f31662 4 9414 5238 = true := by decide +kernel
theorem part31663 : scan (.fork 59 deck) 1 7 5 f31663 4 10414 5239 = true := by decide +kernel
theorem part31664 : scan (.fork 59 deck) 1 7 5 f31664 4 11414 5240 = true := by decide +kernel
theorem part31665 : scan (.fork 59 deck) 1 7 5 f31665 4 12414 5241 = true := by decide +kernel
theorem part31667 : scan (.fork 59 deck) 1 7 5 f31667 4 14414 5243 = true := by decide +kernel
theorem part31668 : scan (.fork 59 deck) 1 7 5 f31668 4 15414 5244 = true := by decide +kernel
theorem part31670 : scan (.fork 59 deck) 1 7 5 f31670 4 17414 5246 = true := by decide +kernel
theorem part1666 : scan (.fork 59 deck) 1 7 6 f1666 3 1414 523 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31659
  · apply takeCell
    · decide +kernel
    · exact part31660
  · apply takeCell
    · decide +kernel
    · exact part31661
  · apply takeCell
    · decide +kernel
    · exact part31662
  · apply takeCell
    · decide +kernel
    · exact part31663
  · apply takeCell
    · decide +kernel
    · exact part31664
  · apply takeCell
    · decide +kernel
    · exact part31665
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31667
  · apply takeCell
    · decide +kernel
    · exact part31668
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31670
  · decide +kernel
  · decide +kernel

theorem part1668 : scan (.fork 59 deck) 1 7 6 f1668 3 1614 525 = true := by decide +kernel
theorem part87 : scan (.fork 59 deck) 1 7 7 f87 2 114 51 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1656
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1659
  · apply takeCell
    · decide +kernel
    · exact part1660
  · apply takeCell
    · decide +kernel
    · exact part1661
  · apply takeCell
    · decide +kernel
    · exact part1662
  · apply takeCell
    · decide +kernel
    · exact part1663
  · apply takeCell
    · decide +kernel
    · exact part1664
  · apply takeCell
    · decide +kernel
    · exact part1665
  · apply takeCell
    · decide +kernel
    · exact part1666
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1668
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part31882 : scan (.fork 59 deck) 1 7 5 f31882 4 724 5260 = true := by decide +kernel
theorem part31886 : scan (.fork 59 deck) 1 7 5 f31886 4 4724 5264 = true := by decide +kernel
theorem part31888 : scan (.fork 59 deck) 1 7 5 f31888 4 6724 5266 = true := by decide +kernel
theorem part31890 : scan (.fork 59 deck) 1 7 5 f31890 4 8724 5268 = true := by decide +kernel
theorem part31892 : scan (.fork 59 deck) 1 7 5 f31892 4 10724 5270 = true := by decide +kernel
theorem part31900 : scan (.fork 59 deck) 1 7 5 f31900 4 18724 5278 = true := by decide +kernel
theorem part1678 : scan (.fork 59 deck) 1 7 6 f1678 3 724 526 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part31882
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31886
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31888
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31890
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31892
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31900

theorem part31906 : scan (.fork 59 deck) 1 7 5 f31906 4 5824 5275 = true := by decide +kernel
theorem part31908 : scan (.fork 59 deck) 1 7 5 f31908 4 7824 5277 = true := by decide +kernel
theorem part31910 : scan (.fork 59 deck) 1 7 5 f31910 4 9824 5279 = true := by decide +kernel
theorem part31911 : scan (.fork 59 deck) 1 7 5 f31911 4 10824 5280 = true := by decide +kernel
theorem part31912 : scan (.fork 59 deck) 1 7 5 f31912 4 11824 5281 = true := by decide +kernel
theorem part31913 : scan (.fork 59 deck) 1 7 5 f31913 4 12824 5282 = true := by decide +kernel
theorem part31916 : scan (.fork 59 deck) 1 7 5 f31916 4 15824 5285 = true := by decide +kernel
theorem part31919 : scan (.fork 59 deck) 1 7 5 f31919 4 18824 5288 = true := by decide +kernel
theorem part1679 : scan (.fork 59 deck) 1 7 6 f1679 3 824 527 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31906
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31908
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31910
  · apply takeCell
    · decide +kernel
    · exact part31911
  · apply takeCell
    · decide +kernel
    · exact part31912
  · apply takeCell
    · decide +kernel
    · exact part31913
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31916
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31919

theorem part606480 : scan (.fork 59 deck) 1 7 4 f606480 5 924 52800 = true := by decide +kernel
theorem part606487 : scan (.fork 59 deck) 1 7 4 f606487 5 70924 52807 = true := by decide +kernel
theorem part606488 : scan (.fork 59 deck) 1 7 4 f606488 5 80924 52808 = true := by decide +kernel
theorem part606492 : scan (.fork 59 deck) 1 7 4 f606492 5 120924 52812 = true := by decide +kernel
theorem part606497 : scan (.fork 59 deck) 1 7 4 f606497 5 170924 52817 = true := by decide +kernel
theorem part606498 : scan (.fork 59 deck) 1 7 4 f606498 5 180924 52818 = true := by decide +kernel
theorem part31920 : scan (.fork 59 deck) 1 7 5 f31920 4 924 5280 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part606480
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part606487
  · apply takeCell
    · decide +kernel
    · exact part606488
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part606492
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part606497
  · apply takeCell
    · decide +kernel
    · exact part606498

theorem part31921 : scan (.fork 59 deck) 1 7 5 f31921 4 1924 5281 = true := by decide +kernel
theorem part31922 : scan (.fork 59 deck) 1 7 5 f31922 4 2924 5282 = true := by decide +kernel
theorem part31923 : scan (.fork 59 deck) 1 7 5 f31923 4 3924 5283 = true := by decide +kernel
theorem part606560 : scan (.fork 59 deck) 1 7 4 f606560 5 44924 52844 = true := by decide +kernel
theorem part606564 : scan (.fork 59 deck) 1 7 4 f606564 5 84924 52848 = true := by decide +kernel
theorem part606565 : scan (.fork 59 deck) 1 7 4 f606565 5 94924 52849 = true := by decide +kernel
theorem part606566 : scan (.fork 59 deck) 1 7 4 f606566 5 104924 52850 = true := by decide +kernel
theorem part606568 : scan (.fork 59 deck) 1 7 4 f606568 5 124924 52852 = true := by decide +kernel
theorem part606569 : scan (.fork 59 deck) 1 7 4 f606569 5 134924 52853 = true := by decide +kernel
theorem part606570 : scan (.fork 59 deck) 1 7 4 f606570 5 144924 52854 = true := by decide +kernel
theorem part606573 : scan (.fork 59 deck) 1 7 4 f606573 5 174924 52857 = true := by decide +kernel
theorem part31924 : scan (.fork 59 deck) 1 7 5 f31924 4 4924 5284 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part606560
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part606564
  · apply takeCell
    · decide +kernel
    · exact part606565
  · apply takeCell
    · decide +kernel
    · exact part606566
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part606568
  · apply takeCell
    · decide +kernel
    · exact part606569
  · apply takeCell
    · decide +kernel
    · exact part606570
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part606573
  · decide +kernel

theorem part31925 : scan (.fork 59 deck) 1 7 5 f31925 4 5924 5285 = true := by decide +kernel
theorem part31926 : scan (.fork 59 deck) 1 7 5 f31926 4 6924 5286 = true := by decide +kernel
theorem part31927 : scan (.fork 59 deck) 1 7 5 f31927 4 7924 5287 = true := by decide +kernel
theorem part31928 : scan (.fork 59 deck) 1 7 5 f31928 4 8924 5288 = true := by decide +kernel
theorem part31929 : scan (.fork 59 deck) 1 7 5 f31929 4 9924 5289 = true := by decide +kernel
theorem part31930 : scan (.fork 59 deck) 1 7 5 f31930 4 10924 5290 = true := by decide +kernel
theorem part31932 : scan (.fork 59 deck) 1 7 5 f31932 4 12924 5292 = true := by decide +kernel
theorem part31937 : scan (.fork 59 deck) 1 7 5 f31937 4 17924 5297 = true := by decide +kernel
theorem part31938 : scan (.fork 59 deck) 1 7 5 f31938 4 18924 5298 = true := by decide +kernel
theorem part1680 : scan (.fork 59 deck) 1 7 6 f1680 3 924 528 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part31920
  · apply takeCell
    · decide +kernel
    · exact part31921
  · apply takeCell
    · decide +kernel
    · exact part31922
  · apply takeCell
    · decide +kernel
    · exact part31923
  · apply takeCell
    · decide +kernel
    · exact part31924
  · apply takeCell
    · decide +kernel
    · exact part31925
  · apply takeCell
    · decide +kernel
    · exact part31926
  · apply takeCell
    · decide +kernel
    · exact part31927
  · apply takeCell
    · decide +kernel
    · exact part31928
  · apply takeCell
    · decide +kernel
    · exact part31929
  · apply takeCell
    · decide +kernel
    · exact part31930
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31932
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31937
  · apply takeCell
    · decide +kernel
    · exact part31938

theorem part31940 : scan (.fork 59 deck) 1 7 5 f31940 4 2024 5291 = true := by decide +kernel
theorem part31941 : scan (.fork 59 deck) 1 7 5 f31941 4 3024 5292 = true := by decide +kernel
theorem part31942 : scan (.fork 59 deck) 1 7 5 f31942 4 4024 5293 = true := by decide +kernel
theorem part31944 : scan (.fork 59 deck) 1 7 5 f31944 4 6024 5295 = true := by decide +kernel
theorem part31945 : scan (.fork 59 deck) 1 7 5 f31945 4 7024 5296 = true := by decide +kernel
theorem part31946 : scan (.fork 59 deck) 1 7 5 f31946 4 8024 5297 = true := by decide +kernel
theorem part31947 : scan (.fork 59 deck) 1 7 5 f31947 4 9024 5298 = true := by decide +kernel
theorem part31948 : scan (.fork 59 deck) 1 7 5 f31948 4 10024 5299 = true := by decide +kernel
theorem part31949 : scan (.fork 59 deck) 1 7 5 f31949 4 11024 5300 = true := by decide +kernel
theorem part31950 : scan (.fork 59 deck) 1 7 5 f31950 4 12024 5301 = true := by decide +kernel
theorem part31952 : scan (.fork 59 deck) 1 7 5 f31952 4 14024 5303 = true := by decide +kernel
theorem part31953 : scan (.fork 59 deck) 1 7 5 f31953 4 15024 5304 = true := by decide +kernel
theorem part31954 : scan (.fork 59 deck) 1 7 5 f31954 4 16024 5305 = true := by decide +kernel
theorem part31956 : scan (.fork 59 deck) 1 7 5 f31956 4 18024 5307 = true := by decide +kernel
theorem part1681 : scan (.fork 59 deck) 1 7 6 f1681 3 1024 529 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31940
  · apply takeCell
    · decide +kernel
    · exact part31941
  · apply takeCell
    · decide +kernel
    · exact part31942
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31944
  · apply takeCell
    · decide +kernel
    · exact part31945
  · apply takeCell
    · decide +kernel
    · exact part31946
  · apply takeCell
    · decide +kernel
    · exact part31947
  · apply takeCell
    · decide +kernel
    · exact part31948
  · apply takeCell
    · decide +kernel
    · exact part31949
  · apply takeCell
    · decide +kernel
    · exact part31950
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31952
  · apply takeCell
    · decide +kernel
    · exact part31953
  · apply takeCell
    · decide +kernel
    · exact part31954
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31956
  · decide +kernel

theorem part1682 : scan (.fork 59 deck) 1 7 6 f1682 3 1124 530 = true := by decide +kernel
theorem part31981 : scan (.fork 59 deck) 1 7 5 f31981 4 5224 5314 = true := by decide +kernel
theorem part31986 : scan (.fork 59 deck) 1 7 5 f31986 4 10224 5319 = true := by decide +kernel
theorem part31989 : scan (.fork 59 deck) 1 7 5 f31989 4 13224 5322 = true := by decide +kernel
theorem part31990 : scan (.fork 59 deck) 1 7 5 f31990 4 14224 5323 = true := by decide +kernel
theorem part1683 : scan (.fork 59 deck) 1 7 6 f1683 3 1224 531 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31981
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31986
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31989
  · apply takeCell
    · decide +kernel
    · exact part31990
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part31998 : scan (.fork 59 deck) 1 7 5 f31998 4 3324 5322 = true := by decide +kernel
theorem part31999 : scan (.fork 59 deck) 1 7 5 f31999 4 4324 5323 = true := by decide +kernel
theorem part32000 : scan (.fork 59 deck) 1 7 5 f32000 4 5324 5324 = true := by decide +kernel
theorem part32001 : scan (.fork 59 deck) 1 7 5 f32001 4 6324 5325 = true := by decide +kernel
theorem part32003 : scan (.fork 59 deck) 1 7 5 f32003 4 8324 5327 = true := by decide +kernel
theorem part32004 : scan (.fork 59 deck) 1 7 5 f32004 4 9324 5328 = true := by decide +kernel
theorem part32005 : scan (.fork 59 deck) 1 7 5 f32005 4 10324 5329 = true := by decide +kernel
theorem part32006 : scan (.fork 59 deck) 1 7 5 f32006 4 11324 5330 = true := by decide +kernel
theorem part32007 : scan (.fork 59 deck) 1 7 5 f32007 4 12324 5331 = true := by decide +kernel
theorem part608161 : scan (.fork 59 deck) 1 7 4 f608161 5 103324 53329 = true := by decide +kernel
theorem part608164 : scan (.fork 59 deck) 1 7 4 f608164 5 133324 53332 = true := by decide +kernel
theorem part608166 : scan (.fork 59 deck) 1 7 4 f608166 5 153324 53334 = true := by decide +kernel
theorem part608168 : scan (.fork 59 deck) 1 7 4 f608168 5 173324 53336 = true := by decide +kernel
theorem part608169 : scan (.fork 59 deck) 1 7 4 f608169 5 183324 53337 = true := by decide +kernel
theorem part32008 : scan (.fork 59 deck) 1 7 5 f32008 4 13324 5332 = true := by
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
    · exact part608161
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part608164
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part608166
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part608168
  · apply takeCell
    · decide +kernel
    · exact part608169
  · decide +kernel

theorem part32009 : scan (.fork 59 deck) 1 7 5 f32009 4 14324 5333 = true := by decide +kernel
theorem part32010 : scan (.fork 59 deck) 1 7 5 f32010 4 15324 5334 = true := by decide +kernel
theorem part32012 : scan (.fork 59 deck) 1 7 5 f32012 4 17324 5336 = true := by decide +kernel
theorem part32013 : scan (.fork 59 deck) 1 7 5 f32013 4 18324 5337 = true := by decide +kernel
theorem part1684 : scan (.fork 59 deck) 1 7 6 f1684 3 1324 532 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31998
  · apply takeCell
    · decide +kernel
    · exact part31999
  · apply takeCell
    · decide +kernel
    · exact part32000
  · apply takeCell
    · decide +kernel
    · exact part32001
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32003
  · apply takeCell
    · decide +kernel
    · exact part32004
  · apply takeCell
    · decide +kernel
    · exact part32005
  · apply takeCell
    · decide +kernel
    · exact part32006
  · apply takeCell
    · decide +kernel
    · exact part32007
  · apply takeCell
    · decide +kernel
    · exact part32008
  · apply takeCell
    · decide +kernel
    · exact part32009
  · apply takeCell
    · decide +kernel
    · exact part32010
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32012
  · apply takeCell
    · decide +kernel
    · exact part32013
  · decide +kernel

theorem part32016 : scan (.fork 59 deck) 1 7 5 f32016 4 2424 5331 = true := by decide +kernel
theorem part32020 : scan (.fork 59 deck) 1 7 5 f32020 4 6424 5335 = true := by decide +kernel
theorem part32021 : scan (.fork 59 deck) 1 7 5 f32021 4 7424 5336 = true := by decide +kernel
theorem part32024 : scan (.fork 59 deck) 1 7 5 f32024 4 10424 5339 = true := by decide +kernel
theorem part32025 : scan (.fork 59 deck) 1 7 5 f32025 4 11424 5340 = true := by decide +kernel
theorem part32028 : scan (.fork 59 deck) 1 7 5 f32028 4 14424 5343 = true := by decide +kernel
theorem part32029 : scan (.fork 59 deck) 1 7 5 f32029 4 15424 5344 = true := by decide +kernel
theorem part32030 : scan (.fork 59 deck) 1 7 5 f32030 4 16424 5345 = true := by decide +kernel
theorem part32032 : scan (.fork 59 deck) 1 7 5 f32032 4 18424 5347 = true := by decide +kernel
theorem part1685 : scan (.fork 59 deck) 1 7 6 f1685 3 1424 533 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32016
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32020
  · apply takeCell
    · decide +kernel
    · exact part32021
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32024
  · apply takeCell
    · decide +kernel
    · exact part32025
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32028
  · apply takeCell
    · decide +kernel
    · exact part32029
  · apply takeCell
    · decide +kernel
    · exact part32030
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32032
  · decide +kernel

theorem part32035 : scan (.fork 59 deck) 1 7 5 f32035 4 2524 5341 = true := by decide +kernel
theorem part608684 : scan (.fork 59 deck) 1 7 4 f608684 5 3524 53420 = true := by decide +kernel
theorem part608686 : scan (.fork 59 deck) 1 7 4 f608686 5 23524 53422 = true := by decide +kernel
theorem part608687 : scan (.fork 59 deck) 1 7 4 f608687 5 33524 53423 = true := by decide +kernel
theorem part608688 : scan (.fork 59 deck) 1 7 4 f608688 5 43524 53424 = true := by decide +kernel
theorem part608690 : scan (.fork 59 deck) 1 7 4 f608690 5 63524 53426 = true := by decide +kernel
theorem part608691 : scan (.fork 59 deck) 1 7 4 f608691 5 73524 53427 = true := by decide +kernel
theorem part608696 : scan (.fork 59 deck) 1 7 4 f608696 5 123524 53432 = true := by decide +kernel
theorem part32036 : scan (.fork 59 deck) 1 7 5 f32036 4 3524 5342 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part608684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part608686
  · apply takeCell
    · decide +kernel
    · exact part608687
  · apply takeCell
    · decide +kernel
    · exact part608688
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part608690
  · apply takeCell
    · decide +kernel
    · exact part608691
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part608696
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part32037 : scan (.fork 59 deck) 1 7 5 f32037 4 4524 5343 = true := by decide +kernel
theorem part32038 : scan (.fork 59 deck) 1 7 5 f32038 4 5524 5344 = true := by decide +kernel
theorem part32043 : scan (.fork 59 deck) 1 7 5 f32043 4 10524 5349 = true := by decide +kernel
theorem part32052 : scan (.fork 59 deck) 1 7 5 f32052 4 19524 5358 = true := by decide +kernel
theorem part1686 : scan (.fork 59 deck) 1 7 6 f1686 3 1524 534 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32035
  · apply takeCell
    · decide +kernel
    · exact part32036
  · apply takeCell
    · decide +kernel
    · exact part32037
  · apply takeCell
    · decide +kernel
    · exact part32038
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32043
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
    · exact part32052

theorem part32060 : scan (.fork 59 deck) 1 7 5 f32060 4 8624 5357 = true := by decide +kernel
theorem part32062 : scan (.fork 59 deck) 1 7 5 f32062 4 10624 5359 = true := by decide +kernel
theorem part32064 : scan (.fork 59 deck) 1 7 5 f32064 4 12624 5361 = true := by decide +kernel
theorem part32065 : scan (.fork 59 deck) 1 7 5 f32065 4 13624 5362 = true := by decide +kernel
theorem part32066 : scan (.fork 59 deck) 1 7 5 f32066 4 14624 5363 = true := by decide +kernel
theorem part32067 : scan (.fork 59 deck) 1 7 5 f32067 4 15624 5364 = true := by decide +kernel
theorem part32069 : scan (.fork 59 deck) 1 7 5 f32069 4 17624 5366 = true := by decide +kernel
theorem part1687 : scan (.fork 59 deck) 1 7 6 f1687 3 1624 535 = true := by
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
    · exact part32060
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32062
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32064
  · apply takeCell
    · decide +kernel
    · exact part32065
  · apply takeCell
    · decide +kernel
    · exact part32066
  · apply takeCell
    · decide +kernel
    · exact part32067
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32069
  · decide +kernel
  · decide +kernel

theorem part32078 : scan (.fork 59 deck) 1 7 5 f32078 4 7724 5366 = true := by decide +kernel
theorem part32079 : scan (.fork 59 deck) 1 7 5 f32079 4 8724 5367 = true := by decide +kernel
theorem part32080 : scan (.fork 59 deck) 1 7 5 f32080 4 9724 5368 = true := by decide +kernel
theorem part32081 : scan (.fork 59 deck) 1 7 5 f32081 4 10724 5369 = true := by decide +kernel
theorem part32084 : scan (.fork 59 deck) 1 7 5 f32084 4 13724 5372 = true := by decide +kernel
theorem part32085 : scan (.fork 59 deck) 1 7 5 f32085 4 14724 5373 = true := by decide +kernel
theorem part32086 : scan (.fork 59 deck) 1 7 5 f32086 4 15724 5374 = true := by decide +kernel
theorem part32087 : scan (.fork 59 deck) 1 7 5 f32087 4 16724 5375 = true := by decide +kernel
theorem part32088 : scan (.fork 59 deck) 1 7 5 f32088 4 17724 5376 = true := by decide +kernel
theorem part32089 : scan (.fork 59 deck) 1 7 5 f32089 4 18724 5377 = true := by decide +kernel
theorem part1688 : scan (.fork 59 deck) 1 7 6 f1688 3 1724 536 = true := by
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
    · exact part32078
  · apply takeCell
    · decide +kernel
    · exact part32079
  · apply takeCell
    · decide +kernel
    · exact part32080
  · apply takeCell
    · decide +kernel
    · exact part32081
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32084
  · apply takeCell
    · decide +kernel
    · exact part32085
  · apply takeCell
    · decide +kernel
    · exact part32086
  · apply takeCell
    · decide +kernel
    · exact part32087
  · apply takeCell
    · decide +kernel
    · exact part32088
  · apply takeCell
    · decide +kernel
    · exact part32089
  · decide +kernel

theorem part32091 : scan (.fork 59 deck) 1 7 5 f32091 4 1824 5370 = true := by decide +kernel
theorem part32095 : scan (.fork 59 deck) 1 7 5 f32095 4 5824 5374 = true := by decide +kernel
theorem part609829 : scan (.fork 59 deck) 1 7 4 f609829 5 56824 53755 = true := by decide +kernel
theorem part609830 : scan (.fork 59 deck) 1 7 4 f609830 5 66824 53756 = true := by decide +kernel
theorem part609834 : scan (.fork 59 deck) 1 7 4 f609834 5 106824 53760 = true := by decide +kernel
theorem part609838 : scan (.fork 59 deck) 1 7 4 f609838 5 146824 53764 = true := by decide +kernel
theorem part609842 : scan (.fork 59 deck) 1 7 4 f609842 5 186824 53768 = true := by decide +kernel
theorem part32096 : scan (.fork 59 deck) 1 7 5 f32096 4 6824 5375 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part609829
  · apply takeCell
    · decide +kernel
    · exact part609830
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part609834
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part609838
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part609842

theorem part32099 : scan (.fork 59 deck) 1 7 5 f32099 4 9824 5378 = true := by decide +kernel
theorem part32100 : scan (.fork 59 deck) 1 7 5 f32100 4 10824 5379 = true := by decide +kernel
theorem part32101 : scan (.fork 59 deck) 1 7 5 f32101 4 11824 5380 = true := by decide +kernel
theorem part32104 : scan (.fork 59 deck) 1 7 5 f32104 4 14824 5383 = true := by decide +kernel
theorem part32105 : scan (.fork 59 deck) 1 7 5 f32105 4 15824 5384 = true := by decide +kernel
theorem part32108 : scan (.fork 59 deck) 1 7 5 f32108 4 18824 5387 = true := by decide +kernel
theorem part32109 : scan (.fork 59 deck) 1 7 5 f32109 4 19824 5388 = true := by decide +kernel
theorem part1689 : scan (.fork 59 deck) 1 7 6 f1689 3 1824 537 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part32091
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32095
  · apply takeCell
    · decide +kernel
    · exact part32096
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32099
  · apply takeCell
    · decide +kernel
    · exact part32100
  · apply takeCell
    · decide +kernel
    · exact part32101
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32104
  · apply takeCell
    · decide +kernel
    · exact part32105
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32108
  · apply takeCell
    · decide +kernel
    · exact part32109

theorem part32111 : scan (.fork 59 deck) 1 7 5 f32111 4 2924 5381 = true := by decide +kernel
theorem part32112 : scan (.fork 59 deck) 1 7 5 f32112 4 3924 5382 = true := by decide +kernel
theorem part32113 : scan (.fork 59 deck) 1 7 5 f32113 4 4924 5383 = true := by decide +kernel
theorem part32116 : scan (.fork 59 deck) 1 7 5 f32116 4 7924 5386 = true := by decide +kernel
theorem part32117 : scan (.fork 59 deck) 1 7 5 f32117 4 8924 5387 = true := by decide +kernel
theorem part32128 : scan (.fork 59 deck) 1 7 5 f32128 4 19924 5398 = true := by decide +kernel
theorem part1690 : scan (.fork 59 deck) 1 7 6 f1690 3 1924 538 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32111
  · apply takeCell
    · decide +kernel
    · exact part32112
  · apply takeCell
    · decide +kernel
    · exact part32113
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32116
  · apply takeCell
    · decide +kernel
    · exact part32117
  · decide +kernel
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
    · exact part32128

theorem part88 : scan (.fork 59 deck) 1 7 7 f88 2 124 52 = true := by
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
    · exact part1678
  · apply takeCell
    · decide +kernel
    · exact part1679
  · apply takeCell
    · decide +kernel
    · exact part1680
  · apply takeCell
    · decide +kernel
    · exact part1681
  · apply takeCell
    · decide +kernel
    · exact part1682
  · apply takeCell
    · decide +kernel
    · exact part1683
  · apply takeCell
    · decide +kernel
    · exact part1684
  · apply takeCell
    · decide +kernel
    · exact part1685
  · apply takeCell
    · decide +kernel
    · exact part1686
  · apply takeCell
    · decide +kernel
    · exact part1687
  · apply takeCell
    · decide +kernel
    · exact part1688
  · apply takeCell
    · decide +kernel
    · exact part1689
  · apply takeCell
    · decide +kernel
    · exact part1690

theorem part32141 : scan (.fork 59 deck) 1 7 5 f32141 4 12134 5312 = true := by decide +kernel
theorem part32142 : scan (.fork 59 deck) 1 7 5 f32142 4 13134 5313 = true := by decide +kernel
theorem part32143 : scan (.fork 59 deck) 1 7 5 f32143 4 14134 5314 = true := by decide +kernel
theorem part32146 : scan (.fork 59 deck) 1 7 5 f32146 4 17134 5317 = true := by decide +kernel
theorem part32147 : scan (.fork 59 deck) 1 7 5 f32147 4 18134 5318 = true := by decide +kernel
theorem part1691 : scan (.fork 59 deck) 1 7 6 f1691 3 134 530 = true := by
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
    · exact part32141
  · apply takeCell
    · decide +kernel
    · exact part32142
  · apply takeCell
    · decide +kernel
    · exact part32143
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32146
  · apply takeCell
    · decide +kernel
    · exact part32147

theorem part32149 : scan (.fork 59 deck) 1 7 5 f32149 4 1234 5311 = true := by decide +kernel
theorem part32150 : scan (.fork 59 deck) 1 7 5 f32150 4 2234 5312 = true := by decide +kernel
theorem part32151 : scan (.fork 59 deck) 1 7 5 f32151 4 3234 5313 = true := by decide +kernel
theorem part32153 : scan (.fork 59 deck) 1 7 5 f32153 4 5234 5315 = true := by decide +kernel
theorem part32154 : scan (.fork 59 deck) 1 7 5 f32154 4 6234 5316 = true := by decide +kernel
theorem part32157 : scan (.fork 59 deck) 1 7 5 f32157 4 9234 5319 = true := by decide +kernel
theorem part611008 : scan (.fork 59 deck) 1 7 4 f611008 5 70234 53206 = true := by decide +kernel
theorem part611011 : scan (.fork 59 deck) 1 7 4 f611011 5 100234 53209 = true := by decide +kernel
theorem part611012 : scan (.fork 59 deck) 1 7 4 f611012 5 110234 53210 = true := by decide +kernel
theorem part611013 : scan (.fork 59 deck) 1 7 4 f611013 5 120234 53211 = true := by decide +kernel
theorem part611015 : scan (.fork 59 deck) 1 7 4 f611015 5 140234 53213 = true := by decide +kernel
theorem part611016 : scan (.fork 59 deck) 1 7 4 f611016 5 150234 53214 = true := by decide +kernel
theorem part611020 : scan (.fork 59 deck) 1 7 4 f611020 5 190234 53218 = true := by decide +kernel
theorem part32158 : scan (.fork 59 deck) 1 7 5 f32158 4 10234 5320 = true := by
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
    · exact part611008
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part611011
  · apply takeCell
    · decide +kernel
    · exact part611012
  · apply takeCell
    · decide +kernel
    · exact part611013
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part611015
  · apply takeCell
    · decide +kernel
    · exact part611016
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part611020

theorem part32159 : scan (.fork 59 deck) 1 7 5 f32159 4 11234 5321 = true := by decide +kernel
theorem part32160 : scan (.fork 59 deck) 1 7 5 f32160 4 12234 5322 = true := by decide +kernel
theorem part32162 : scan (.fork 59 deck) 1 7 5 f32162 4 14234 5324 = true := by decide +kernel
theorem part32163 : scan (.fork 59 deck) 1 7 5 f32163 4 15234 5325 = true := by decide +kernel
theorem part32166 : scan (.fork 59 deck) 1 7 5 f32166 4 18234 5328 = true := by decide +kernel
theorem part1692 : scan (.fork 59 deck) 1 7 6 f1692 3 234 531 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32149
  · apply takeCell
    · decide +kernel
    · exact part32150
  · apply takeCell
    · decide +kernel
    · exact part32151
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32153
  · apply takeCell
    · decide +kernel
    · exact part32154
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32157
  · apply takeCell
    · decide +kernel
    · exact part32158
  · apply takeCell
    · decide +kernel
    · exact part32159
  · apply takeCell
    · decide +kernel
    · exact part32160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32162
  · apply takeCell
    · decide +kernel
    · exact part32163
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32166

theorem part32170 : scan (.fork 59 deck) 1 7 5 f32170 4 3334 5323 = true := by decide +kernel
theorem part32171 : scan (.fork 59 deck) 1 7 5 f32171 4 4334 5324 = true := by decide +kernel
theorem part32175 : scan (.fork 59 deck) 1 7 5 f32175 4 8334 5328 = true := by decide +kernel
theorem part32176 : scan (.fork 59 deck) 1 7 5 f32176 4 9334 5329 = true := by decide +kernel
theorem part32179 : scan (.fork 59 deck) 1 7 5 f32179 4 12334 5332 = true := by decide +kernel
theorem part1693 : scan (.fork 59 deck) 1 7 6 f1693 3 334 532 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32170
  · apply takeCell
    · decide +kernel
    · exact part32171
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32175
  · apply takeCell
    · decide +kernel
    · exact part32176
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32179
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1694 : scan (.fork 59 deck) 1 7 6 f1694 3 434 533 = true := by decide +kernel
theorem part1695 : scan (.fork 59 deck) 1 7 6 f1695 3 534 534 = true := by decide +kernel
theorem part32225 : scan (.fork 59 deck) 1 7 5 f32225 4 1634 5351 = true := by decide +kernel
theorem part32226 : scan (.fork 59 deck) 1 7 5 f32226 4 2634 5352 = true := by decide +kernel
theorem part32229 : scan (.fork 59 deck) 1 7 5 f32229 4 5634 5355 = true := by decide +kernel
theorem part32233 : scan (.fork 59 deck) 1 7 5 f32233 4 9634 5359 = true := by decide +kernel
theorem part32234 : scan (.fork 59 deck) 1 7 5 f32234 4 10634 5360 = true := by decide +kernel
theorem part32237 : scan (.fork 59 deck) 1 7 5 f32237 4 13634 5363 = true := by decide +kernel
theorem part612523 : scan (.fork 59 deck) 1 7 4 f612523 5 24634 53641 = true := by decide +kernel
theorem part612524 : scan (.fork 59 deck) 1 7 4 f612524 5 34634 53642 = true := by decide +kernel
theorem part612527 : scan (.fork 59 deck) 1 7 4 f612527 5 64634 53645 = true := by decide +kernel
theorem part612528 : scan (.fork 59 deck) 1 7 4 f612528 5 74634 53646 = true := by decide +kernel
theorem part612531 : scan (.fork 59 deck) 1 7 4 f612531 5 104634 53649 = true := by decide +kernel
theorem part612532 : scan (.fork 59 deck) 1 7 4 f612532 5 114634 53650 = true := by decide +kernel
theorem part612536 : scan (.fork 59 deck) 1 7 4 f612536 5 154634 53654 = true := by decide +kernel
theorem part612540 : scan (.fork 59 deck) 1 7 4 f612540 5 194634 53658 = true := by decide +kernel
theorem part32238 : scan (.fork 59 deck) 1 7 5 f32238 4 14634 5364 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part612523
  · apply takeCell
    · decide +kernel
    · exact part612524
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part612527
  · apply takeCell
    · decide +kernel
    · exact part612528
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part612531
  · apply takeCell
    · decide +kernel
    · exact part612532
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part612536
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part612540

theorem part32239 : scan (.fork 59 deck) 1 7 5 f32239 4 15634 5365 = true := by decide +kernel
theorem part32242 : scan (.fork 59 deck) 1 7 5 f32242 4 18634 5368 = true := by decide +kernel
theorem part1696 : scan (.fork 59 deck) 1 7 6 f1696 3 634 535 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32225
  · apply takeCell
    · decide +kernel
    · exact part32226
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32229
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32233
  · apply takeCell
    · decide +kernel
    · exact part32234
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32237
  · apply takeCell
    · decide +kernel
    · exact part32238
  · apply takeCell
    · decide +kernel
    · exact part32239
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32242

theorem part1697 : scan (.fork 59 deck) 1 7 6 f1697 3 734 536 = true := by decide +kernel
theorem part613728 : scan (.fork 59 deck) 1 7 4 f613728 5 92034 53919 = true := by decide +kernel
theorem part613729 : scan (.fork 59 deck) 1 7 4 f613729 5 102034 53920 = true := by decide +kernel
theorem part613732 : scan (.fork 59 deck) 1 7 4 f613732 5 132034 53923 = true := by decide +kernel
theorem part613733 : scan (.fork 59 deck) 1 7 4 f613733 5 142034 53924 = true := by decide +kernel
theorem part613734 : scan (.fork 59 deck) 1 7 4 f613734 5 152034 53925 = true := by decide +kernel
theorem part32301 : scan (.fork 59 deck) 1 7 5 f32301 4 2034 5391 = true := by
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
    · exact part613728
  · apply takeCell
    · decide +kernel
    · exact part613729
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part613732
  · apply takeCell
    · decide +kernel
    · exact part613733
  · apply takeCell
    · decide +kernel
    · exact part613734
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part32302 : scan (.fork 59 deck) 1 7 5 f32302 4 3034 5392 = true := by decide +kernel
theorem part32305 : scan (.fork 59 deck) 1 7 5 f32305 4 6034 5395 = true := by decide +kernel
theorem part32306 : scan (.fork 59 deck) 1 7 5 f32306 4 7034 5396 = true := by decide +kernel
theorem part32309 : scan (.fork 59 deck) 1 7 5 f32309 4 10034 5399 = true := by decide +kernel
theorem part32310 : scan (.fork 59 deck) 1 7 5 f32310 4 11034 5400 = true := by decide +kernel
theorem part32313 : scan (.fork 59 deck) 1 7 5 f32313 4 14034 5403 = true := by decide +kernel
theorem part613967 : scan (.fork 59 deck) 1 7 4 f613967 5 25034 54041 = true := by decide +kernel
theorem part613968 : scan (.fork 59 deck) 1 7 4 f613968 5 35034 54042 = true := by decide +kernel
theorem part613972 : scan (.fork 59 deck) 1 7 4 f613972 5 75034 54046 = true := by decide +kernel
theorem part613973 : scan (.fork 59 deck) 1 7 4 f613973 5 85034 54047 = true := by decide +kernel
theorem part613976 : scan (.fork 59 deck) 1 7 4 f613976 5 115034 54050 = true := by decide +kernel
theorem part613980 : scan (.fork 59 deck) 1 7 4 f613980 5 155034 54054 = true := by decide +kernel
theorem part32314 : scan (.fork 59 deck) 1 7 5 f32314 4 15034 5404 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part613967
  · apply takeCell
    · decide +kernel
    · exact part613968
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part613972
  · apply takeCell
    · decide +kernel
    · exact part613973
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part613976
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part613980
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part32315 : scan (.fork 59 deck) 1 7 5 f32315 4 16034 5405 = true := by decide +kernel
theorem part32318 : scan (.fork 59 deck) 1 7 5 f32318 4 19034 5408 = true := by decide +kernel
theorem part1700 : scan (.fork 59 deck) 1 7 6 f1700 3 1034 539 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32301
  · apply takeCell
    · decide +kernel
    · exact part32302
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32305
  · apply takeCell
    · decide +kernel
    · exact part32306
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32309
  · apply takeCell
    · decide +kernel
    · exact part32310
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32313
  · apply takeCell
    · decide +kernel
    · exact part32314
  · apply takeCell
    · decide +kernel
    · exact part32315
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32318

theorem part32321 : scan (.fork 59 deck) 1 7 5 f32321 4 3134 5402 = true := by decide +kernel
theorem part32322 : scan (.fork 59 deck) 1 7 5 f32322 4 4134 5403 = true := by decide +kernel
theorem part32325 : scan (.fork 59 deck) 1 7 5 f32325 4 7134 5406 = true := by decide +kernel
theorem part32326 : scan (.fork 59 deck) 1 7 5 f32326 4 8134 5407 = true := by decide +kernel
theorem part32328 : scan (.fork 59 deck) 1 7 5 f32328 4 10134 5409 = true := by decide +kernel
theorem part32329 : scan (.fork 59 deck) 1 7 5 f32329 4 11134 5410 = true := by decide +kernel
theorem part32330 : scan (.fork 59 deck) 1 7 5 f32330 4 12134 5411 = true := by decide +kernel
theorem part32331 : scan (.fork 59 deck) 1 7 5 f32331 4 13134 5412 = true := by decide +kernel
theorem part32333 : scan (.fork 59 deck) 1 7 5 f32333 4 15134 5414 = true := by decide +kernel
theorem part32334 : scan (.fork 59 deck) 1 7 5 f32334 4 16134 5415 = true := by decide +kernel
theorem part32335 : scan (.fork 59 deck) 1 7 5 f32335 4 17134 5416 = true := by decide +kernel
theorem part1701 : scan (.fork 59 deck) 1 7 6 f1701 3 1134 540 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32321
  · apply takeCell
    · decide +kernel
    · exact part32322
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32325
  · apply takeCell
    · decide +kernel
    · exact part32326
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32328
  · apply takeCell
    · decide +kernel
    · exact part32329
  · apply takeCell
    · decide +kernel
    · exact part32330
  · apply takeCell
    · decide +kernel
    · exact part32331
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32333
  · apply takeCell
    · decide +kernel
    · exact part32334
  · apply takeCell
    · decide +kernel
    · exact part32335
  · decide +kernel
  · decide +kernel

theorem part1702 : scan (.fork 59 deck) 1 7 6 f1702 3 1234 541 = true := by decide +kernel
theorem part32379 : scan (.fork 59 deck) 1 7 5 f32379 4 4434 5433 = true := by decide +kernel
theorem part32381 : scan (.fork 59 deck) 1 7 5 f32381 4 6434 5435 = true := by decide +kernel
theorem part32385 : scan (.fork 59 deck) 1 7 5 f32385 4 10434 5439 = true := by decide +kernel
theorem part32386 : scan (.fork 59 deck) 1 7 5 f32386 4 11434 5440 = true := by decide +kernel
theorem part32389 : scan (.fork 59 deck) 1 7 5 f32389 4 14434 5443 = true := by decide +kernel
theorem part32390 : scan (.fork 59 deck) 1 7 5 f32390 4 15434 5444 = true := by decide +kernel
theorem part32391 : scan (.fork 59 deck) 1 7 5 f32391 4 16434 5445 = true := by decide +kernel
theorem part32393 : scan (.fork 59 deck) 1 7 5 f32393 4 18434 5447 = true := by decide +kernel
theorem part32394 : scan (.fork 59 deck) 1 7 5 f32394 4 19434 5448 = true := by decide +kernel
theorem part1704 : scan (.fork 59 deck) 1 7 6 f1704 3 1434 543 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32379
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32381
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32385
  · apply takeCell
    · decide +kernel
    · exact part32386
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32389
  · apply takeCell
    · decide +kernel
    · exact part32390
  · apply takeCell
    · decide +kernel
    · exact part32391
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32393
  · apply takeCell
    · decide +kernel
    · exact part32394

theorem part32397 : scan (.fork 59 deck) 1 7 5 f32397 4 3534 5442 = true := by decide +kernel
theorem part32398 : scan (.fork 59 deck) 1 7 5 f32398 4 4534 5443 = true := by decide +kernel
theorem part32404 : scan (.fork 59 deck) 1 7 5 f32404 4 10534 5449 = true := by decide +kernel
theorem part32405 : scan (.fork 59 deck) 1 7 5 f32405 4 11534 5450 = true := by decide +kernel
theorem part32406 : scan (.fork 59 deck) 1 7 5 f32406 4 12534 5451 = true := by decide +kernel
theorem part1705 : scan (.fork 59 deck) 1 7 6 f1705 3 1534 544 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32397
  · apply takeCell
    · decide +kernel
    · exact part32398
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32404
  · apply takeCell
    · decide +kernel
    · exact part32405
  · apply takeCell
    · decide +kernel
    · exact part32406
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1706 : scan (.fork 59 deck) 1 7 6 f1706 3 1634 545 = true := by decide +kernel
theorem part32461 : scan (.fork 59 deck) 1 7 5 f32461 4 10834 5479 = true := by decide +kernel
theorem part32462 : scan (.fork 59 deck) 1 7 5 f32462 4 11834 5480 = true := by decide +kernel
theorem part32465 : scan (.fork 59 deck) 1 7 5 f32465 4 14834 5483 = true := by decide +kernel
theorem part32466 : scan (.fork 59 deck) 1 7 5 f32466 4 15834 5484 = true := by decide +kernel
theorem part32469 : scan (.fork 59 deck) 1 7 5 f32469 4 18834 5487 = true := by decide +kernel
theorem part32470 : scan (.fork 59 deck) 1 7 5 f32470 4 19834 5488 = true := by decide +kernel
theorem part1708 : scan (.fork 59 deck) 1 7 6 f1708 3 1834 547 = true := by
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
    · exact part32461
  · apply takeCell
    · decide +kernel
    · exact part32462
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32465
  · apply takeCell
    · decide +kernel
    · exact part32466
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32469
  · apply takeCell
    · decide +kernel
    · exact part32470

theorem part89 : scan (.fork 59 deck) 1 7 7 f89 2 134 53 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1691
  · apply takeCell
    · decide +kernel
    · exact part1692
  · apply takeCell
    · decide +kernel
    · exact part1693
  · apply takeCell
    · decide +kernel
    · exact part1694
  · apply takeCell
    · decide +kernel
    · exact part1695
  · apply takeCell
    · decide +kernel
    · exact part1696
  · apply takeCell
    · decide +kernel
    · exact part1697
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1700
  · apply takeCell
    · decide +kernel
    · exact part1701
  · apply takeCell
    · decide +kernel
    · exact part1702
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1704
  · apply takeCell
    · decide +kernel
    · exact part1705
  · apply takeCell
    · decide +kernel
    · exact part1706
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1708
  · decide +kernel

theorem part1710 : scan (.fork 59 deck) 1 7 6 f1710 3 144 540 = true := by decide +kernel
theorem part1711 : scan (.fork 59 deck) 1 7 6 f1711 3 244 541 = true := by decide +kernel
theorem part32528 : scan (.fork 59 deck) 1 7 5 f32528 4 344 5420 = true := by decide +kernel
theorem part32530 : scan (.fork 59 deck) 1 7 5 f32530 4 2344 5422 = true := by decide +kernel
theorem part32531 : scan (.fork 59 deck) 1 7 5 f32531 4 3344 5423 = true := by decide +kernel
theorem part32532 : scan (.fork 59 deck) 1 7 5 f32532 4 4344 5424 = true := by decide +kernel
theorem part32540 : scan (.fork 59 deck) 1 7 5 f32540 4 12344 5432 = true := by decide +kernel
theorem part32544 : scan (.fork 59 deck) 1 7 5 f32544 4 16344 5436 = true := by decide +kernel
theorem part1712 : scan (.fork 59 deck) 1 7 6 f1712 3 344 542 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part32528
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32530
  · apply takeCell
    · decide +kernel
    · exact part32531
  · apply takeCell
    · decide +kernel
    · exact part32532
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32540
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32544
  · decide +kernel
  · decide +kernel

theorem part32547 : scan (.fork 59 deck) 1 7 5 f32547 4 444 5430 = true := by decide +kernel
theorem part32548 : scan (.fork 59 deck) 1 7 5 f32548 4 1444 5431 = true := by decide +kernel
theorem part32550 : scan (.fork 59 deck) 1 7 5 f32550 4 3444 5433 = true := by decide +kernel
theorem part32551 : scan (.fork 59 deck) 1 7 5 f32551 4 4444 5434 = true := by decide +kernel
theorem part32555 : scan (.fork 59 deck) 1 7 5 f32555 4 8444 5438 = true := by decide +kernel
theorem part32556 : scan (.fork 59 deck) 1 7 5 f32556 4 9444 5439 = true := by decide +kernel
theorem part32558 : scan (.fork 59 deck) 1 7 5 f32558 4 11444 5441 = true := by decide +kernel
theorem part32559 : scan (.fork 59 deck) 1 7 5 f32559 4 12444 5442 = true := by decide +kernel
theorem part1713 : scan (.fork 59 deck) 1 7 6 f1713 3 444 543 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part32547
  · apply takeCell
    · decide +kernel
    · exact part32548
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32550
  · apply takeCell
    · decide +kernel
    · exact part32551
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32555
  · apply takeCell
    · decide +kernel
    · exact part32556
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32558
  · apply takeCell
    · decide +kernel
    · exact part32559
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1717 : scan (.fork 59 deck) 1 7 6 f1717 3 844 547 = true := by decide +kernel
theorem part1718 : scan (.fork 59 deck) 1 7 6 f1718 3 944 548 = true := by decide +kernel
theorem part1719 : scan (.fork 59 deck) 1 7 6 f1719 3 1044 549 = true := by decide +kernel
theorem part32834 : scan (.fork 59 deck) 1 7 5 f32834 4 3944 5582 = true := by decide +kernel
theorem part32837 : scan (.fork 59 deck) 1 7 5 f32837 4 6944 5585 = true := by decide +kernel
theorem part32838 : scan (.fork 59 deck) 1 7 5 f32838 4 7944 5586 = true := by decide +kernel
theorem part32842 : scan (.fork 59 deck) 1 7 5 f32842 4 11944 5590 = true := by decide +kernel
theorem part32846 : scan (.fork 59 deck) 1 7 5 f32846 4 15944 5594 = true := by decide +kernel
theorem part32847 : scan (.fork 59 deck) 1 7 5 f32847 4 16944 5595 = true := by decide +kernel
theorem part32850 : scan (.fork 59 deck) 1 7 5 f32850 4 19944 5598 = true := by decide +kernel
theorem part1728 : scan (.fork 59 deck) 1 7 6 f1728 3 1944 558 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32834
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32837
  · apply takeCell
    · decide +kernel
    · exact part32838
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32842
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32846
  · apply takeCell
    · decide +kernel
    · exact part32847
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32850

theorem part90 : scan (.fork 59 deck) 1 7 7 f90 2 144 54 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1710
  · apply takeCell
    · decide +kernel
    · exact part1711
  · apply takeCell
    · decide +kernel
    · exact part1712
  · apply takeCell
    · decide +kernel
    · exact part1713
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1717
  · apply takeCell
    · decide +kernel
    · exact part1718
  · apply takeCell
    · decide +kernel
    · exact part1719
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
    · exact part1728

theorem part1730 : scan (.fork 59 deck) 1 7 6 f1730 3 254 551 = true := by decide +kernel
theorem part33022 : scan (.fork 59 deck) 1 7 5 f33022 4 1054 5590 = true := by decide +kernel
theorem part33023 : scan (.fork 59 deck) 1 7 5 f33023 4 2054 5591 = true := by decide +kernel
theorem part33024 : scan (.fork 59 deck) 1 7 5 f33024 4 3054 5592 = true := by decide +kernel
theorem part33025 : scan (.fork 59 deck) 1 7 5 f33025 4 4054 5593 = true := by decide +kernel
theorem part33026 : scan (.fork 59 deck) 1 7 5 f33026 4 5054 5594 = true := by decide +kernel
theorem part33028 : scan (.fork 59 deck) 1 7 5 f33028 4 7054 5596 = true := by decide +kernel
theorem part33029 : scan (.fork 59 deck) 1 7 5 f33029 4 8054 5597 = true := by decide +kernel
theorem part33031 : scan (.fork 59 deck) 1 7 5 f33031 4 10054 5599 = true := by decide +kernel
theorem part1738 : scan (.fork 59 deck) 1 7 6 f1738 3 1054 559 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part33022
  · apply takeCell
    · decide +kernel
    · exact part33023
  · apply takeCell
    · decide +kernel
    · exact part33024
  · apply takeCell
    · decide +kernel
    · exact part33025
  · apply takeCell
    · decide +kernel
    · exact part33026
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33028
  · apply takeCell
    · decide +kernel
    · exact part33029
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33031
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part91 : scan (.fork 59 deck) 1 7 7 f91 2 154 55 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1730
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1738
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1758 : scan (.fork 59 deck) 1 7 6 f1758 3 1164 570 = true := by decide +kernel
theorem part33440 : scan (.fork 59 deck) 1 7 5 f33440 4 1364 5720 = true := by decide +kernel
theorem part33444 : scan (.fork 59 deck) 1 7 5 f33444 4 5364 5724 = true := by decide +kernel
theorem part33452 : scan (.fork 59 deck) 1 7 5 f33452 4 13364 5732 = true := by decide +kernel
theorem part33453 : scan (.fork 59 deck) 1 7 5 f33453 4 14364 5733 = true := by decide +kernel
theorem part33454 : scan (.fork 59 deck) 1 7 5 f33454 4 15364 5734 = true := by decide +kernel
theorem part33456 : scan (.fork 59 deck) 1 7 5 f33456 4 17364 5736 = true := by decide +kernel
theorem part33457 : scan (.fork 59 deck) 1 7 5 f33457 4 18364 5737 = true := by decide +kernel
theorem part33458 : scan (.fork 59 deck) 1 7 5 f33458 4 19364 5738 = true := by decide +kernel
theorem part1760 : scan (.fork 59 deck) 1 7 6 f1760 3 1364 572 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part33440
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33444
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33452
  · apply takeCell
    · decide +kernel
    · exact part33453
  · apply takeCell
    · decide +kernel
    · exact part33454
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33456
  · apply takeCell
    · decide +kernel
    · exact part33457
  · apply takeCell
    · decide +kernel
    · exact part33458

theorem part33460 : scan (.fork 59 deck) 1 7 5 f33460 4 2464 5731 = true := by decide +kernel
theorem part33461 : scan (.fork 59 deck) 1 7 5 f33461 4 3464 5732 = true := by decide +kernel
theorem part33464 : scan (.fork 59 deck) 1 7 5 f33464 4 6464 5735 = true := by decide +kernel
theorem part1761 : scan (.fork 59 deck) 1 7 6 f1761 3 1464 573 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33460
  · apply takeCell
    · decide +kernel
    · exact part33461
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33464
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1762 : scan (.fork 59 deck) 1 7 6 f1762 3 1564 574 = true := by decide +kernel
theorem part33518 : scan (.fork 59 deck) 1 7 5 f33518 4 3764 5762 = true := by decide +kernel
theorem part33519 : scan (.fork 59 deck) 1 7 5 f33519 4 4764 5763 = true := by decide +kernel
theorem part33520 : scan (.fork 59 deck) 1 7 5 f33520 4 5764 5764 = true := by decide +kernel
theorem part33521 : scan (.fork 59 deck) 1 7 5 f33521 4 6764 5765 = true := by decide +kernel
theorem part33524 : scan (.fork 59 deck) 1 7 5 f33524 4 9764 5768 = true := by decide +kernel
theorem part33525 : scan (.fork 59 deck) 1 7 5 f33525 4 10764 5769 = true := by decide +kernel
theorem part33528 : scan (.fork 59 deck) 1 7 5 f33528 4 13764 5772 = true := by decide +kernel
theorem part33529 : scan (.fork 59 deck) 1 7 5 f33529 4 14764 5773 = true := by decide +kernel
theorem part33530 : scan (.fork 59 deck) 1 7 5 f33530 4 15764 5774 = true := by decide +kernel
theorem part33532 : scan (.fork 59 deck) 1 7 5 f33532 4 17764 5776 = true := by decide +kernel
theorem part33533 : scan (.fork 59 deck) 1 7 5 f33533 4 18764 5777 = true := by decide +kernel
theorem part33534 : scan (.fork 59 deck) 1 7 5 f33534 4 19764 5778 = true := by decide +kernel
theorem part1764 : scan (.fork 59 deck) 1 7 6 f1764 3 1764 576 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33518
  · apply takeCell
    · decide +kernel
    · exact part33519
  · apply takeCell
    · decide +kernel
    · exact part33520
  · apply takeCell
    · decide +kernel
    · exact part33521
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33524
  · apply takeCell
    · decide +kernel
    · exact part33525
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33528
  · apply takeCell
    · decide +kernel
    · exact part33529
  · apply takeCell
    · decide +kernel
    · exact part33530
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33532
  · apply takeCell
    · decide +kernel
    · exact part33533
  · apply takeCell
    · decide +kernel
    · exact part33534

theorem part33536 : scan (.fork 59 deck) 1 7 5 f33536 4 2864 5771 = true := by decide +kernel
theorem part33537 : scan (.fork 59 deck) 1 7 5 f33537 4 3864 5772 = true := by decide +kernel
theorem part33540 : scan (.fork 59 deck) 1 7 5 f33540 4 6864 5775 = true := by decide +kernel
theorem part33541 : scan (.fork 59 deck) 1 7 5 f33541 4 7864 5776 = true := by decide +kernel
theorem part33542 : scan (.fork 59 deck) 1 7 5 f33542 4 8864 5777 = true := by decide +kernel
theorem part33544 : scan (.fork 59 deck) 1 7 5 f33544 4 10864 5779 = true := by decide +kernel
theorem part33545 : scan (.fork 59 deck) 1 7 5 f33545 4 11864 5780 = true := by decide +kernel
theorem part33546 : scan (.fork 59 deck) 1 7 5 f33546 4 12864 5781 = true := by decide +kernel
theorem part33548 : scan (.fork 59 deck) 1 7 5 f33548 4 14864 5783 = true := by decide +kernel
theorem part33552 : scan (.fork 59 deck) 1 7 5 f33552 4 18864 5787 = true := by decide +kernel
theorem part1765 : scan (.fork 59 deck) 1 7 6 f1765 3 1864 577 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33536
  · apply takeCell
    · decide +kernel
    · exact part33537
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33540
  · apply takeCell
    · decide +kernel
    · exact part33541
  · apply takeCell
    · decide +kernel
    · exact part33542
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33544
  · apply takeCell
    · decide +kernel
    · exact part33545
  · apply takeCell
    · decide +kernel
    · exact part33546
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33548
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33552
  · decide +kernel

theorem part33554 : scan (.fork 59 deck) 1 7 5 f33554 4 1964 5780 = true := by decide +kernel
theorem part33556 : scan (.fork 59 deck) 1 7 5 f33556 4 3964 5782 = true := by decide +kernel
theorem part33557 : scan (.fork 59 deck) 1 7 5 f33557 4 4964 5783 = true := by decide +kernel
theorem part33558 : scan (.fork 59 deck) 1 7 5 f33558 4 5964 5784 = true := by decide +kernel
theorem part33559 : scan (.fork 59 deck) 1 7 5 f33559 4 6964 5785 = true := by decide +kernel
theorem part33572 : scan (.fork 59 deck) 1 7 5 f33572 4 19964 5798 = true := by decide +kernel
theorem part1766 : scan (.fork 59 deck) 1 7 6 f1766 3 1964 578 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part33554
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33556
  · apply takeCell
    · decide +kernel
    · exact part33557
  · apply takeCell
    · decide +kernel
    · exact part33558
  · apply takeCell
    · decide +kernel
    · exact part33559
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part33572

theorem part92 : scan (.fork 59 deck) 1 7 7 f92 2 164 56 = true := by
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
    · exact part1758
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1760
  · apply takeCell
    · decide +kernel
    · exact part1761
  · apply takeCell
    · decide +kernel
    · exact part1762
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1764
  · apply takeCell
    · decide +kernel
    · exact part1765
  · apply takeCell
    · decide +kernel
    · exact part1766

theorem part33580 : scan (.fork 59 deck) 1 7 5 f33580 4 7174 5707 = true := by decide +kernel
theorem part33582 : scan (.fork 59 deck) 1 7 5 f33582 4 9174 5709 = true := by decide +kernel
theorem part33583 : scan (.fork 59 deck) 1 7 5 f33583 4 10174 5710 = true := by decide +kernel
theorem part33586 : scan (.fork 59 deck) 1 7 5 f33586 4 13174 5713 = true := by decide +kernel
theorem part33587 : scan (.fork 59 deck) 1 7 5 f33587 4 14174 5714 = true := by decide +kernel
theorem part33590 : scan (.fork 59 deck) 1 7 5 f33590 4 17174 5717 = true := by decide +kernel
theorem part33591 : scan (.fork 59 deck) 1 7 5 f33591 4 18174 5718 = true := by decide +kernel
theorem part1767 : scan (.fork 59 deck) 1 7 6 f1767 3 174 570 = true := by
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
    · exact part33580
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33582
  · apply takeCell
    · decide +kernel
    · exact part33583
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33586
  · apply takeCell
    · decide +kernel
    · exact part33587
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33590
  · apply takeCell
    · decide +kernel
    · exact part33591

theorem part33593 : scan (.fork 59 deck) 1 7 5 f33593 4 1274 5711 = true := by decide +kernel
theorem part33594 : scan (.fork 59 deck) 1 7 5 f33594 4 2274 5712 = true := by decide +kernel
theorem part33597 : scan (.fork 59 deck) 1 7 5 f33597 4 5274 5715 = true := by decide +kernel
theorem part33598 : scan (.fork 59 deck) 1 7 5 f33598 4 6274 5716 = true := by decide +kernel
theorem part33602 : scan (.fork 59 deck) 1 7 5 f33602 4 10274 5720 = true := by decide +kernel
theorem part33603 : scan (.fork 59 deck) 1 7 5 f33603 4 11274 5721 = true := by decide +kernel
theorem part33606 : scan (.fork 59 deck) 1 7 5 f33606 4 14274 5724 = true := by decide +kernel
theorem part33610 : scan (.fork 59 deck) 1 7 5 f33610 4 18274 5728 = true := by decide +kernel
theorem part1768 : scan (.fork 59 deck) 1 7 6 f1768 3 274 571 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33593
  · apply takeCell
    · decide +kernel
    · exact part33594
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33597
  · apply takeCell
    · decide +kernel
    · exact part33598
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33602
  · apply takeCell
    · decide +kernel
    · exact part33603
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33606
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33610

theorem part1769 : scan (.fork 59 deck) 1 7 6 f1769 3 374 572 = true := by decide +kernel
theorem part1770 : scan (.fork 59 deck) 1 7 6 f1770 3 474 573 = true := by decide +kernel
theorem part33658 : scan (.fork 59 deck) 1 7 5 f33658 4 9574 5749 = true := by decide +kernel
theorem part33660 : scan (.fork 59 deck) 1 7 5 f33660 4 11574 5751 = true := by decide +kernel
theorem part33661 : scan (.fork 59 deck) 1 7 5 f33661 4 12574 5752 = true := by decide +kernel
theorem part33662 : scan (.fork 59 deck) 1 7 5 f33662 4 13574 5753 = true := by decide +kernel
theorem part33663 : scan (.fork 59 deck) 1 7 5 f33663 4 14574 5754 = true := by decide +kernel
theorem part33666 : scan (.fork 59 deck) 1 7 5 f33666 4 17574 5757 = true := by decide +kernel
theorem part33667 : scan (.fork 59 deck) 1 7 5 f33667 4 18574 5758 = true := by decide +kernel
theorem part1771 : scan (.fork 59 deck) 1 7 6 f1771 3 574 574 = true := by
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
    · exact part33658
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33660
  · apply takeCell
    · decide +kernel
    · exact part33661
  · apply takeCell
    · decide +kernel
    · exact part33662
  · apply takeCell
    · decide +kernel
    · exact part33663
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33666
  · apply takeCell
    · decide +kernel
    · exact part33667

theorem part33668 : scan (.fork 59 deck) 1 7 5 f33668 4 674 5750 = true := by decide +kernel
theorem part33669 : scan (.fork 59 deck) 1 7 5 f33669 4 1674 5751 = true := by decide +kernel
theorem part33670 : scan (.fork 59 deck) 1 7 5 f33670 4 2674 5752 = true := by decide +kernel
theorem part33671 : scan (.fork 59 deck) 1 7 5 f33671 4 3674 5753 = true := by decide +kernel
theorem part33673 : scan (.fork 59 deck) 1 7 5 f33673 4 5674 5755 = true := by decide +kernel
theorem part33674 : scan (.fork 59 deck) 1 7 5 f33674 4 6674 5756 = true := by decide +kernel
theorem part33675 : scan (.fork 59 deck) 1 7 5 f33675 4 7674 5757 = true := by decide +kernel
theorem part33677 : scan (.fork 59 deck) 1 7 5 f33677 4 9674 5759 = true := by decide +kernel
theorem part33678 : scan (.fork 59 deck) 1 7 5 f33678 4 10674 5760 = true := by decide +kernel
theorem part33679 : scan (.fork 59 deck) 1 7 5 f33679 4 11674 5761 = true := by decide +kernel
theorem part33682 : scan (.fork 59 deck) 1 7 5 f33682 4 14674 5764 = true := by decide +kernel
theorem part33683 : scan (.fork 59 deck) 1 7 5 f33683 4 15674 5765 = true := by decide +kernel
theorem part33686 : scan (.fork 59 deck) 1 7 5 f33686 4 18674 5768 = true := by decide +kernel
theorem part1772 : scan (.fork 59 deck) 1 7 6 f1772 3 674 575 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part33668
  · apply takeCell
    · decide +kernel
    · exact part33669
  · apply takeCell
    · decide +kernel
    · exact part33670
  · apply takeCell
    · decide +kernel
    · exact part33671
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33673
  · apply takeCell
    · decide +kernel
    · exact part33674
  · apply takeCell
    · decide +kernel
    · exact part33675
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33677
  · apply takeCell
    · decide +kernel
    · exact part33678
  · apply takeCell
    · decide +kernel
    · exact part33679
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33682
  · apply takeCell
    · decide +kernel
    · exact part33683
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33686

theorem part33688 : scan (.fork 59 deck) 1 7 5 f33688 4 1774 5761 = true := by decide +kernel
theorem part33689 : scan (.fork 59 deck) 1 7 5 f33689 4 2774 5762 = true := by decide +kernel
theorem part33690 : scan (.fork 59 deck) 1 7 5 f33690 4 3774 5763 = true := by decide +kernel
theorem part33691 : scan (.fork 59 deck) 1 7 5 f33691 4 4774 5764 = true := by decide +kernel
theorem part33695 : scan (.fork 59 deck) 1 7 5 f33695 4 8774 5768 = true := by decide +kernel
theorem part640234 : scan (.fork 59 deck) 1 7 4 f640234 5 109774 57700 = true := by decide +kernel
theorem part640235 : scan (.fork 59 deck) 1 7 4 f640235 5 119774 57701 = true := by decide +kernel
theorem part640239 : scan (.fork 59 deck) 1 7 4 f640239 5 159774 57705 = true := by decide +kernel
theorem part33696 : scan (.fork 59 deck) 1 7 5 f33696 4 9774 5769 = true := by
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
    · exact part640234
  · apply takeCell
    · decide +kernel
    · exact part640235
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part640239
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part33697 : scan (.fork 59 deck) 1 7 5 f33697 4 10774 5770 = true := by decide +kernel
theorem part33698 : scan (.fork 59 deck) 1 7 5 f33698 4 11774 5771 = true := by decide +kernel
theorem part33699 : scan (.fork 59 deck) 1 7 5 f33699 4 12774 5772 = true := by decide +kernel
theorem part33701 : scan (.fork 59 deck) 1 7 5 f33701 4 14774 5774 = true := by decide +kernel
theorem part33702 : scan (.fork 59 deck) 1 7 5 f33702 4 15774 5775 = true := by decide +kernel
theorem part33704 : scan (.fork 59 deck) 1 7 5 f33704 4 17774 5777 = true := by decide +kernel
theorem part33705 : scan (.fork 59 deck) 1 7 5 f33705 4 18774 5778 = true := by decide +kernel
theorem part1773 : scan (.fork 59 deck) 1 7 6 f1773 3 774 576 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33688
  · apply takeCell
    · decide +kernel
    · exact part33689
  · apply takeCell
    · decide +kernel
    · exact part33690
  · apply takeCell
    · decide +kernel
    · exact part33691
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33695
  · apply takeCell
    · decide +kernel
    · exact part33696
  · apply takeCell
    · decide +kernel
    · exact part33697
  · apply takeCell
    · decide +kernel
    · exact part33698
  · apply takeCell
    · decide +kernel
    · exact part33699
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33701
  · apply takeCell
    · decide +kernel
    · exact part33702
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33704
  · apply takeCell
    · decide +kernel
    · exact part33705

theorem part33706 : scan (.fork 59 deck) 1 7 5 f33706 4 874 5770 = true := by decide +kernel
theorem part33707 : scan (.fork 59 deck) 1 7 5 f33707 4 1874 5771 = true := by decide +kernel
theorem part33713 : scan (.fork 59 deck) 1 7 5 f33713 4 7874 5777 = true := by decide +kernel
theorem part33717 : scan (.fork 59 deck) 1 7 5 f33717 4 11874 5781 = true := by decide +kernel
theorem part640645 : scan (.fork 59 deck) 1 7 4 f640645 5 42874 57823 = true := by decide +kernel
theorem part640649 : scan (.fork 59 deck) 1 7 4 f640649 5 82874 57827 = true := by decide +kernel
theorem part640650 : scan (.fork 59 deck) 1 7 4 f640650 5 92874 57828 = true := by decide +kernel
theorem part640651 : scan (.fork 59 deck) 1 7 4 f640651 5 102874 57829 = true := by decide +kernel
theorem part640654 : scan (.fork 59 deck) 1 7 4 f640654 5 132874 57832 = true := by decide +kernel
theorem part33718 : scan (.fork 59 deck) 1 7 5 f33718 4 12874 5782 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part640645
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part640649
  · apply takeCell
    · decide +kernel
    · exact part640650
  · apply takeCell
    · decide +kernel
    · exact part640651
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part640654
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part33719 : scan (.fork 59 deck) 1 7 5 f33719 4 13874 5783 = true := by decide +kernel
theorem part33720 : scan (.fork 59 deck) 1 7 5 f33720 4 14874 5784 = true := by decide +kernel
theorem part1774 : scan (.fork 59 deck) 1 7 6 f1774 3 874 577 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part33706
  · apply takeCell
    · decide +kernel
    · exact part33707
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33713
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33717
  · apply takeCell
    · decide +kernel
    · exact part33718
  · apply takeCell
    · decide +kernel
    · exact part33719
  · apply takeCell
    · decide +kernel
    · exact part33720
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1775 : scan (.fork 59 deck) 1 7 6 f1775 3 974 578 = true := by decide +kernel
theorem part33745 : scan (.fork 59 deck) 1 7 5 f33745 4 2074 5791 = true := by decide +kernel
theorem part33746 : scan (.fork 59 deck) 1 7 5 f33746 4 3074 5792 = true := by decide +kernel
theorem part33749 : scan (.fork 59 deck) 1 7 5 f33749 4 6074 5795 = true := by decide +kernel
theorem part33750 : scan (.fork 59 deck) 1 7 5 f33750 4 7074 5796 = true := by decide +kernel
theorem part33751 : scan (.fork 59 deck) 1 7 5 f33751 4 8074 5797 = true := by decide +kernel
theorem part33752 : scan (.fork 59 deck) 1 7 5 f33752 4 9074 5798 = true := by decide +kernel
theorem part33753 : scan (.fork 59 deck) 1 7 5 f33753 4 10074 5799 = true := by decide +kernel
theorem part33754 : scan (.fork 59 deck) 1 7 5 f33754 4 11074 5800 = true := by decide +kernel
theorem part33755 : scan (.fork 59 deck) 1 7 5 f33755 4 12074 5801 = true := by decide +kernel
theorem part33756 : scan (.fork 59 deck) 1 7 5 f33756 4 13074 5802 = true := by decide +kernel
theorem part33757 : scan (.fork 59 deck) 1 7 5 f33757 4 14074 5803 = true := by decide +kernel
theorem part33758 : scan (.fork 59 deck) 1 7 5 f33758 4 15074 5804 = true := by decide +kernel
theorem part33759 : scan (.fork 59 deck) 1 7 5 f33759 4 16074 5805 = true := by decide +kernel
theorem part33762 : scan (.fork 59 deck) 1 7 5 f33762 4 19074 5808 = true := by decide +kernel
theorem part1776 : scan (.fork 59 deck) 1 7 6 f1776 3 1074 579 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33745
  · apply takeCell
    · decide +kernel
    · exact part33746
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33749
  · apply takeCell
    · decide +kernel
    · exact part33750
  · apply takeCell
    · decide +kernel
    · exact part33751
  · apply takeCell
    · decide +kernel
    · exact part33752
  · apply takeCell
    · decide +kernel
    · exact part33753
  · apply takeCell
    · decide +kernel
    · exact part33754
  · apply takeCell
    · decide +kernel
    · exact part33755
  · apply takeCell
    · decide +kernel
    · exact part33756
  · apply takeCell
    · decide +kernel
    · exact part33757
  · apply takeCell
    · decide +kernel
    · exact part33758
  · apply takeCell
    · decide +kernel
    · exact part33759
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33762

theorem part33772 : scan (.fork 59 deck) 1 7 5 f33772 4 10174 5809 = true := by decide +kernel
theorem part33773 : scan (.fork 59 deck) 1 7 5 f33773 4 11174 5810 = true := by decide +kernel
theorem part33774 : scan (.fork 59 deck) 1 7 5 f33774 4 12174 5811 = true := by decide +kernel
theorem part33777 : scan (.fork 59 deck) 1 7 5 f33777 4 15174 5814 = true := by decide +kernel
theorem part33778 : scan (.fork 59 deck) 1 7 5 f33778 4 16174 5815 = true := by decide +kernel
theorem part33779 : scan (.fork 59 deck) 1 7 5 f33779 4 17174 5816 = true := by decide +kernel
theorem part1777 : scan (.fork 59 deck) 1 7 6 f1777 3 1174 580 = true := by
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
    · exact part33772
  · apply takeCell
    · decide +kernel
    · exact part33773
  · apply takeCell
    · decide +kernel
    · exact part33774
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33777
  · apply takeCell
    · decide +kernel
    · exact part33778
  · apply takeCell
    · decide +kernel
    · exact part33779
  · decide +kernel
  · decide +kernel

theorem part33783 : scan (.fork 59 deck) 1 7 5 f33783 4 2274 5811 = true := by decide +kernel
theorem part33785 : scan (.fork 59 deck) 1 7 5 f33785 4 4274 5813 = true := by decide +kernel
theorem part33787 : scan (.fork 59 deck) 1 7 5 f33787 4 6274 5815 = true := by decide +kernel
theorem part33788 : scan (.fork 59 deck) 1 7 5 f33788 4 7274 5816 = true := by decide +kernel
theorem part33789 : scan (.fork 59 deck) 1 7 5 f33789 4 8274 5817 = true := by decide +kernel
theorem part33790 : scan (.fork 59 deck) 1 7 5 f33790 4 9274 5818 = true := by decide +kernel
theorem part1778 : scan (.fork 59 deck) 1 7 6 f1778 3 1274 581 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33783
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33785
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33787
  · apply takeCell
    · decide +kernel
    · exact part33788
  · apply takeCell
    · decide +kernel
    · exact part33789
  · apply takeCell
    · decide +kernel
    · exact part33790
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1779 : scan (.fork 59 deck) 1 7 6 f1779 3 1374 582 = true := by decide +kernel
theorem part33821 : scan (.fork 59 deck) 1 7 5 f33821 4 2474 5831 = true := by decide +kernel
theorem part33822 : scan (.fork 59 deck) 1 7 5 f33822 4 3474 5832 = true := by decide +kernel
theorem part33825 : scan (.fork 59 deck) 1 7 5 f33825 4 6474 5835 = true := by decide +kernel
theorem part33826 : scan (.fork 59 deck) 1 7 5 f33826 4 7474 5836 = true := by decide +kernel
theorem part33830 : scan (.fork 59 deck) 1 7 5 f33830 4 11474 5840 = true := by decide +kernel
theorem part33834 : scan (.fork 59 deck) 1 7 5 f33834 4 15474 5844 = true := by decide +kernel
theorem part33838 : scan (.fork 59 deck) 1 7 5 f33838 4 19474 5848 = true := by decide +kernel
theorem part1780 : scan (.fork 59 deck) 1 7 6 f1780 3 1474 583 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33821
  · apply takeCell
    · decide +kernel
    · exact part33822
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33825
  · apply takeCell
    · decide +kernel
    · exact part33826
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33830
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33834
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33838

theorem part33841 : scan (.fork 59 deck) 1 7 5 f33841 4 3574 5842 = true := by decide +kernel
theorem part33842 : scan (.fork 59 deck) 1 7 5 f33842 4 4574 5843 = true := by decide +kernel
theorem part33843 : scan (.fork 59 deck) 1 7 5 f33843 4 5574 5844 = true := by decide +kernel
theorem part33845 : scan (.fork 59 deck) 1 7 5 f33845 4 7574 5846 = true := by decide +kernel
theorem part33847 : scan (.fork 59 deck) 1 7 5 f33847 4 9574 5848 = true := by decide +kernel
theorem part33848 : scan (.fork 59 deck) 1 7 5 f33848 4 10574 5849 = true := by decide +kernel
theorem part33849 : scan (.fork 59 deck) 1 7 5 f33849 4 11574 5850 = true := by decide +kernel
theorem part33850 : scan (.fork 59 deck) 1 7 5 f33850 4 12574 5851 = true := by decide +kernel
theorem part33851 : scan (.fork 59 deck) 1 7 5 f33851 4 13574 5852 = true := by decide +kernel
theorem part33855 : scan (.fork 59 deck) 1 7 5 f33855 4 17574 5856 = true := by decide +kernel
theorem part1781 : scan (.fork 59 deck) 1 7 6 f1781 3 1574 584 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33841
  · apply takeCell
    · decide +kernel
    · exact part33842
  · apply takeCell
    · decide +kernel
    · exact part33843
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33845
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33847
  · apply takeCell
    · decide +kernel
    · exact part33848
  · apply takeCell
    · decide +kernel
    · exact part33849
  · apply takeCell
    · decide +kernel
    · exact part33850
  · apply takeCell
    · decide +kernel
    · exact part33851
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33855
  · decide +kernel
  · decide +kernel

theorem part1782 : scan (.fork 59 deck) 1 7 6 f1782 3 1674 585 = true := by decide +kernel
theorem part33900 : scan (.fork 59 deck) 1 7 5 f33900 4 5874 5874 = true := by decide +kernel
theorem part33901 : scan (.fork 59 deck) 1 7 5 f33901 4 6874 5875 = true := by decide +kernel
theorem part33902 : scan (.fork 59 deck) 1 7 5 f33902 4 7874 5876 = true := by decide +kernel
theorem part33905 : scan (.fork 59 deck) 1 7 5 f33905 4 10874 5879 = true := by decide +kernel
theorem part33906 : scan (.fork 59 deck) 1 7 5 f33906 4 11874 5880 = true := by decide +kernel
theorem part33909 : scan (.fork 59 deck) 1 7 5 f33909 4 14874 5883 = true := by decide +kernel
theorem part33910 : scan (.fork 59 deck) 1 7 5 f33910 4 15874 5884 = true := by decide +kernel
theorem part33911 : scan (.fork 59 deck) 1 7 5 f33911 4 16874 5885 = true := by decide +kernel
theorem part33914 : scan (.fork 59 deck) 1 7 5 f33914 4 19874 5888 = true := by decide +kernel
theorem part1784 : scan (.fork 59 deck) 1 7 6 f1784 3 1874 587 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33900
  · apply takeCell
    · decide +kernel
    · exact part33901
  · apply takeCell
    · decide +kernel
    · exact part33902
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33905
  · apply takeCell
    · decide +kernel
    · exact part33906
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33909
  · apply takeCell
    · decide +kernel
    · exact part33910
  · apply takeCell
    · decide +kernel
    · exact part33911
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33914

theorem part93 : scan (.fork 59 deck) 1 7 7 f93 2 174 57 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1767
  · apply takeCell
    · decide +kernel
    · exact part1768
  · apply takeCell
    · decide +kernel
    · exact part1769
  · apply takeCell
    · decide +kernel
    · exact part1770
  · apply takeCell
    · decide +kernel
    · exact part1771
  · apply takeCell
    · decide +kernel
    · exact part1772
  · apply takeCell
    · decide +kernel
    · exact part1773
  · apply takeCell
    · decide +kernel
    · exact part1774
  · apply takeCell
    · decide +kernel
    · exact part1775
  · apply takeCell
    · decide +kernel
    · exact part1776
  · apply takeCell
    · decide +kernel
    · exact part1777
  · apply takeCell
    · decide +kernel
    · exact part1778
  · apply takeCell
    · decide +kernel
    · exact part1779
  · apply takeCell
    · decide +kernel
    · exact part1780
  · apply takeCell
    · decide +kernel
    · exact part1781
  · apply takeCell
    · decide +kernel
    · exact part1782
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1784
  · decide +kernel

theorem part33961 : scan (.fork 59 deck) 1 7 5 f33961 4 8284 5818 = true := by decide +kernel
theorem part33962 : scan (.fork 59 deck) 1 7 5 f33962 4 9284 5819 = true := by decide +kernel
theorem part33964 : scan (.fork 59 deck) 1 7 5 f33964 4 11284 5821 = true := by decide +kernel
theorem part33968 : scan (.fork 59 deck) 1 7 5 f33968 4 15284 5825 = true := by decide +kernel
theorem part1787 : scan (.fork 59 deck) 1 7 6 f1787 3 284 581 = true := by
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
    · exact part33961
  · apply takeCell
    · decide +kernel
    · exact part33962
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33964
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33968
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part33972 : scan (.fork 59 deck) 1 7 5 f33972 4 384 5820 = true := by decide +kernel
theorem part33974 : scan (.fork 59 deck) 1 7 5 f33974 4 2384 5822 = true := by decide +kernel
theorem part33976 : scan (.fork 59 deck) 1 7 5 f33976 4 4384 5824 = true := by decide +kernel
theorem part33978 : scan (.fork 59 deck) 1 7 5 f33978 4 6384 5826 = true := by decide +kernel
theorem part33979 : scan (.fork 59 deck) 1 7 5 f33979 4 7384 5827 = true := by decide +kernel
theorem part33980 : scan (.fork 59 deck) 1 7 5 f33980 4 8384 5828 = true := by decide +kernel
theorem part33983 : scan (.fork 59 deck) 1 7 5 f33983 4 11384 5831 = true := by decide +kernel
theorem part33984 : scan (.fork 59 deck) 1 7 5 f33984 4 12384 5832 = true := by decide +kernel
theorem part33988 : scan (.fork 59 deck) 1 7 5 f33988 4 16384 5836 = true := by decide +kernel
theorem part1788 : scan (.fork 59 deck) 1 7 6 f1788 3 384 582 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part33972
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33974
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33976
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33978
  · apply takeCell
    · decide +kernel
    · exact part33979
  · apply takeCell
    · decide +kernel
    · exact part33980
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33983
  · apply takeCell
    · decide +kernel
    · exact part33984
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part33988
  · decide +kernel
  · decide +kernel

theorem part1789 : scan (.fork 59 deck) 1 7 6 f1789 3 484 583 = true := by decide +kernel
theorem part1791 : scan (.fork 59 deck) 1 7 6 f1791 3 684 585 = true := by decide +kernel
theorem part34050 : scan (.fork 59 deck) 1 7 5 f34050 4 2784 5862 = true := by decide +kernel
theorem part34051 : scan (.fork 59 deck) 1 7 5 f34051 4 3784 5863 = true := by decide +kernel
theorem part34052 : scan (.fork 59 deck) 1 7 5 f34052 4 4784 5864 = true := by decide +kernel
theorem part34054 : scan (.fork 59 deck) 1 7 5 f34054 4 6784 5866 = true := by decide +kernel
theorem part34055 : scan (.fork 59 deck) 1 7 5 f34055 4 7784 5867 = true := by decide +kernel
theorem part34056 : scan (.fork 59 deck) 1 7 5 f34056 4 8784 5868 = true := by decide +kernel
theorem part34058 : scan (.fork 59 deck) 1 7 5 f34058 4 10784 5870 = true := by decide +kernel
theorem part34059 : scan (.fork 59 deck) 1 7 5 f34059 4 11784 5871 = true := by decide +kernel
theorem part34060 : scan (.fork 59 deck) 1 7 5 f34060 4 12784 5872 = true := by decide +kernel
theorem part34064 : scan (.fork 59 deck) 1 7 5 f34064 4 16784 5876 = true := by decide +kernel
theorem part1792 : scan (.fork 59 deck) 1 7 6 f1792 3 784 586 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34050
  · apply takeCell
    · decide +kernel
    · exact part34051
  · apply takeCell
    · decide +kernel
    · exact part34052
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34054
  · apply takeCell
    · decide +kernel
    · exact part34055
  · apply takeCell
    · decide +kernel
    · exact part34056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34058
  · apply takeCell
    · decide +kernel
    · exact part34059
  · apply takeCell
    · decide +kernel
    · exact part34060
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34064
  · decide +kernel
  · decide +kernel

theorem part1793 : scan (.fork 59 deck) 1 7 6 f1793 3 884 587 = true := by decide +kernel
theorem part1794 : scan (.fork 59 deck) 1 7 6 f1794 3 984 588 = true := by decide +kernel
theorem part1795 : scan (.fork 59 deck) 1 7 6 f1795 3 1084 589 = true := by decide +kernel
theorem part34130 : scan (.fork 59 deck) 1 7 5 f34130 4 7184 5906 = true := by decide +kernel
theorem part34132 : scan (.fork 59 deck) 1 7 5 f34132 4 9184 5908 = true := by decide +kernel
theorem part34136 : scan (.fork 59 deck) 1 7 5 f34136 4 13184 5912 = true := by decide +kernel
theorem part34138 : scan (.fork 59 deck) 1 7 5 f34138 4 15184 5914 = true := by decide +kernel
theorem part34140 : scan (.fork 59 deck) 1 7 5 f34140 4 17184 5916 = true := by decide +kernel
theorem part1796 : scan (.fork 59 deck) 1 7 6 f1796 3 1184 590 = true := by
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
    · exact part34130
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34132
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34136
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34138
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34140
  · decide +kernel
  · decide +kernel

theorem part34143 : scan (.fork 59 deck) 1 7 5 f34143 4 1284 5910 = true := by decide +kernel
theorem part34146 : scan (.fork 59 deck) 1 7 5 f34146 4 4284 5913 = true := by decide +kernel
theorem part34147 : scan (.fork 59 deck) 1 7 5 f34147 4 5284 5914 = true := by decide +kernel
theorem part34150 : scan (.fork 59 deck) 1 7 5 f34150 4 8284 5917 = true := by decide +kernel
theorem part34151 : scan (.fork 59 deck) 1 7 5 f34151 4 9284 5918 = true := by decide +kernel
theorem part34152 : scan (.fork 59 deck) 1 7 5 f34152 4 10284 5919 = true := by decide +kernel
theorem part34155 : scan (.fork 59 deck) 1 7 5 f34155 4 13284 5922 = true := by decide +kernel
theorem part34156 : scan (.fork 59 deck) 1 7 5 f34156 4 14284 5923 = true := by decide +kernel
theorem part34159 : scan (.fork 59 deck) 1 7 5 f34159 4 17284 5926 = true := by decide +kernel
theorem part34160 : scan (.fork 59 deck) 1 7 5 f34160 4 18284 5927 = true := by decide +kernel
theorem part1797 : scan (.fork 59 deck) 1 7 6 f1797 3 1284 591 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part34143
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34146
  · apply takeCell
    · decide +kernel
    · exact part34147
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34150
  · apply takeCell
    · decide +kernel
    · exact part34151
  · apply takeCell
    · decide +kernel
    · exact part34152
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34155
  · apply takeCell
    · decide +kernel
    · exact part34156
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34159
  · apply takeCell
    · decide +kernel
    · exact part34160
  · decide +kernel

theorem part649120 : scan (.fork 59 deck) 1 7 4 f649120 5 43384 59224 = true := by decide +kernel
theorem part649124 : scan (.fork 59 deck) 1 7 4 f649124 5 83384 59228 = true := by decide +kernel
theorem part649125 : scan (.fork 59 deck) 1 7 4 f649125 5 93384 59229 = true := by decide +kernel
theorem part34164 : scan (.fork 59 deck) 1 7 5 f34164 4 3384 5922 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part649120
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part649124
  · apply takeCell
    · decide +kernel
    · exact part649125
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34165 : scan (.fork 59 deck) 1 7 5 f34165 4 4384 5923 = true := by decide +kernel
theorem part34166 : scan (.fork 59 deck) 1 7 5 f34166 4 5384 5924 = true := by decide +kernel
theorem part34168 : scan (.fork 59 deck) 1 7 5 f34168 4 7384 5926 = true := by decide +kernel
theorem part34169 : scan (.fork 59 deck) 1 7 5 f34169 4 8384 5927 = true := by decide +kernel
theorem part34170 : scan (.fork 59 deck) 1 7 5 f34170 4 9384 5928 = true := by decide +kernel
theorem part34171 : scan (.fork 59 deck) 1 7 5 f34171 4 10384 5929 = true := by decide +kernel
theorem part34172 : scan (.fork 59 deck) 1 7 5 f34172 4 11384 5930 = true := by decide +kernel
theorem part34180 : scan (.fork 59 deck) 1 7 5 f34180 4 19384 5938 = true := by decide +kernel
theorem part1798 : scan (.fork 59 deck) 1 7 6 f1798 3 1384 592 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34164
  · apply takeCell
    · decide +kernel
    · exact part34165
  · apply takeCell
    · decide +kernel
    · exact part34166
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34168
  · apply takeCell
    · decide +kernel
    · exact part34169
  · apply takeCell
    · decide +kernel
    · exact part34170
  · apply takeCell
    · decide +kernel
    · exact part34171
  · apply takeCell
    · decide +kernel
    · exact part34172
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34180

theorem part1799 : scan (.fork 59 deck) 1 7 6 f1799 3 1484 593 = true := by decide +kernel
theorem part34242 : scan (.fork 59 deck) 1 7 5 f34242 4 5784 5964 = true := by decide +kernel
theorem part34244 : scan (.fork 59 deck) 1 7 5 f34244 4 7784 5966 = true := by decide +kernel
theorem part34245 : scan (.fork 59 deck) 1 7 5 f34245 4 8784 5967 = true := by decide +kernel
theorem part34246 : scan (.fork 59 deck) 1 7 5 f34246 4 9784 5968 = true := by decide +kernel
theorem part34248 : scan (.fork 59 deck) 1 7 5 f34248 4 11784 5970 = true := by decide +kernel
theorem part34250 : scan (.fork 59 deck) 1 7 5 f34250 4 13784 5972 = true := by decide +kernel
theorem part1802 : scan (.fork 59 deck) 1 7 6 f1802 3 1784 596 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34244
  · apply takeCell
    · decide +kernel
    · exact part34245
  · apply takeCell
    · decide +kernel
    · exact part34246
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34248
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34250
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part34278 : scan (.fork 59 deck) 1 7 5 f34278 4 3984 5982 = true := by decide +kernel
theorem part34280 : scan (.fork 59 deck) 1 7 5 f34280 4 5984 5984 = true := by decide +kernel
theorem part34282 : scan (.fork 59 deck) 1 7 5 f34282 4 7984 5986 = true := by decide +kernel
theorem part34290 : scan (.fork 59 deck) 1 7 5 f34290 4 15984 5994 = true := by decide +kernel
theorem part34292 : scan (.fork 59 deck) 1 7 5 f34292 4 17984 5996 = true := by decide +kernel
theorem part34294 : scan (.fork 59 deck) 1 7 5 f34294 4 19984 5998 = true := by decide +kernel
theorem part1804 : scan (.fork 59 deck) 1 7 6 f1804 3 1984 598 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34278
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34282
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34290
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34292
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34294

theorem part94 : scan (.fork 59 deck) 1 7 7 f94 2 184 58 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1787
  · apply takeCell
    · decide +kernel
    · exact part1788
  · apply takeCell
    · decide +kernel
    · exact part1789
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1791
  · apply takeCell
    · decide +kernel
    · exact part1792
  · apply takeCell
    · decide +kernel
    · exact part1793
  · apply takeCell
    · decide +kernel
    · exact part1794
  · apply takeCell
    · decide +kernel
    · exact part1795
  · apply takeCell
    · decide +kernel
    · exact part1796
  · apply takeCell
    · decide +kernel
    · exact part1797
  · apply takeCell
    · decide +kernel
    · exact part1798
  · apply takeCell
    · decide +kernel
    · exact part1799
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1802
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1804

theorem part4 : scan (.fork 59 deck) 1 7 8 f4 1 4 4 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part76
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78
  · apply takeCell
    · decide +kernel
    · exact part79
  · apply takeCell
    · decide +kernel
    · exact part80
  · apply takeCell
    · decide +kernel
    · exact part81
  · apply takeCell
    · decide +kernel
    · exact part82
  · apply takeCell
    · decide +kernel
    · exact part83
  · apply takeCell
    · decide +kernel
    · exact part84
  · apply takeCell
    · decide +kernel
    · exact part85
  · apply takeCell
    · decide +kernel
    · exact part86
  · apply takeCell
    · decide +kernel
    · exact part87
  · apply takeCell
    · decide +kernel
    · exact part88
  · apply takeCell
    · decide +kernel
    · exact part89
  · apply takeCell
    · decide +kernel
    · exact part90
  · apply takeCell
    · decide +kernel
    · exact part91
  · apply takeCell
    · decide +kernel
    · exact part92
  · apply takeCell
    · decide +kernel
    · exact part93
  · apply takeCell
    · decide +kernel
    · exact part94

end FourPhase.Prefix.Numeric.CardsSeven
