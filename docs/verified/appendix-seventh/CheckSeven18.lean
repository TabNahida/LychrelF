import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part6512 : scan (.fork 59 deck) 1 7 6 f6512 3 1418 1814 = true := by decide +kernel
theorem part6513 : scan (.fork 59 deck) 1 7 6 f6513 3 1518 1815 = true := by decide +kernel
theorem part6514 : scan (.fork 59 deck) 1 7 6 f6514 3 1618 1816 = true := by decide +kernel
theorem part6515 : scan (.fork 59 deck) 1 7 6 f6515 3 1718 1817 = true := by decide +kernel
theorem part6516 : scan (.fork 59 deck) 1 7 6 f6516 3 1818 1818 = true := by decide +kernel
theorem part342 : scan (.fork 59 deck) 1 7 7 f342 2 18 180 = true := by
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
    · exact part6512
  · apply takeCell
    · decide +kernel
    · exact part6513
  · apply takeCell
    · decide +kernel
    · exact part6514
  · apply takeCell
    · decide +kernel
    · exact part6515
  · apply takeCell
    · decide +kernel
    · exact part6516

theorem part6517 : scan (.fork 59 deck) 1 7 6 f6517 3 28 1810 = true := by decide +kernel
theorem part6518 : scan (.fork 59 deck) 1 7 6 f6518 3 128 1811 = true := by decide +kernel
theorem part6519 : scan (.fork 59 deck) 1 7 6 f6519 3 228 1812 = true := by decide +kernel
theorem part6523 : scan (.fork 59 deck) 1 7 6 f6523 3 628 1816 = true := by decide +kernel
theorem part123976 : scan (.fork 59 deck) 1 7 5 f123976 4 1828 18181 = true := by decide +kernel
theorem part123977 : scan (.fork 59 deck) 1 7 5 f123977 4 2828 18182 = true := by decide +kernel
theorem part123984 : scan (.fork 59 deck) 1 7 5 f123984 4 9828 18189 = true := by decide +kernel
theorem part123987 : scan (.fork 59 deck) 1 7 5 f123987 4 12828 18192 = true := by decide +kernel
theorem part6525 : scan (.fork 59 deck) 1 7 6 f6525 3 828 1818 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part123976
  · apply takeCell
    · decide +kernel
    · exact part123977
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part123984
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part123987
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part123994 : scan (.fork 59 deck) 1 7 5 f123994 4 928 18190 = true := by decide +kernel
theorem part123997 : scan (.fork 59 deck) 1 7 5 f123997 4 3928 18193 = true := by decide +kernel
theorem part124000 : scan (.fork 59 deck) 1 7 5 f124000 4 6928 18196 = true := by decide +kernel
theorem part124001 : scan (.fork 59 deck) 1 7 5 f124001 4 7928 18197 = true := by decide +kernel
theorem part124002 : scan (.fork 59 deck) 1 7 5 f124002 4 8928 18198 = true := by decide +kernel
theorem part124003 : scan (.fork 59 deck) 1 7 5 f124003 4 9928 18199 = true := by decide +kernel
theorem part6526 : scan (.fork 59 deck) 1 7 6 f6526 3 928 1819 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part123994
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part123997
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124000
  · apply takeCell
    · decide +kernel
    · exact part124001
  · apply takeCell
    · decide +kernel
    · exact part124002
  · apply takeCell
    · decide +kernel
    · exact part124003
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6529 : scan (.fork 59 deck) 1 7 6 f6529 3 1228 1822 = true := by decide +kernel
theorem part6531 : scan (.fork 59 deck) 1 7 6 f6531 3 1428 1824 = true := by decide +kernel
theorem part6532 : scan (.fork 59 deck) 1 7 6 f6532 3 1528 1825 = true := by decide +kernel
theorem part6534 : scan (.fork 59 deck) 1 7 6 f6534 3 1728 1827 = true := by decide +kernel
theorem part343 : scan (.fork 59 deck) 1 7 7 f343 2 28 181 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6517
  · apply takeCell
    · decide +kernel
    · exact part6518
  · apply takeCell
    · decide +kernel
    · exact part6519
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6523
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6525
  · apply takeCell
    · decide +kernel
    · exact part6526
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6529
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6531
  · apply takeCell
    · decide +kernel
    · exact part6532
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6534
  · decide +kernel

theorem part6536 : scan (.fork 59 deck) 1 7 6 f6536 3 38 1820 = true := by decide +kernel
theorem part6538 : scan (.fork 59 deck) 1 7 6 f6538 3 238 1822 = true := by decide +kernel
theorem part6539 : scan (.fork 59 deck) 1 7 6 f6539 3 338 1823 = true := by decide +kernel
theorem part6540 : scan (.fork 59 deck) 1 7 6 f6540 3 438 1824 = true := by decide +kernel
theorem part6541 : scan (.fork 59 deck) 1 7 6 f6541 3 538 1825 = true := by decide +kernel
theorem part6547 : scan (.fork 59 deck) 1 7 6 f6547 3 1138 1831 = true := by decide +kernel
theorem part6548 : scan (.fork 59 deck) 1 7 6 f6548 3 1238 1832 = true := by decide +kernel
theorem part6549 : scan (.fork 59 deck) 1 7 6 f6549 3 1338 1833 = true := by decide +kernel
theorem part6552 : scan (.fork 59 deck) 1 7 6 f6552 3 1638 1836 = true := by decide +kernel
theorem part6553 : scan (.fork 59 deck) 1 7 6 f6553 3 1738 1837 = true := by decide +kernel
theorem part6554 : scan (.fork 59 deck) 1 7 6 f6554 3 1838 1838 = true := by decide +kernel
theorem part344 : scan (.fork 59 deck) 1 7 7 f344 2 38 182 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6536
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6538
  · apply takeCell
    · decide +kernel
    · exact part6539
  · apply takeCell
    · decide +kernel
    · exact part6540
  · apply takeCell
    · decide +kernel
    · exact part6541
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6547
  · apply takeCell
    · decide +kernel
    · exact part6548
  · apply takeCell
    · decide +kernel
    · exact part6549
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6552
  · apply takeCell
    · decide +kernel
    · exact part6553
  · apply takeCell
    · decide +kernel
    · exact part6554

theorem part6555 : scan (.fork 59 deck) 1 7 6 f6555 3 48 1830 = true := by decide +kernel
theorem part6556 : scan (.fork 59 deck) 1 7 6 f6556 3 148 1831 = true := by decide +kernel
theorem part6558 : scan (.fork 59 deck) 1 7 6 f6558 3 348 1833 = true := by decide +kernel
theorem part6559 : scan (.fork 59 deck) 1 7 6 f6559 3 448 1834 = true := by decide +kernel
theorem part124641 : scan (.fork 59 deck) 1 7 5 f124641 4 1548 18351 = true := by decide +kernel
theorem part124642 : scan (.fork 59 deck) 1 7 5 f124642 4 2548 18352 = true := by decide +kernel
theorem part124645 : scan (.fork 59 deck) 1 7 5 f124645 4 5548 18355 = true := by decide +kernel
theorem part124649 : scan (.fork 59 deck) 1 7 5 f124649 4 9548 18359 = true := by decide +kernel
theorem part124650 : scan (.fork 59 deck) 1 7 5 f124650 4 10548 18360 = true := by decide +kernel
theorem part124652 : scan (.fork 59 deck) 1 7 5 f124652 4 12548 18362 = true := by decide +kernel
theorem part124658 : scan (.fork 59 deck) 1 7 5 f124658 4 18548 18368 = true := by decide +kernel
theorem part6560 : scan (.fork 59 deck) 1 7 6 f6560 3 548 1835 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124641
  · apply takeCell
    · decide +kernel
    · exact part124642
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124645
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124649
  · apply takeCell
    · decide +kernel
    · exact part124650
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124652
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124658

theorem part124662 : scan (.fork 59 deck) 1 7 5 f124662 4 3648 18363 = true := by decide +kernel
theorem part124663 : scan (.fork 59 deck) 1 7 5 f124663 4 4648 18364 = true := by decide +kernel
theorem part124666 : scan (.fork 59 deck) 1 7 5 f124666 4 7648 18367 = true := by decide +kernel
theorem part124667 : scan (.fork 59 deck) 1 7 5 f124667 4 8648 18368 = true := by decide +kernel
theorem part124668 : scan (.fork 59 deck) 1 7 5 f124668 4 9648 18369 = true := by decide +kernel
theorem part124675 : scan (.fork 59 deck) 1 7 5 f124675 4 16648 18376 = true := by decide +kernel
theorem part6561 : scan (.fork 59 deck) 1 7 6 f6561 3 648 1836 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124662
  · apply takeCell
    · decide +kernel
    · exact part124663
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124666
  · apply takeCell
    · decide +kernel
    · exact part124667
  · apply takeCell
    · decide +kernel
    · exact part124668
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124675
  · decide +kernel
  · decide +kernel

theorem part124682 : scan (.fork 59 deck) 1 7 5 f124682 4 4748 18374 = true := by decide +kernel
theorem part124683 : scan (.fork 59 deck) 1 7 5 f124683 4 5748 18375 = true := by decide +kernel
theorem part124686 : scan (.fork 59 deck) 1 7 5 f124686 4 8748 18378 = true := by decide +kernel
theorem part124692 : scan (.fork 59 deck) 1 7 5 f124692 4 14748 18384 = true := by decide +kernel
theorem part124695 : scan (.fork 59 deck) 1 7 5 f124695 4 17748 18387 = true := by decide +kernel
theorem part6562 : scan (.fork 59 deck) 1 7 6 f6562 3 748 1837 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124682
  · apply takeCell
    · decide +kernel
    · exact part124683
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124686
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124692
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part124695
  · decide +kernel

theorem part6564 : scan (.fork 59 deck) 1 7 6 f6564 3 948 1839 = true := by decide +kernel
theorem part6569 : scan (.fork 59 deck) 1 7 6 f6569 3 1448 1844 = true := by decide +kernel
theorem part6570 : scan (.fork 59 deck) 1 7 6 f6570 3 1548 1845 = true := by decide +kernel
theorem part6571 : scan (.fork 59 deck) 1 7 6 f6571 3 1648 1846 = true := by decide +kernel
theorem part6572 : scan (.fork 59 deck) 1 7 6 f6572 3 1748 1847 = true := by decide +kernel
theorem part345 : scan (.fork 59 deck) 1 7 7 f345 2 48 183 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6555
  · apply takeCell
    · decide +kernel
    · exact part6556
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6558
  · apply takeCell
    · decide +kernel
    · exact part6559
  · apply takeCell
    · decide +kernel
    · exact part6560
  · apply takeCell
    · decide +kernel
    · exact part6561
  · apply takeCell
    · decide +kernel
    · exact part6562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6564
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6569
  · apply takeCell
    · decide +kernel
    · exact part6570
  · apply takeCell
    · decide +kernel
    · exact part6571
  · apply takeCell
    · decide +kernel
    · exact part6572
  · decide +kernel

theorem part346 : scan (.fork 59 deck) 1 7 7 f346 2 58 184 = true := by decide +kernel
theorem part125438 : scan (.fork 59 deck) 1 7 5 f125438 4 968 18590 = true := by decide +kernel
theorem part125440 : scan (.fork 59 deck) 1 7 5 f125440 4 2968 18592 = true := by decide +kernel
theorem part125442 : scan (.fork 59 deck) 1 7 5 f125442 4 4968 18594 = true := by decide +kernel
theorem part125443 : scan (.fork 59 deck) 1 7 5 f125443 4 5968 18595 = true := by decide +kernel
theorem part125444 : scan (.fork 59 deck) 1 7 5 f125444 4 6968 18596 = true := by decide +kernel
theorem part125446 : scan (.fork 59 deck) 1 7 5 f125446 4 8968 18598 = true := by decide +kernel
theorem part125447 : scan (.fork 59 deck) 1 7 5 f125447 4 9968 18599 = true := by decide +kernel
theorem part125451 : scan (.fork 59 deck) 1 7 5 f125451 4 13968 18603 = true := by decide +kernel
theorem part125454 : scan (.fork 59 deck) 1 7 5 f125454 4 16968 18606 = true := by decide +kernel
theorem part6602 : scan (.fork 59 deck) 1 7 6 f6602 3 968 1859 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part125438
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125440
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125442
  · apply takeCell
    · decide +kernel
    · exact part125443
  · apply takeCell
    · decide +kernel
    · exact part125444
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125446
  · apply takeCell
    · decide +kernel
    · exact part125447
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125451
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125454
  · decide +kernel
  · decide +kernel

theorem part125458 : scan (.fork 59 deck) 1 7 5 f125458 4 2068 18601 = true := by decide +kernel
theorem part125459 : scan (.fork 59 deck) 1 7 5 f125459 4 3068 18602 = true := by decide +kernel
theorem part125464 : scan (.fork 59 deck) 1 7 5 f125464 4 8068 18607 = true := by decide +kernel
theorem part125466 : scan (.fork 59 deck) 1 7 5 f125466 4 10068 18609 = true := by decide +kernel
theorem part125467 : scan (.fork 59 deck) 1 7 5 f125467 4 11068 18610 = true := by decide +kernel
theorem part125468 : scan (.fork 59 deck) 1 7 5 f125468 4 12068 18611 = true := by decide +kernel
theorem part125471 : scan (.fork 59 deck) 1 7 5 f125471 4 15068 18614 = true := by decide +kernel
theorem part125472 : scan (.fork 59 deck) 1 7 5 f125472 4 16068 18615 = true := by decide +kernel
theorem part6603 : scan (.fork 59 deck) 1 7 6 f6603 3 1068 1860 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125458
  · apply takeCell
    · decide +kernel
    · exact part125459
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125464
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125466
  · apply takeCell
    · decide +kernel
    · exact part125467
  · apply takeCell
    · decide +kernel
    · exact part125468
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125471
  · apply takeCell
    · decide +kernel
    · exact part125472
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6604 : scan (.fork 59 deck) 1 7 6 f6604 3 1168 1861 = true := by decide +kernel
theorem part6607 : scan (.fork 59 deck) 1 7 6 f6607 3 1468 1864 = true := by decide +kernel
theorem part6608 : scan (.fork 59 deck) 1 7 6 f6608 3 1568 1865 = true := by decide +kernel
theorem part6609 : scan (.fork 59 deck) 1 7 6 f6609 3 1668 1866 = true := by decide +kernel
theorem part6610 : scan (.fork 59 deck) 1 7 6 f6610 3 1768 1867 = true := by decide +kernel
theorem part347 : scan (.fork 59 deck) 1 7 7 f347 2 68 185 = true := by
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
    · exact part6602
  · apply takeCell
    · decide +kernel
    · exact part6603
  · apply takeCell
    · decide +kernel
    · exact part6604
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6607
  · apply takeCell
    · decide +kernel
    · exact part6608
  · apply takeCell
    · decide +kernel
    · exact part6609
  · apply takeCell
    · decide +kernel
    · exact part6610
  · decide +kernel

theorem part125628 : scan (.fork 59 deck) 1 7 5 f125628 4 78 18600 = true := by decide +kernel
theorem part125629 : scan (.fork 59 deck) 1 7 5 f125629 4 1078 18601 = true := by decide +kernel
theorem part125632 : scan (.fork 59 deck) 1 7 5 f125632 4 4078 18604 = true := by decide +kernel
theorem part125634 : scan (.fork 59 deck) 1 7 5 f125634 4 6078 18606 = true := by decide +kernel
theorem part125636 : scan (.fork 59 deck) 1 7 5 f125636 4 8078 18608 = true := by decide +kernel
theorem part125638 : scan (.fork 59 deck) 1 7 5 f125638 4 10078 18610 = true := by decide +kernel
theorem part6612 : scan (.fork 59 deck) 1 7 6 f6612 3 78 1860 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part125628
  · apply takeCell
    · decide +kernel
    · exact part125629
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125632
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125634
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125636
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125638
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6614 : scan (.fork 59 deck) 1 7 6 f6614 3 278 1862 = true := by decide +kernel
theorem part6615 : scan (.fork 59 deck) 1 7 6 f6615 3 378 1863 = true := by decide +kernel
theorem part125704 : scan (.fork 59 deck) 1 7 5 f125704 4 478 18640 = true := by decide +kernel
theorem part125708 : scan (.fork 59 deck) 1 7 5 f125708 4 4478 18644 = true := by decide +kernel
theorem part125709 : scan (.fork 59 deck) 1 7 5 f125709 4 5478 18645 = true := by decide +kernel
theorem part125712 : scan (.fork 59 deck) 1 7 5 f125712 4 8478 18648 = true := by decide +kernel
theorem part125713 : scan (.fork 59 deck) 1 7 5 f125713 4 9478 18649 = true := by decide +kernel
theorem part125716 : scan (.fork 59 deck) 1 7 5 f125716 4 12478 18652 = true := by decide +kernel
theorem part125717 : scan (.fork 59 deck) 1 7 5 f125717 4 13478 18653 = true := by decide +kernel
theorem part6616 : scan (.fork 59 deck) 1 7 6 f6616 3 478 1864 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part125704
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125708
  · apply takeCell
    · decide +kernel
    · exact part125709
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125712
  · apply takeCell
    · decide +kernel
    · exact part125713
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125716
  · apply takeCell
    · decide +kernel
    · exact part125717
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6618 : scan (.fork 59 deck) 1 7 6 f6618 3 678 1866 = true := by decide +kernel
theorem part6619 : scan (.fork 59 deck) 1 7 6 f6619 3 778 1867 = true := by decide +kernel
theorem part125780 : scan (.fork 59 deck) 1 7 5 f125780 4 878 18680 = true := by decide +kernel
theorem part125783 : scan (.fork 59 deck) 1 7 5 f125783 4 3878 18683 = true := by decide +kernel
theorem part125788 : scan (.fork 59 deck) 1 7 5 f125788 4 8878 18688 = true := by decide +kernel
theorem part125792 : scan (.fork 59 deck) 1 7 5 f125792 4 12878 18692 = true := by decide +kernel
theorem part125796 : scan (.fork 59 deck) 1 7 5 f125796 4 16878 18696 = true := by decide +kernel
theorem part125798 : scan (.fork 59 deck) 1 7 5 f125798 4 18878 18698 = true := by decide +kernel
theorem part6620 : scan (.fork 59 deck) 1 7 6 f6620 3 878 1868 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part125780
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125783
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125788
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125792
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125796
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125798

theorem part6623 : scan (.fork 59 deck) 1 7 6 f6623 3 1178 1871 = true := by decide +kernel
theorem part6624 : scan (.fork 59 deck) 1 7 6 f6624 3 1278 1872 = true := by decide +kernel
theorem part6625 : scan (.fork 59 deck) 1 7 6 f6625 3 1378 1873 = true := by decide +kernel
theorem part125918 : scan (.fork 59 deck) 1 7 5 f125918 4 6578 18755 = true := by decide +kernel
theorem part125924 : scan (.fork 59 deck) 1 7 5 f125924 4 12578 18761 = true := by decide +kernel
theorem part125927 : scan (.fork 59 deck) 1 7 5 f125927 4 15578 18764 = true := by decide +kernel
theorem part125928 : scan (.fork 59 deck) 1 7 5 f125928 4 16578 18765 = true := by decide +kernel
theorem part125929 : scan (.fork 59 deck) 1 7 5 f125929 4 17578 18766 = true := by decide +kernel
theorem part6627 : scan (.fork 59 deck) 1 7 6 f6627 3 1578 1875 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125918
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125924
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part125927
  · apply takeCell
    · decide +kernel
    · exact part125928
  · apply takeCell
    · decide +kernel
    · exact part125929
  · decide +kernel
  · decide +kernel

theorem part6628 : scan (.fork 59 deck) 1 7 6 f6628 3 1678 1876 = true := by decide +kernel
theorem part6629 : scan (.fork 59 deck) 1 7 6 f6629 3 1778 1877 = true := by decide +kernel
theorem part348 : scan (.fork 59 deck) 1 7 7 f348 2 78 186 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6612
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6614
  · apply takeCell
    · decide +kernel
    · exact part6615
  · apply takeCell
    · decide +kernel
    · exact part6616
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6618
  · apply takeCell
    · decide +kernel
    · exact part6619
  · apply takeCell
    · decide +kernel
    · exact part6620
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6623
  · apply takeCell
    · decide +kernel
    · exact part6624
  · apply takeCell
    · decide +kernel
    · exact part6625
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6627
  · apply takeCell
    · decide +kernel
    · exact part6628
  · apply takeCell
    · decide +kernel
    · exact part6629
  · decide +kernel

theorem part349 : scan (.fork 59 deck) 1 7 7 f349 2 88 187 = true := by decide +kernel
theorem part350 : scan (.fork 59 deck) 1 7 7 f350 2 98 188 = true := by decide +kernel
theorem part6675 : scan (.fork 59 deck) 1 7 6 f6675 3 708 1896 = true := by decide +kernel
theorem part6676 : scan (.fork 59 deck) 1 7 6 f6676 3 808 1897 = true := by decide +kernel
theorem part6677 : scan (.fork 59 deck) 1 7 6 f6677 3 908 1898 = true := by decide +kernel
theorem part126885 : scan (.fork 59 deck) 1 7 5 f126885 4 4008 18993 = true := by decide +kernel
theorem part126886 : scan (.fork 59 deck) 1 7 5 f126886 4 5008 18994 = true := by decide +kernel
theorem part126891 : scan (.fork 59 deck) 1 7 5 f126891 4 10008 18999 = true := by decide +kernel
theorem part126894 : scan (.fork 59 deck) 1 7 5 f126894 4 13008 19002 = true := by decide +kernel
theorem part126895 : scan (.fork 59 deck) 1 7 5 f126895 4 14008 19003 = true := by decide +kernel
theorem part126896 : scan (.fork 59 deck) 1 7 5 f126896 4 15008 19004 = true := by decide +kernel
theorem part126898 : scan (.fork 59 deck) 1 7 5 f126898 4 17008 19006 = true := by decide +kernel
theorem part6678 : scan (.fork 59 deck) 1 7 6 f6678 3 1008 1899 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126885
  · apply takeCell
    · decide +kernel
    · exact part126886
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126891
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126894
  · apply takeCell
    · decide +kernel
    · exact part126895
  · apply takeCell
    · decide +kernel
    · exact part126896
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126898
  · decide +kernel
  · decide +kernel

theorem part6680 : scan (.fork 59 deck) 1 7 6 f6680 3 1208 1901 = true := by decide +kernel
theorem part6681 : scan (.fork 59 deck) 1 7 6 f6681 3 1308 1902 = true := by decide +kernel
theorem part6682 : scan (.fork 59 deck) 1 7 6 f6682 3 1408 1903 = true := by decide +kernel
theorem part126978 : scan (.fork 59 deck) 1 7 5 f126978 4 2508 19041 = true := by decide +kernel
theorem part126979 : scan (.fork 59 deck) 1 7 5 f126979 4 3508 19042 = true := by decide +kernel
theorem part126980 : scan (.fork 59 deck) 1 7 5 f126980 4 4508 19043 = true := by decide +kernel
theorem part126981 : scan (.fork 59 deck) 1 7 5 f126981 4 5508 19044 = true := by decide +kernel
theorem part126982 : scan (.fork 59 deck) 1 7 5 f126982 4 6508 19045 = true := by decide +kernel
theorem part126983 : scan (.fork 59 deck) 1 7 5 f126983 4 7508 19046 = true := by decide +kernel
theorem part126986 : scan (.fork 59 deck) 1 7 5 f126986 4 10508 19049 = true := by decide +kernel
theorem part126990 : scan (.fork 59 deck) 1 7 5 f126990 4 14508 19053 = true := by decide +kernel
theorem part126994 : scan (.fork 59 deck) 1 7 5 f126994 4 18508 19057 = true := by decide +kernel
theorem part126995 : scan (.fork 59 deck) 1 7 5 f126995 4 19508 19058 = true := by decide +kernel
theorem part6683 : scan (.fork 59 deck) 1 7 6 f6683 3 1508 1904 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126978
  · apply takeCell
    · decide +kernel
    · exact part126979
  · apply takeCell
    · decide +kernel
    · exact part126980
  · apply takeCell
    · decide +kernel
    · exact part126981
  · apply takeCell
    · decide +kernel
    · exact part126982
  · apply takeCell
    · decide +kernel
    · exact part126983
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126986
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126990
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126994
  · apply takeCell
    · decide +kernel
    · exact part126995

theorem part126996 : scan (.fork 59 deck) 1 7 5 f126996 4 1608 19050 = true := by decide +kernel
theorem part126998 : scan (.fork 59 deck) 1 7 5 f126998 4 3608 19052 = true := by decide +kernel
theorem part126999 : scan (.fork 59 deck) 1 7 5 f126999 4 4608 19053 = true := by decide +kernel
theorem part127004 : scan (.fork 59 deck) 1 7 5 f127004 4 9608 19058 = true := by decide +kernel
theorem part127006 : scan (.fork 59 deck) 1 7 5 f127006 4 11608 19060 = true := by decide +kernel
theorem part127010 : scan (.fork 59 deck) 1 7 5 f127010 4 15608 19064 = true := by decide +kernel
theorem part127011 : scan (.fork 59 deck) 1 7 5 f127011 4 16608 19065 = true := by decide +kernel
theorem part127012 : scan (.fork 59 deck) 1 7 5 f127012 4 17608 19066 = true := by decide +kernel
theorem part6684 : scan (.fork 59 deck) 1 7 6 f6684 3 1608 1905 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part126996
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part126998
  · apply takeCell
    · decide +kernel
    · exact part126999
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127004
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127006
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127010
  · apply takeCell
    · decide +kernel
    · exact part127011
  · apply takeCell
    · decide +kernel
    · exact part127012
  · decide +kernel
  · decide +kernel

theorem part127016 : scan (.fork 59 deck) 1 7 5 f127016 4 2708 19061 = true := by decide +kernel
theorem part127024 : scan (.fork 59 deck) 1 7 5 f127024 4 10708 19069 = true := by decide +kernel
theorem part127026 : scan (.fork 59 deck) 1 7 5 f127026 4 12708 19071 = true := by decide +kernel
theorem part127027 : scan (.fork 59 deck) 1 7 5 f127027 4 13708 19072 = true := by decide +kernel
theorem part6685 : scan (.fork 59 deck) 1 7 6 f6685 3 1708 1906 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127016
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127024
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127026
  · apply takeCell
    · decide +kernel
    · exact part127027
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part127034 : scan (.fork 59 deck) 1 7 5 f127034 4 1808 19070 = true := by decide +kernel
theorem part127042 : scan (.fork 59 deck) 1 7 5 f127042 4 9808 19078 = true := by decide +kernel
theorem part127043 : scan (.fork 59 deck) 1 7 5 f127043 4 10808 19079 = true := by decide +kernel
theorem part127044 : scan (.fork 59 deck) 1 7 5 f127044 4 11808 19080 = true := by decide +kernel
theorem part127045 : scan (.fork 59 deck) 1 7 5 f127045 4 12808 19081 = true := by decide +kernel
theorem part127047 : scan (.fork 59 deck) 1 7 5 f127047 4 14808 19083 = true := by decide +kernel
theorem part127049 : scan (.fork 59 deck) 1 7 5 f127049 4 16808 19085 = true := by decide +kernel
theorem part6686 : scan (.fork 59 deck) 1 7 6 f6686 3 1808 1907 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part127034
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127042
  · apply takeCell
    · decide +kernel
    · exact part127043
  · apply takeCell
    · decide +kernel
    · exact part127044
  · apply takeCell
    · decide +kernel
    · exact part127045
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127047
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127049
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part351 : scan (.fork 59 deck) 1 7 7 f351 2 108 189 = true := by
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
    · exact part6675
  · apply takeCell
    · decide +kernel
    · exact part6676
  · apply takeCell
    · decide +kernel
    · exact part6677
  · apply takeCell
    · decide +kernel
    · exact part6678
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6680
  · apply takeCell
    · decide +kernel
    · exact part6681
  · apply takeCell
    · decide +kernel
    · exact part6682
  · apply takeCell
    · decide +kernel
    · exact part6683
  · apply takeCell
    · decide +kernel
    · exact part6684
  · apply takeCell
    · decide +kernel
    · exact part6685
  · apply takeCell
    · decide +kernel
    · exact part6686
  · decide +kernel

theorem part127072 : scan (.fork 59 deck) 1 7 5 f127072 4 118 19000 = true := by decide +kernel
theorem part127073 : scan (.fork 59 deck) 1 7 5 f127073 4 1118 19001 = true := by decide +kernel
theorem part127074 : scan (.fork 59 deck) 1 7 5 f127074 4 2118 19002 = true := by decide +kernel
theorem part127075 : scan (.fork 59 deck) 1 7 5 f127075 4 3118 19003 = true := by decide +kernel
theorem part127076 : scan (.fork 59 deck) 1 7 5 f127076 4 4118 19004 = true := by decide +kernel
theorem part127079 : scan (.fork 59 deck) 1 7 5 f127079 4 7118 19007 = true := by decide +kernel
theorem part127088 : scan (.fork 59 deck) 1 7 5 f127088 4 16118 19016 = true := by decide +kernel
theorem part127089 : scan (.fork 59 deck) 1 7 5 f127089 4 17118 19017 = true := by decide +kernel
theorem part127090 : scan (.fork 59 deck) 1 7 5 f127090 4 18118 19018 = true := by decide +kernel
theorem part6688 : scan (.fork 59 deck) 1 7 6 f6688 3 118 1900 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part127072
  · apply takeCell
    · decide +kernel
    · exact part127073
  · apply takeCell
    · decide +kernel
    · exact part127074
  · apply takeCell
    · decide +kernel
    · exact part127075
  · apply takeCell
    · decide +kernel
    · exact part127076
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127079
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
    · exact part127088
  · apply takeCell
    · decide +kernel
    · exact part127089
  · apply takeCell
    · decide +kernel
    · exact part127090

theorem part6689 : scan (.fork 59 deck) 1 7 6 f6689 3 218 1901 = true := by decide +kernel
theorem part6690 : scan (.fork 59 deck) 1 7 6 f6690 3 318 1902 = true := by decide +kernel
theorem part6691 : scan (.fork 59 deck) 1 7 6 f6691 3 418 1903 = true := by decide +kernel
theorem part6692 : scan (.fork 59 deck) 1 7 6 f6692 3 518 1904 = true := by decide +kernel
theorem part6693 : scan (.fork 59 deck) 1 7 6 f6693 3 618 1905 = true := by decide +kernel
theorem part6694 : scan (.fork 59 deck) 1 7 6 f6694 3 718 1906 = true := by decide +kernel
theorem part127224 : scan (.fork 59 deck) 1 7 5 f127224 4 918 19080 = true := by decide +kernel
theorem part127236 : scan (.fork 59 deck) 1 7 5 f127236 4 12918 19092 = true := by decide +kernel
theorem part127237 : scan (.fork 59 deck) 1 7 5 f127237 4 13918 19093 = true := by decide +kernel
theorem part127238 : scan (.fork 59 deck) 1 7 5 f127238 4 14918 19094 = true := by decide +kernel
theorem part6696 : scan (.fork 59 deck) 1 7 6 f6696 3 918 1908 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part127224
  · decide +kernel
  · decide +kernel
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
    · exact part127236
  · apply takeCell
    · decide +kernel
    · exact part127237
  · apply takeCell
    · decide +kernel
    · exact part127238
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part127272 : scan (.fork 59 deck) 1 7 5 f127272 4 11118 19110 = true := by decide +kernel
theorem part127273 : scan (.fork 59 deck) 1 7 5 f127273 4 12118 19111 = true := by decide +kernel
theorem part127274 : scan (.fork 59 deck) 1 7 5 f127274 4 13118 19112 = true := by decide +kernel
theorem part127275 : scan (.fork 59 deck) 1 7 5 f127275 4 14118 19113 = true := by decide +kernel
theorem part127278 : scan (.fork 59 deck) 1 7 5 f127278 4 17118 19116 = true := by decide +kernel
theorem part127280 : scan (.fork 59 deck) 1 7 5 f127280 4 19118 19118 = true := by decide +kernel
theorem part6698 : scan (.fork 59 deck) 1 7 6 f6698 3 1118 1910 = true := by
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
    · exact part127272
  · apply takeCell
    · decide +kernel
    · exact part127273
  · apply takeCell
    · decide +kernel
    · exact part127274
  · apply takeCell
    · decide +kernel
    · exact part127275
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127278
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127280

theorem part127290 : scan (.fork 59 deck) 1 7 5 f127290 4 10218 19119 = true := by decide +kernel
theorem part127295 : scan (.fork 59 deck) 1 7 5 f127295 4 15218 19124 = true := by decide +kernel
theorem part127297 : scan (.fork 59 deck) 1 7 5 f127297 4 17218 19126 = true := by decide +kernel
theorem part127298 : scan (.fork 59 deck) 1 7 5 f127298 4 18218 19127 = true := by decide +kernel
theorem part6699 : scan (.fork 59 deck) 1 7 6 f6699 3 1218 1911 = true := by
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
    · exact part127290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127295
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127297
  · apply takeCell
    · decide +kernel
    · exact part127298
  · decide +kernel

theorem part127302 : scan (.fork 59 deck) 1 7 5 f127302 4 3318 19122 = true := by decide +kernel
theorem part127304 : scan (.fork 59 deck) 1 7 5 f127304 4 5318 19124 = true := by decide +kernel
theorem part127305 : scan (.fork 59 deck) 1 7 5 f127305 4 6318 19125 = true := by decide +kernel
theorem part127308 : scan (.fork 59 deck) 1 7 5 f127308 4 9318 19128 = true := by decide +kernel
theorem part127311 : scan (.fork 59 deck) 1 7 5 f127311 4 12318 19131 = true := by decide +kernel
theorem part127312 : scan (.fork 59 deck) 1 7 5 f127312 4 13318 19132 = true := by decide +kernel
theorem part127313 : scan (.fork 59 deck) 1 7 5 f127313 4 14318 19133 = true := by decide +kernel
theorem part127314 : scan (.fork 59 deck) 1 7 5 f127314 4 15318 19134 = true := by decide +kernel
theorem part127315 : scan (.fork 59 deck) 1 7 5 f127315 4 16318 19135 = true := by decide +kernel
theorem part127317 : scan (.fork 59 deck) 1 7 5 f127317 4 18318 19137 = true := by decide +kernel
theorem part6700 : scan (.fork 59 deck) 1 7 6 f6700 3 1318 1912 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127302
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127304
  · apply takeCell
    · decide +kernel
    · exact part127305
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127308
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127311
  · apply takeCell
    · decide +kernel
    · exact part127312
  · apply takeCell
    · decide +kernel
    · exact part127313
  · apply takeCell
    · decide +kernel
    · exact part127314
  · apply takeCell
    · decide +kernel
    · exact part127315
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127317
  · decide +kernel

theorem part6701 : scan (.fork 59 deck) 1 7 6 f6701 3 1418 1913 = true := by decide +kernel
theorem part6702 : scan (.fork 59 deck) 1 7 6 f6702 3 1518 1914 = true := by decide +kernel
theorem part6703 : scan (.fork 59 deck) 1 7 6 f6703 3 1618 1915 = true := by decide +kernel
theorem part6704 : scan (.fork 59 deck) 1 7 6 f6704 3 1718 1916 = true := by decide +kernel
theorem part127395 : scan (.fork 59 deck) 1 7 5 f127395 4 1818 19170 = true := by decide +kernel
theorem part127396 : scan (.fork 59 deck) 1 7 5 f127396 4 2818 19171 = true := by decide +kernel
theorem part127397 : scan (.fork 59 deck) 1 7 5 f127397 4 3818 19172 = true := by decide +kernel
theorem part127398 : scan (.fork 59 deck) 1 7 5 f127398 4 4818 19173 = true := by decide +kernel
theorem part127407 : scan (.fork 59 deck) 1 7 5 f127407 4 13818 19182 = true := by decide +kernel
theorem part127408 : scan (.fork 59 deck) 1 7 5 f127408 4 14818 19183 = true := by decide +kernel
theorem part6705 : scan (.fork 59 deck) 1 7 6 f6705 3 1818 1917 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part127395
  · apply takeCell
    · decide +kernel
    · exact part127396
  · apply takeCell
    · decide +kernel
    · exact part127397
  · apply takeCell
    · decide +kernel
    · exact part127398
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
    · exact part127407
  · apply takeCell
    · decide +kernel
    · exact part127408
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part127423 : scan (.fork 59 deck) 1 7 5 f127423 4 10918 19189 = true := by decide +kernel
theorem part127424 : scan (.fork 59 deck) 1 7 5 f127424 4 11918 19190 = true := by decide +kernel
theorem part127425 : scan (.fork 59 deck) 1 7 5 f127425 4 12918 19191 = true := by decide +kernel
theorem part127426 : scan (.fork 59 deck) 1 7 5 f127426 4 13918 19192 = true := by decide +kernel
theorem part127428 : scan (.fork 59 deck) 1 7 5 f127428 4 15918 19194 = true := by decide +kernel
theorem part127430 : scan (.fork 59 deck) 1 7 5 f127430 4 17918 19196 = true := by decide +kernel
theorem part127431 : scan (.fork 59 deck) 1 7 5 f127431 4 18918 19197 = true := by decide +kernel
theorem part127432 : scan (.fork 59 deck) 1 7 5 f127432 4 19918 19198 = true := by decide +kernel
theorem part6706 : scan (.fork 59 deck) 1 7 6 f6706 3 1918 1918 = true := by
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
    · exact part127423
  · apply takeCell
    · decide +kernel
    · exact part127424
  · apply takeCell
    · decide +kernel
    · exact part127425
  · apply takeCell
    · decide +kernel
    · exact part127426
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127428
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127430
  · apply takeCell
    · decide +kernel
    · exact part127431
  · apply takeCell
    · decide +kernel
    · exact part127432

theorem part352 : scan (.fork 59 deck) 1 7 7 f352 2 118 190 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6688
  · apply takeCell
    · decide +kernel
    · exact part6689
  · apply takeCell
    · decide +kernel
    · exact part6690
  · apply takeCell
    · decide +kernel
    · exact part6691
  · apply takeCell
    · decide +kernel
    · exact part6692
  · apply takeCell
    · decide +kernel
    · exact part6693
  · apply takeCell
    · decide +kernel
    · exact part6694
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6696
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6698
  · apply takeCell
    · decide +kernel
    · exact part6699
  · apply takeCell
    · decide +kernel
    · exact part6700
  · apply takeCell
    · decide +kernel
    · exact part6701
  · apply takeCell
    · decide +kernel
    · exact part6702
  · apply takeCell
    · decide +kernel
    · exact part6703
  · apply takeCell
    · decide +kernel
    · exact part6704
  · apply takeCell
    · decide +kernel
    · exact part6705
  · apply takeCell
    · decide +kernel
    · exact part6706

theorem part6707 : scan (.fork 59 deck) 1 7 6 f6707 3 128 1910 = true := by decide +kernel
theorem part6708 : scan (.fork 59 deck) 1 7 6 f6708 3 228 1911 = true := by decide +kernel
theorem part6710 : scan (.fork 59 deck) 1 7 6 f6710 3 428 1913 = true := by decide +kernel
theorem part6711 : scan (.fork 59 deck) 1 7 6 f6711 3 528 1914 = true := by decide +kernel
theorem part6712 : scan (.fork 59 deck) 1 7 6 f6712 3 628 1915 = true := by decide +kernel
theorem part6714 : scan (.fork 59 deck) 1 7 6 f6714 3 828 1917 = true := by decide +kernel
theorem part6715 : scan (.fork 59 deck) 1 7 6 f6715 3 928 1918 = true := by decide +kernel
theorem part6716 : scan (.fork 59 deck) 1 7 6 f6716 3 1028 1919 = true := by decide +kernel
theorem part6717 : scan (.fork 59 deck) 1 7 6 f6717 3 1128 1920 = true := by decide +kernel
theorem part127642 : scan (.fork 59 deck) 1 7 5 f127642 4 1228 19210 = true := by decide +kernel
theorem part127644 : scan (.fork 59 deck) 1 7 5 f127644 4 3228 19212 = true := by decide +kernel
theorem part127645 : scan (.fork 59 deck) 1 7 5 f127645 4 4228 19213 = true := by decide +kernel
theorem part127646 : scan (.fork 59 deck) 1 7 5 f127646 4 5228 19214 = true := by decide +kernel
theorem part127647 : scan (.fork 59 deck) 1 7 5 f127647 4 6228 19215 = true := by decide +kernel
theorem part127648 : scan (.fork 59 deck) 1 7 5 f127648 4 7228 19216 = true := by decide +kernel
theorem part6718 : scan (.fork 59 deck) 1 7 6 f6718 3 1228 1921 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part127642
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127644
  · apply takeCell
    · decide +kernel
    · exact part127645
  · apply takeCell
    · decide +kernel
    · exact part127646
  · apply takeCell
    · decide +kernel
    · exact part127647
  · apply takeCell
    · decide +kernel
    · exact part127648
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part127662 : scan (.fork 59 deck) 1 7 5 f127662 4 2328 19221 = true := by decide +kernel
theorem part127663 : scan (.fork 59 deck) 1 7 5 f127663 4 3328 19222 = true := by decide +kernel
theorem part127677 : scan (.fork 59 deck) 1 7 5 f127677 4 17328 19236 = true := by decide +kernel
theorem part127678 : scan (.fork 59 deck) 1 7 5 f127678 4 18328 19237 = true := by decide +kernel
theorem part127679 : scan (.fork 59 deck) 1 7 5 f127679 4 19328 19238 = true := by decide +kernel
theorem part6719 : scan (.fork 59 deck) 1 7 6 f6719 3 1328 1922 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127662
  · apply takeCell
    · decide +kernel
    · exact part127663
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part127677
  · apply takeCell
    · decide +kernel
    · exact part127678
  · apply takeCell
    · decide +kernel
    · exact part127679

theorem part127680 : scan (.fork 59 deck) 1 7 5 f127680 4 1428 19230 = true := by decide +kernel
theorem part127681 : scan (.fork 59 deck) 1 7 5 f127681 4 2428 19231 = true := by decide +kernel
theorem part127682 : scan (.fork 59 deck) 1 7 5 f127682 4 3428 19232 = true := by decide +kernel
theorem part127685 : scan (.fork 59 deck) 1 7 5 f127685 4 6428 19235 = true := by decide +kernel
theorem part127694 : scan (.fork 59 deck) 1 7 5 f127694 4 15428 19244 = true := by decide +kernel
theorem part127697 : scan (.fork 59 deck) 1 7 5 f127697 4 18428 19247 = true := by decide +kernel
theorem part6720 : scan (.fork 59 deck) 1 7 6 f6720 3 1428 1923 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part127680
  · apply takeCell
    · decide +kernel
    · exact part127681
  · apply takeCell
    · decide +kernel
    · exact part127682
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127685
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
    · exact part127694
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127697
  · decide +kernel

theorem part6721 : scan (.fork 59 deck) 1 7 6 f6721 3 1528 1924 = true := by decide +kernel
theorem part6722 : scan (.fork 59 deck) 1 7 6 f6722 3 1628 1925 = true := by decide +kernel
theorem part6724 : scan (.fork 59 deck) 1 7 6 f6724 3 1828 1927 = true := by decide +kernel
theorem part353 : scan (.fork 59 deck) 1 7 7 f353 2 128 191 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6707
  · apply takeCell
    · decide +kernel
    · exact part6708
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6710
  · apply takeCell
    · decide +kernel
    · exact part6711
  · apply takeCell
    · decide +kernel
    · exact part6712
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6714
  · apply takeCell
    · decide +kernel
    · exact part6715
  · apply takeCell
    · decide +kernel
    · exact part6716
  · apply takeCell
    · decide +kernel
    · exact part6717
  · apply takeCell
    · decide +kernel
    · exact part6718
  · apply takeCell
    · decide +kernel
    · exact part6719
  · apply takeCell
    · decide +kernel
    · exact part6720
  · apply takeCell
    · decide +kernel
    · exact part6721
  · apply takeCell
    · decide +kernel
    · exact part6722
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6724
  · decide +kernel

theorem part127882 : scan (.fork 59 deck) 1 7 5 f127882 4 12538 19252 = true := by decide +kernel
theorem part127884 : scan (.fork 59 deck) 1 7 5 f127884 4 14538 19254 = true := by decide +kernel
theorem part127886 : scan (.fork 59 deck) 1 7 5 f127886 4 16538 19256 = true := by decide +kernel
theorem part127887 : scan (.fork 59 deck) 1 7 5 f127887 4 17538 19257 = true := by decide +kernel
theorem part127888 : scan (.fork 59 deck) 1 7 5 f127888 4 18538 19258 = true := by decide +kernel
theorem part6730 : scan (.fork 59 deck) 1 7 6 f6730 3 538 1924 = true := by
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
    · exact part127882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127884
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127886
  · apply takeCell
    · decide +kernel
    · exact part127887
  · apply takeCell
    · decide +kernel
    · exact part127888

theorem part6731 : scan (.fork 59 deck) 1 7 6 f6731 3 638 1925 = true := by decide +kernel
theorem part6732 : scan (.fork 59 deck) 1 7 6 f6732 3 738 1926 = true := by decide +kernel
theorem part6733 : scan (.fork 59 deck) 1 7 6 f6733 3 838 1927 = true := by decide +kernel
theorem part127946 : scan (.fork 59 deck) 1 7 5 f127946 4 938 19280 = true := by decide +kernel
theorem part127947 : scan (.fork 59 deck) 1 7 5 f127947 4 1938 19281 = true := by decide +kernel
theorem part2431012 : scan (.fork 59 deck) 1 7 4 f2431012 5 2938 192820 = true := by decide +kernel
theorem part2431013 : scan (.fork 59 deck) 1 7 4 f2431013 5 12938 192821 = true := by decide +kernel
theorem part2431014 : scan (.fork 59 deck) 1 7 4 f2431014 5 22938 192822 = true := by decide +kernel
theorem part2431016 : scan (.fork 59 deck) 1 7 4 f2431016 5 42938 192824 = true := by decide +kernel
theorem part2431020 : scan (.fork 59 deck) 1 7 4 f2431020 5 82938 192828 = true := by decide +kernel
theorem part2431029 : scan (.fork 59 deck) 1 7 4 f2431029 5 172938 192837 = true := by decide +kernel
theorem part2431030 : scan (.fork 59 deck) 1 7 4 f2431030 5 182938 192838 = true := by decide +kernel
theorem part127948 : scan (.fork 59 deck) 1 7 5 f127948 4 2938 19282 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2431012
  · apply takeCell
    · decide +kernel
    · exact part2431013
  · apply takeCell
    · decide +kernel
    · exact part2431014
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2431016
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2431020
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
    · exact part2431029
  · apply takeCell
    · decide +kernel
    · exact part2431030

theorem part127949 : scan (.fork 59 deck) 1 7 5 f127949 4 3938 19283 = true := by decide +kernel
theorem part127950 : scan (.fork 59 deck) 1 7 5 f127950 4 4938 19284 = true := by decide +kernel
theorem part127952 : scan (.fork 59 deck) 1 7 5 f127952 4 6938 19286 = true := by decide +kernel
theorem part127954 : scan (.fork 59 deck) 1 7 5 f127954 4 8938 19288 = true := by decide +kernel
theorem part127962 : scan (.fork 59 deck) 1 7 5 f127962 4 16938 19296 = true := by decide +kernel
theorem part127963 : scan (.fork 59 deck) 1 7 5 f127963 4 17938 19297 = true := by decide +kernel
theorem part127964 : scan (.fork 59 deck) 1 7 5 f127964 4 18938 19298 = true := by decide +kernel
theorem part6734 : scan (.fork 59 deck) 1 7 6 f6734 3 938 1928 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part127946
  · apply takeCell
    · decide +kernel
    · exact part127947
  · apply takeCell
    · decide +kernel
    · exact part127948
  · apply takeCell
    · decide +kernel
    · exact part127949
  · apply takeCell
    · decide +kernel
    · exact part127950
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127952
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127954
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part127962
  · apply takeCell
    · decide +kernel
    · exact part127963
  · apply takeCell
    · decide +kernel
    · exact part127964

theorem part6735 : scan (.fork 59 deck) 1 7 6 f6735 3 1038 1929 = true := by decide +kernel
theorem part6736 : scan (.fork 59 deck) 1 7 6 f6736 3 1138 1930 = true := by decide +kernel
theorem part6737 : scan (.fork 59 deck) 1 7 6 f6737 3 1238 1931 = true := by decide +kernel
theorem part6738 : scan (.fork 59 deck) 1 7 6 f6738 3 1338 1932 = true := by decide +kernel
theorem part6739 : scan (.fork 59 deck) 1 7 6 f6739 3 1438 1933 = true := by decide +kernel
theorem part6740 : scan (.fork 59 deck) 1 7 6 f6740 3 1538 1934 = true := by decide +kernel
theorem part128142 : scan (.fork 59 deck) 1 7 5 f128142 4 7938 19386 = true := by decide +kernel
theorem part128143 : scan (.fork 59 deck) 1 7 5 f128143 4 8938 19387 = true := by decide +kernel
theorem part128144 : scan (.fork 59 deck) 1 7 5 f128144 4 9938 19388 = true := by decide +kernel
theorem part128145 : scan (.fork 59 deck) 1 7 5 f128145 4 10938 19389 = true := by decide +kernel
theorem part128146 : scan (.fork 59 deck) 1 7 5 f128146 4 11938 19390 = true := by decide +kernel
theorem part128154 : scan (.fork 59 deck) 1 7 5 f128154 4 19938 19398 = true := by decide +kernel
theorem part6744 : scan (.fork 59 deck) 1 7 6 f6744 3 1938 1938 = true := by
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
    · exact part128142
  · apply takeCell
    · decide +kernel
    · exact part128143
  · apply takeCell
    · decide +kernel
    · exact part128144
  · apply takeCell
    · decide +kernel
    · exact part128145
  · apply takeCell
    · decide +kernel
    · exact part128146
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128154

theorem part354 : scan (.fork 59 deck) 1 7 7 f354 2 138 192 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6730
  · apply takeCell
    · decide +kernel
    · exact part6731
  · apply takeCell
    · decide +kernel
    · exact part6732
  · apply takeCell
    · decide +kernel
    · exact part6733
  · apply takeCell
    · decide +kernel
    · exact part6734
  · apply takeCell
    · decide +kernel
    · exact part6735
  · apply takeCell
    · decide +kernel
    · exact part6736
  · apply takeCell
    · decide +kernel
    · exact part6737
  · apply takeCell
    · decide +kernel
    · exact part6738
  · apply takeCell
    · decide +kernel
    · exact part6739
  · apply takeCell
    · decide +kernel
    · exact part6740
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6744

theorem part6746 : scan (.fork 59 deck) 1 7 6 f6746 3 248 1931 = true := by decide +kernel
theorem part6747 : scan (.fork 59 deck) 1 7 6 f6747 3 348 1932 = true := by decide +kernel
theorem part6748 : scan (.fork 59 deck) 1 7 6 f6748 3 448 1933 = true := by decide +kernel
theorem part128232 : scan (.fork 59 deck) 1 7 5 f128232 4 1548 19341 = true := by decide +kernel
theorem part128233 : scan (.fork 59 deck) 1 7 5 f128233 4 2548 19342 = true := by decide +kernel
theorem part128234 : scan (.fork 59 deck) 1 7 5 f128234 4 3548 19343 = true := by decide +kernel
theorem part128235 : scan (.fork 59 deck) 1 7 5 f128235 4 4548 19344 = true := by decide +kernel
theorem part128240 : scan (.fork 59 deck) 1 7 5 f128240 4 9548 19349 = true := by decide +kernel
theorem part128247 : scan (.fork 59 deck) 1 7 5 f128247 4 16548 19356 = true := by decide +kernel
theorem part128248 : scan (.fork 59 deck) 1 7 5 f128248 4 17548 19357 = true := by decide +kernel
theorem part128249 : scan (.fork 59 deck) 1 7 5 f128249 4 18548 19358 = true := by decide +kernel
theorem part6749 : scan (.fork 59 deck) 1 7 6 f6749 3 548 1934 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128232
  · apply takeCell
    · decide +kernel
    · exact part128233
  · apply takeCell
    · decide +kernel
    · exact part128234
  · apply takeCell
    · decide +kernel
    · exact part128235
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128240
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128247
  · apply takeCell
    · decide +kernel
    · exact part128248
  · apply takeCell
    · decide +kernel
    · exact part128249

theorem part128250 : scan (.fork 59 deck) 1 7 5 f128250 4 648 19350 = true := by decide +kernel
theorem part128253 : scan (.fork 59 deck) 1 7 5 f128253 4 3648 19353 = true := by decide +kernel
theorem part128254 : scan (.fork 59 deck) 1 7 5 f128254 4 4648 19354 = true := by decide +kernel
theorem part128263 : scan (.fork 59 deck) 1 7 5 f128263 4 13648 19363 = true := by decide +kernel
theorem part128264 : scan (.fork 59 deck) 1 7 5 f128264 4 14648 19364 = true := by decide +kernel
theorem part128265 : scan (.fork 59 deck) 1 7 5 f128265 4 15648 19365 = true := by decide +kernel
theorem part128266 : scan (.fork 59 deck) 1 7 5 f128266 4 16648 19366 = true := by decide +kernel
theorem part6750 : scan (.fork 59 deck) 1 7 6 f6750 3 648 1935 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part128250
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128253
  · apply takeCell
    · decide +kernel
    · exact part128254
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
    · exact part128263
  · apply takeCell
    · decide +kernel
    · exact part128264
  · apply takeCell
    · decide +kernel
    · exact part128265
  · apply takeCell
    · decide +kernel
    · exact part128266
  · decide +kernel
  · decide +kernel

theorem part6751 : scan (.fork 59 deck) 1 7 6 f6751 3 748 1936 = true := by decide +kernel
theorem part6752 : scan (.fork 59 deck) 1 7 6 f6752 3 848 1937 = true := by decide +kernel
theorem part6753 : scan (.fork 59 deck) 1 7 6 f6753 3 948 1938 = true := by decide +kernel
theorem part6754 : scan (.fork 59 deck) 1 7 6 f6754 3 1048 1939 = true := by decide +kernel
theorem part355 : scan (.fork 59 deck) 1 7 7 f355 2 148 193 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6746
  · apply takeCell
    · decide +kernel
    · exact part6747
  · apply takeCell
    · decide +kernel
    · exact part6748
  · apply takeCell
    · decide +kernel
    · exact part6749
  · apply takeCell
    · decide +kernel
    · exact part6750
  · apply takeCell
    · decide +kernel
    · exact part6751
  · apply takeCell
    · decide +kernel
    · exact part6752
  · apply takeCell
    · decide +kernel
    · exact part6753
  · apply takeCell
    · decide +kernel
    · exact part6754
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part128516 : scan (.fork 59 deck) 1 7 5 f128516 4 158 19400 = true := by decide +kernel
theorem part128517 : scan (.fork 59 deck) 1 7 5 f128517 4 1158 19401 = true := by decide +kernel
theorem part128518 : scan (.fork 59 deck) 1 7 5 f128518 4 2158 19402 = true := by decide +kernel
theorem part128520 : scan (.fork 59 deck) 1 7 5 f128520 4 4158 19404 = true := by decide +kernel
theorem part128524 : scan (.fork 59 deck) 1 7 5 f128524 4 8158 19408 = true := by decide +kernel
theorem part128532 : scan (.fork 59 deck) 1 7 5 f128532 4 16158 19416 = true := by decide +kernel
theorem part128533 : scan (.fork 59 deck) 1 7 5 f128533 4 17158 19417 = true := by decide +kernel
theorem part128534 : scan (.fork 59 deck) 1 7 5 f128534 4 18158 19418 = true := by decide +kernel
theorem part6764 : scan (.fork 59 deck) 1 7 6 f6764 3 158 1940 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part128516
  · apply takeCell
    · decide +kernel
    · exact part128517
  · apply takeCell
    · decide +kernel
    · exact part128518
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128520
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128524
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128532
  · apply takeCell
    · decide +kernel
    · exact part128533
  · apply takeCell
    · decide +kernel
    · exact part128534

theorem part128535 : scan (.fork 59 deck) 1 7 5 f128535 4 258 19410 = true := by decide +kernel
theorem part128536 : scan (.fork 59 deck) 1 7 5 f128536 4 1258 19411 = true := by decide +kernel
theorem part128537 : scan (.fork 59 deck) 1 7 5 f128537 4 2258 19412 = true := by decide +kernel
theorem part128540 : scan (.fork 59 deck) 1 7 5 f128540 4 5258 19415 = true := by decide +kernel
theorem part128544 : scan (.fork 59 deck) 1 7 5 f128544 4 9258 19419 = true := by decide +kernel
theorem part128549 : scan (.fork 59 deck) 1 7 5 f128549 4 14258 19424 = true := by decide +kernel
theorem part128550 : scan (.fork 59 deck) 1 7 5 f128550 4 15258 19425 = true := by decide +kernel
theorem part128551 : scan (.fork 59 deck) 1 7 5 f128551 4 16258 19426 = true := by decide +kernel
theorem part128552 : scan (.fork 59 deck) 1 7 5 f128552 4 17258 19427 = true := by decide +kernel
theorem part6765 : scan (.fork 59 deck) 1 7 6 f6765 3 258 1941 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part128535
  · apply takeCell
    · decide +kernel
    · exact part128536
  · apply takeCell
    · decide +kernel
    · exact part128537
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128540
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128544
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128549
  · apply takeCell
    · decide +kernel
    · exact part128550
  · apply takeCell
    · decide +kernel
    · exact part128551
  · apply takeCell
    · decide +kernel
    · exact part128552
  · decide +kernel

theorem part6766 : scan (.fork 59 deck) 1 7 6 f6766 3 358 1942 = true := by decide +kernel
theorem part6767 : scan (.fork 59 deck) 1 7 6 f6767 3 458 1943 = true := by decide +kernel
theorem part6768 : scan (.fork 59 deck) 1 7 6 f6768 3 558 1944 = true := by decide +kernel
theorem part6769 : scan (.fork 59 deck) 1 7 6 f6769 3 658 1945 = true := by decide +kernel
theorem part6770 : scan (.fork 59 deck) 1 7 6 f6770 3 758 1946 = true := by decide +kernel
theorem part6778 : scan (.fork 59 deck) 1 7 6 f6778 3 1558 1954 = true := by decide +kernel
theorem part6779 : scan (.fork 59 deck) 1 7 6 f6779 3 1658 1955 = true := by decide +kernel
theorem part128820 : scan (.fork 59 deck) 1 7 5 f128820 4 1758 19560 = true := by decide +kernel
theorem part128822 : scan (.fork 59 deck) 1 7 5 f128822 4 3758 19562 = true := by decide +kernel
theorem part128824 : scan (.fork 59 deck) 1 7 5 f128824 4 5758 19564 = true := by decide +kernel
theorem part128836 : scan (.fork 59 deck) 1 7 5 f128836 4 17758 19576 = true := by decide +kernel
theorem part128838 : scan (.fork 59 deck) 1 7 5 f128838 4 19758 19578 = true := by decide +kernel
theorem part6780 : scan (.fork 59 deck) 1 7 6 f6780 3 1758 1956 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part128820
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128822
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128824
  · decide +kernel
  · decide +kernel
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
    · exact part128836
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128838

theorem part128839 : scan (.fork 59 deck) 1 7 5 f128839 4 1858 19570 = true := by decide +kernel
theorem part128840 : scan (.fork 59 deck) 1 7 5 f128840 4 2858 19571 = true := by decide +kernel
theorem part128843 : scan (.fork 59 deck) 1 7 5 f128843 4 5858 19574 = true := by decide +kernel
theorem part128848 : scan (.fork 59 deck) 1 7 5 f128848 4 10858 19579 = true := by decide +kernel
theorem part128852 : scan (.fork 59 deck) 1 7 5 f128852 4 14858 19583 = true := by decide +kernel
theorem part128853 : scan (.fork 59 deck) 1 7 5 f128853 4 15858 19584 = true := by decide +kernel
theorem part128854 : scan (.fork 59 deck) 1 7 5 f128854 4 16858 19585 = true := by decide +kernel
theorem part6781 : scan (.fork 59 deck) 1 7 6 f6781 3 1858 1957 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part128839
  · apply takeCell
    · decide +kernel
    · exact part128840
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128843
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128848
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part128852
  · apply takeCell
    · decide +kernel
    · exact part128853
  · apply takeCell
    · decide +kernel
    · exact part128854
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6782 : scan (.fork 59 deck) 1 7 6 f6782 3 1958 1958 = true := by decide +kernel
theorem part356 : scan (.fork 59 deck) 1 7 7 f356 2 158 194 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6764
  · apply takeCell
    · decide +kernel
    · exact part6765
  · apply takeCell
    · decide +kernel
    · exact part6766
  · apply takeCell
    · decide +kernel
    · exact part6767
  · apply takeCell
    · decide +kernel
    · exact part6768
  · apply takeCell
    · decide +kernel
    · exact part6769
  · apply takeCell
    · decide +kernel
    · exact part6770
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6778
  · apply takeCell
    · decide +kernel
    · exact part6779
  · apply takeCell
    · decide +kernel
    · exact part6780
  · apply takeCell
    · decide +kernel
    · exact part6781
  · apply takeCell
    · decide +kernel
    · exact part6782

theorem part6783 : scan (.fork 59 deck) 1 7 6 f6783 3 168 1950 = true := by decide +kernel
theorem part6784 : scan (.fork 59 deck) 1 7 6 f6784 3 268 1951 = true := by decide +kernel
theorem part6785 : scan (.fork 59 deck) 1 7 6 f6785 3 368 1952 = true := by decide +kernel
theorem part6786 : scan (.fork 59 deck) 1 7 6 f6786 3 468 1953 = true := by decide +kernel
theorem part6792 : scan (.fork 59 deck) 1 7 6 f6792 3 1068 1959 = true := by decide +kernel
theorem part6793 : scan (.fork 59 deck) 1 7 6 f6793 3 1168 1960 = true := by decide +kernel
theorem part6794 : scan (.fork 59 deck) 1 7 6 f6794 3 1268 1961 = true := by decide +kernel
theorem part129106 : scan (.fork 59 deck) 1 7 5 f129106 4 2368 19621 = true := by decide +kernel
theorem part129110 : scan (.fork 59 deck) 1 7 5 f129110 4 6368 19625 = true := by decide +kernel
theorem part129111 : scan (.fork 59 deck) 1 7 5 f129111 4 7368 19626 = true := by decide +kernel
theorem part129121 : scan (.fork 59 deck) 1 7 5 f129121 4 17368 19636 = true := by decide +kernel
theorem part129122 : scan (.fork 59 deck) 1 7 5 f129122 4 18368 19637 = true := by decide +kernel
theorem part129123 : scan (.fork 59 deck) 1 7 5 f129123 4 19368 19638 = true := by decide +kernel
theorem part6795 : scan (.fork 59 deck) 1 7 6 f6795 3 1368 1962 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129106
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129110
  · apply takeCell
    · decide +kernel
    · exact part129111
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
    · exact part129121
  · apply takeCell
    · decide +kernel
    · exact part129122
  · apply takeCell
    · decide +kernel
    · exact part129123

theorem part6796 : scan (.fork 59 deck) 1 7 6 f6796 3 1468 1963 = true := by decide +kernel
theorem part357 : scan (.fork 59 deck) 1 7 7 f357 2 168 195 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6783
  · apply takeCell
    · decide +kernel
    · exact part6784
  · apply takeCell
    · decide +kernel
    · exact part6785
  · apply takeCell
    · decide +kernel
    · exact part6786
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6792
  · apply takeCell
    · decide +kernel
    · exact part6793
  · apply takeCell
    · decide +kernel
    · exact part6794
  · apply takeCell
    · decide +kernel
    · exact part6795
  · apply takeCell
    · decide +kernel
    · exact part6796
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6807 : scan (.fork 59 deck) 1 7 6 f6807 3 678 1965 = true := by decide +kernel
theorem part6809 : scan (.fork 59 deck) 1 7 6 f6809 3 878 1967 = true := by decide +kernel
theorem part6810 : scan (.fork 59 deck) 1 7 6 f6810 3 978 1968 = true := by decide +kernel
theorem part129428 : scan (.fork 59 deck) 1 7 5 f129428 4 1178 19700 = true := by decide +kernel
theorem part129438 : scan (.fork 59 deck) 1 7 5 f129438 4 11178 19710 = true := by decide +kernel
theorem part129439 : scan (.fork 59 deck) 1 7 5 f129439 4 12178 19711 = true := by decide +kernel
theorem part129440 : scan (.fork 59 deck) 1 7 5 f129440 4 13178 19712 = true := by decide +kernel
theorem part129444 : scan (.fork 59 deck) 1 7 5 f129444 4 17178 19716 = true := by decide +kernel
theorem part129446 : scan (.fork 59 deck) 1 7 5 f129446 4 19178 19718 = true := by decide +kernel
theorem part6812 : scan (.fork 59 deck) 1 7 6 f6812 3 1178 1970 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part129428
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
    · exact part129438
  · apply takeCell
    · decide +kernel
    · exact part129439
  · apply takeCell
    · decide +kernel
    · exact part129440
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129444
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129446

theorem part6813 : scan (.fork 59 deck) 1 7 6 f6813 3 1278 1971 = true := by decide +kernel
theorem part6814 : scan (.fork 59 deck) 1 7 6 f6814 3 1378 1972 = true := by decide +kernel
theorem part6815 : scan (.fork 59 deck) 1 7 6 f6815 3 1478 1973 = true := by decide +kernel
theorem part129505 : scan (.fork 59 deck) 1 7 5 f129505 4 2578 19741 = true := by decide +kernel
theorem part129506 : scan (.fork 59 deck) 1 7 5 f129506 4 3578 19742 = true := by decide +kernel
theorem part129508 : scan (.fork 59 deck) 1 7 5 f129508 4 5578 19744 = true := by decide +kernel
theorem part129509 : scan (.fork 59 deck) 1 7 5 f129509 4 6578 19745 = true := by decide +kernel
theorem part129518 : scan (.fork 59 deck) 1 7 5 f129518 4 15578 19754 = true := by decide +kernel
theorem part129522 : scan (.fork 59 deck) 1 7 5 f129522 4 19578 19758 = true := by decide +kernel
theorem part6816 : scan (.fork 59 deck) 1 7 6 f6816 3 1578 1974 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129505
  · apply takeCell
    · decide +kernel
    · exact part129506
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129508
  · apply takeCell
    · decide +kernel
    · exact part129509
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
    · exact part129518
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129522

theorem part6817 : scan (.fork 59 deck) 1 7 6 f6817 3 1678 1975 = true := by decide +kernel
theorem part6818 : scan (.fork 59 deck) 1 7 6 f6818 3 1778 1976 = true := by decide +kernel
theorem part6820 : scan (.fork 59 deck) 1 7 6 f6820 3 1978 1978 = true := by decide +kernel
theorem part358 : scan (.fork 59 deck) 1 7 7 f358 2 178 196 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6807
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6809
  · apply takeCell
    · decide +kernel
    · exact part6810
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6812
  · apply takeCell
    · decide +kernel
    · exact part6813
  · apply takeCell
    · decide +kernel
    · exact part6814
  · apply takeCell
    · decide +kernel
    · exact part6815
  · apply takeCell
    · decide +kernel
    · exact part6816
  · apply takeCell
    · decide +kernel
    · exact part6817
  · apply takeCell
    · decide +kernel
    · exact part6818
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6820

theorem part6830 : scan (.fork 59 deck) 1 7 6 f6830 3 1088 1979 = true := by decide +kernel
theorem part6833 : scan (.fork 59 deck) 1 7 6 f6833 3 1388 1982 = true := by decide +kernel
theorem part6834 : scan (.fork 59 deck) 1 7 6 f6834 3 1488 1983 = true := by decide +kernel
theorem part6835 : scan (.fork 59 deck) 1 7 6 f6835 3 1588 1984 = true := by decide +kernel
theorem part6836 : scan (.fork 59 deck) 1 7 6 f6836 3 1688 1985 = true := by decide +kernel
theorem part6838 : scan (.fork 59 deck) 1 7 6 f6838 3 1888 1987 = true := by decide +kernel
theorem part359 : scan (.fork 59 deck) 1 7 7 f359 2 188 197 = true := by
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
    · exact part6830
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6833
  · apply takeCell
    · decide +kernel
    · exact part6834
  · apply takeCell
    · decide +kernel
    · exact part6835
  · apply takeCell
    · decide +kernel
    · exact part6836
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6838
  · decide +kernel

theorem part129960 : scan (.fork 59 deck) 1 7 5 f129960 4 198 19800 = true := by decide +kernel
theorem part129966 : scan (.fork 59 deck) 1 7 5 f129966 4 6198 19806 = true := by decide +kernel
theorem part129968 : scan (.fork 59 deck) 1 7 5 f129968 4 8198 19808 = true := by decide +kernel
theorem part129970 : scan (.fork 59 deck) 1 7 5 f129970 4 10198 19810 = true := by decide +kernel
theorem part129974 : scan (.fork 59 deck) 1 7 5 f129974 4 14198 19814 = true := by decide +kernel
theorem part129975 : scan (.fork 59 deck) 1 7 5 f129975 4 15198 19815 = true := by decide +kernel
theorem part129976 : scan (.fork 59 deck) 1 7 5 f129976 4 16198 19816 = true := by decide +kernel
theorem part6840 : scan (.fork 59 deck) 1 7 6 f6840 3 198 1980 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part129960
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129968
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129970
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part129974
  · apply takeCell
    · decide +kernel
    · exact part129975
  · apply takeCell
    · decide +kernel
    · exact part129976
  · decide +kernel
  · decide +kernel

theorem part6841 : scan (.fork 59 deck) 1 7 6 f6841 3 298 1981 = true := by decide +kernel
theorem part129998 : scan (.fork 59 deck) 1 7 5 f129998 4 398 19820 = true := by decide +kernel
theorem part130002 : scan (.fork 59 deck) 1 7 5 f130002 4 4398 19824 = true := by decide +kernel
theorem part130004 : scan (.fork 59 deck) 1 7 5 f130004 4 6398 19826 = true := by decide +kernel
theorem part130005 : scan (.fork 59 deck) 1 7 5 f130005 4 7398 19827 = true := by decide +kernel
theorem part130006 : scan (.fork 59 deck) 1 7 5 f130006 4 8398 19828 = true := by decide +kernel
theorem part130008 : scan (.fork 59 deck) 1 7 5 f130008 4 10398 19830 = true := by decide +kernel
theorem part130010 : scan (.fork 59 deck) 1 7 5 f130010 4 12398 19832 = true := by decide +kernel
theorem part130014 : scan (.fork 59 deck) 1 7 5 f130014 4 16398 19836 = true := by decide +kernel
theorem part6842 : scan (.fork 59 deck) 1 7 6 f6842 3 398 1982 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part129998
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130004
  · apply takeCell
    · decide +kernel
    · exact part130005
  · apply takeCell
    · decide +kernel
    · exact part130006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130008
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130010
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130014
  · decide +kernel
  · decide +kernel

theorem part6843 : scan (.fork 59 deck) 1 7 6 f6843 3 498 1983 = true := by decide +kernel
theorem part130038 : scan (.fork 59 deck) 1 7 5 f130038 4 2598 19842 = true := by decide +kernel
theorem part130042 : scan (.fork 59 deck) 1 7 5 f130042 4 6598 19846 = true := by decide +kernel
theorem part130048 : scan (.fork 59 deck) 1 7 5 f130048 4 12598 19852 = true := by decide +kernel
theorem part130052 : scan (.fork 59 deck) 1 7 5 f130052 4 16598 19856 = true := by decide +kernel
theorem part130053 : scan (.fork 59 deck) 1 7 5 f130053 4 17598 19857 = true := by decide +kernel
theorem part130054 : scan (.fork 59 deck) 1 7 5 f130054 4 18598 19858 = true := by decide +kernel
theorem part6844 : scan (.fork 59 deck) 1 7 6 f6844 3 598 1984 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130038
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130042
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130048
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130052
  · apply takeCell
    · decide +kernel
    · exact part130053
  · apply takeCell
    · decide +kernel
    · exact part130054

theorem part6845 : scan (.fork 59 deck) 1 7 6 f6845 3 698 1985 = true := by decide +kernel
theorem part130074 : scan (.fork 59 deck) 1 7 5 f130074 4 798 19860 = true := by decide +kernel
theorem part130078 : scan (.fork 59 deck) 1 7 5 f130078 4 4798 19864 = true := by decide +kernel
theorem part130081 : scan (.fork 59 deck) 1 7 5 f130081 4 7798 19867 = true := by decide +kernel
theorem part130082 : scan (.fork 59 deck) 1 7 5 f130082 4 8798 19868 = true := by decide +kernel
theorem part130084 : scan (.fork 59 deck) 1 7 5 f130084 4 10798 19870 = true := by decide +kernel
theorem part130086 : scan (.fork 59 deck) 1 7 5 f130086 4 12798 19872 = true := by decide +kernel
theorem part130090 : scan (.fork 59 deck) 1 7 5 f130090 4 16798 19876 = true := by decide +kernel
theorem part6846 : scan (.fork 59 deck) 1 7 6 f6846 3 798 1986 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part130074
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130078
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130081
  · apply takeCell
    · decide +kernel
    · exact part130082
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130084
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130086
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130090
  · decide +kernel
  · decide +kernel

theorem part6847 : scan (.fork 59 deck) 1 7 6 f6847 3 898 1987 = true := by decide +kernel
theorem part6848 : scan (.fork 59 deck) 1 7 6 f6848 3 998 1988 = true := by decide +kernel
theorem part6849 : scan (.fork 59 deck) 1 7 6 f6849 3 1098 1989 = true := by decide +kernel
theorem part130150 : scan (.fork 59 deck) 1 7 5 f130150 4 1198 19900 = true := by decide +kernel
theorem part130152 : scan (.fork 59 deck) 1 7 5 f130152 4 3198 19902 = true := by decide +kernel
theorem part130153 : scan (.fork 59 deck) 1 7 5 f130153 4 4198 19903 = true := by decide +kernel
theorem part130154 : scan (.fork 59 deck) 1 7 5 f130154 4 5198 19904 = true := by decide +kernel
theorem part130156 : scan (.fork 59 deck) 1 7 5 f130156 4 7198 19906 = true := by decide +kernel
theorem part130158 : scan (.fork 59 deck) 1 7 5 f130158 4 9198 19908 = true := by decide +kernel
theorem part130159 : scan (.fork 59 deck) 1 7 5 f130159 4 10198 19909 = true := by decide +kernel
theorem part130160 : scan (.fork 59 deck) 1 7 5 f130160 4 11198 19910 = true := by decide +kernel
theorem part130162 : scan (.fork 59 deck) 1 7 5 f130162 4 13198 19912 = true := by decide +kernel
theorem part130163 : scan (.fork 59 deck) 1 7 5 f130163 4 14198 19913 = true := by decide +kernel
theorem part130164 : scan (.fork 59 deck) 1 7 5 f130164 4 15198 19914 = true := by decide +kernel
theorem part130166 : scan (.fork 59 deck) 1 7 5 f130166 4 17198 19916 = true := by decide +kernel
theorem part130168 : scan (.fork 59 deck) 1 7 5 f130168 4 19198 19918 = true := by decide +kernel
theorem part6850 : scan (.fork 59 deck) 1 7 6 f6850 3 1198 1990 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part130150
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130152
  · apply takeCell
    · decide +kernel
    · exact part130153
  · apply takeCell
    · decide +kernel
    · exact part130154
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130156
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130158
  · apply takeCell
    · decide +kernel
    · exact part130159
  · apply takeCell
    · decide +kernel
    · exact part130160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130162
  · apply takeCell
    · decide +kernel
    · exact part130163
  · apply takeCell
    · decide +kernel
    · exact part130164
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130166
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130168

theorem part130170 : scan (.fork 59 deck) 1 7 5 f130170 4 2298 19911 = true := by decide +kernel
theorem part130172 : scan (.fork 59 deck) 1 7 5 f130172 4 4298 19913 = true := by decide +kernel
theorem part130176 : scan (.fork 59 deck) 1 7 5 f130176 4 8298 19917 = true := by decide +kernel
theorem part130177 : scan (.fork 59 deck) 1 7 5 f130177 4 9298 19918 = true := by decide +kernel
theorem part130178 : scan (.fork 59 deck) 1 7 5 f130178 4 10298 19919 = true := by decide +kernel
theorem part6851 : scan (.fork 59 deck) 1 7 6 f6851 3 1298 1991 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130170
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130172
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130176
  · apply takeCell
    · decide +kernel
    · exact part130177
  · apply takeCell
    · decide +kernel
    · exact part130178
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part130200 : scan (.fork 59 deck) 1 7 5 f130200 4 13398 19932 = true := by decide +kernel
theorem part130202 : scan (.fork 59 deck) 1 7 5 f130202 4 15398 19934 = true := by decide +kernel
theorem part130204 : scan (.fork 59 deck) 1 7 5 f130204 4 17398 19936 = true := by decide +kernel
theorem part130206 : scan (.fork 59 deck) 1 7 5 f130206 4 19398 19938 = true := by decide +kernel
theorem part6852 : scan (.fork 59 deck) 1 7 6 f6852 3 1398 1992 = true := by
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
    · exact part130200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130202
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130204
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130206

theorem part6853 : scan (.fork 59 deck) 1 7 6 f6853 3 1498 1993 = true := by decide +kernel
theorem part130226 : scan (.fork 59 deck) 1 7 5 f130226 4 1598 19940 = true := by decide +kernel
theorem part130230 : scan (.fork 59 deck) 1 7 5 f130230 4 5598 19944 = true := by decide +kernel
theorem part130231 : scan (.fork 59 deck) 1 7 5 f130231 4 6598 19945 = true := by decide +kernel
theorem part130239 : scan (.fork 59 deck) 1 7 5 f130239 4 14598 19953 = true := by decide +kernel
theorem part130240 : scan (.fork 59 deck) 1 7 5 f130240 4 15598 19954 = true := by decide +kernel
theorem part130242 : scan (.fork 59 deck) 1 7 5 f130242 4 17598 19956 = true := by decide +kernel
theorem part130244 : scan (.fork 59 deck) 1 7 5 f130244 4 19598 19958 = true := by decide +kernel
theorem part6854 : scan (.fork 59 deck) 1 7 6 f6854 3 1598 1994 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part130226
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130230
  · apply takeCell
    · decide +kernel
    · exact part130231
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130239
  · apply takeCell
    · decide +kernel
    · exact part130240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130244

theorem part6855 : scan (.fork 59 deck) 1 7 6 f6855 3 1698 1995 = true := by decide +kernel
theorem part6856 : scan (.fork 59 deck) 1 7 6 f6856 3 1798 1996 = true := by decide +kernel
theorem part6857 : scan (.fork 59 deck) 1 7 6 f6857 3 1898 1997 = true := by decide +kernel
theorem part130302 : scan (.fork 59 deck) 1 7 5 f130302 4 1998 19980 = true := by decide +kernel
theorem part130303 : scan (.fork 59 deck) 1 7 5 f130303 4 2998 19981 = true := by decide +kernel
theorem part130304 : scan (.fork 59 deck) 1 7 5 f130304 4 3998 19982 = true := by decide +kernel
theorem part130305 : scan (.fork 59 deck) 1 7 5 f130305 4 4998 19983 = true := by decide +kernel
theorem part130306 : scan (.fork 59 deck) 1 7 5 f130306 4 5998 19984 = true := by decide +kernel
theorem part130308 : scan (.fork 59 deck) 1 7 5 f130308 4 7998 19986 = true := by decide +kernel
theorem part130312 : scan (.fork 59 deck) 1 7 5 f130312 4 11998 19990 = true := by decide +kernel
theorem part130314 : scan (.fork 59 deck) 1 7 5 f130314 4 13998 19992 = true := by decide +kernel
theorem part130316 : scan (.fork 59 deck) 1 7 5 f130316 4 15998 19994 = true := by decide +kernel
theorem part130317 : scan (.fork 59 deck) 1 7 5 f130317 4 16998 19995 = true := by decide +kernel
theorem part130318 : scan (.fork 59 deck) 1 7 5 f130318 4 17998 19996 = true := by decide +kernel
theorem part130320 : scan (.fork 59 deck) 1 7 5 f130320 4 19998 19998 = true := by decide +kernel
theorem part6858 : scan (.fork 59 deck) 1 7 6 f6858 3 1998 1998 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part130302
  · apply takeCell
    · decide +kernel
    · exact part130303
  · apply takeCell
    · decide +kernel
    · exact part130304
  · apply takeCell
    · decide +kernel
    · exact part130305
  · apply takeCell
    · decide +kernel
    · exact part130306
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130308
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130312
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130314
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130316
  · apply takeCell
    · decide +kernel
    · exact part130317
  · apply takeCell
    · decide +kernel
    · exact part130318
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part130320

theorem part360 : scan (.fork 59 deck) 1 7 7 f360 2 198 198 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6840
  · apply takeCell
    · decide +kernel
    · exact part6841
  · apply takeCell
    · decide +kernel
    · exact part6842
  · apply takeCell
    · decide +kernel
    · exact part6843
  · apply takeCell
    · decide +kernel
    · exact part6844
  · apply takeCell
    · decide +kernel
    · exact part6845
  · apply takeCell
    · decide +kernel
    · exact part6846
  · apply takeCell
    · decide +kernel
    · exact part6847
  · apply takeCell
    · decide +kernel
    · exact part6848
  · apply takeCell
    · decide +kernel
    · exact part6849
  · apply takeCell
    · decide +kernel
    · exact part6850
  · apply takeCell
    · decide +kernel
    · exact part6851
  · apply takeCell
    · decide +kernel
    · exact part6852
  · apply takeCell
    · decide +kernel
    · exact part6853
  · apply takeCell
    · decide +kernel
    · exact part6854
  · apply takeCell
    · decide +kernel
    · exact part6855
  · apply takeCell
    · decide +kernel
    · exact part6856
  · apply takeCell
    · decide +kernel
    · exact part6857
  · apply takeCell
    · decide +kernel
    · exact part6858

theorem part18 : scan (.fork 59 deck) 1 7 8 f18 1 18 18 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part342
  · apply takeCell
    · decide +kernel
    · exact part343
  · apply takeCell
    · decide +kernel
    · exact part344
  · apply takeCell
    · decide +kernel
    · exact part345
  · apply takeCell
    · decide +kernel
    · exact part346
  · apply takeCell
    · decide +kernel
    · exact part347
  · apply takeCell
    · decide +kernel
    · exact part348
  · apply takeCell
    · decide +kernel
    · exact part349
  · apply takeCell
    · decide +kernel
    · exact part350
  · apply takeCell
    · decide +kernel
    · exact part351
  · apply takeCell
    · decide +kernel
    · exact part352
  · apply takeCell
    · decide +kernel
    · exact part353
  · apply takeCell
    · decide +kernel
    · exact part354
  · apply takeCell
    · decide +kernel
    · exact part355
  · apply takeCell
    · decide +kernel
    · exact part356
  · apply takeCell
    · decide +kernel
    · exact part357
  · apply takeCell
    · decide +kernel
    · exact part358
  · apply takeCell
    · decide +kernel
    · exact part359
  · apply takeCell
    · decide +kernel
    · exact part360

end FourPhase.Prefix.Numeric.CardsSeven
