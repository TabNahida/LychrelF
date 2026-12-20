import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part152 : scan (.fork 59 deck) 1 7 7 f152 2 8 80 = true := by decide +kernel
theorem part2964 : scan (.fork 59 deck) 1 7 6 f2964 3 48 840 = true := by decide +kernel
theorem part2965 : scan (.fork 59 deck) 1 7 6 f2965 3 148 841 = true := by decide +kernel
theorem part2966 : scan (.fork 59 deck) 1 7 6 f2966 3 248 842 = true := by decide +kernel
theorem part2967 : scan (.fork 59 deck) 1 7 6 f2967 3 348 843 = true := by decide +kernel
theorem part56395 : scan (.fork 59 deck) 1 7 5 f56395 4 3448 8443 = true := by decide +kernel
theorem part56396 : scan (.fork 59 deck) 1 7 5 f56396 4 4448 8444 = true := by decide +kernel
theorem part56397 : scan (.fork 59 deck) 1 7 5 f56397 4 5448 8445 = true := by decide +kernel
theorem part56398 : scan (.fork 59 deck) 1 7 5 f56398 4 6448 8446 = true := by decide +kernel
theorem part56400 : scan (.fork 59 deck) 1 7 5 f56400 4 8448 8448 = true := by decide +kernel
theorem part2968 : scan (.fork 59 deck) 1 7 6 f2968 3 448 844 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part56395
  · apply takeCell
    · decide +kernel
    · exact part56396
  · apply takeCell
    · decide +kernel
    · exact part56397
  · apply takeCell
    · decide +kernel
    · exact part56398
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part56400
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2973 : scan (.fork 59 deck) 1 7 6 f2973 3 948 849 = true := by decide +kernel
theorem part2974 : scan (.fork 59 deck) 1 7 6 f2974 3 1048 850 = true := by decide +kernel
theorem part156 : scan (.fork 59 deck) 1 7 7 f156 2 48 84 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2964
  · apply takeCell
    · decide +kernel
    · exact part2965
  · apply takeCell
    · decide +kernel
    · exact part2966
  · apply takeCell
    · decide +kernel
    · exact part2967
  · apply takeCell
    · decide +kernel
    · exact part2968
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2973
  · apply takeCell
    · decide +kernel
    · exact part2974
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2999 : scan (.fork 59 deck) 1 7 6 f2999 3 1658 866 = true := by decide +kernel
theorem part3000 : scan (.fork 59 deck) 1 7 6 f3000 3 1758 867 = true := by decide +kernel
theorem part157 : scan (.fork 59 deck) 1 7 7 f157 2 58 85 = true := by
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
    · exact part2999
  · apply takeCell
    · decide +kernel
    · exact part3000
  · decide +kernel

theorem part3002 : scan (.fork 59 deck) 1 7 6 f3002 3 68 860 = true := by decide +kernel
theorem part57057 : scan (.fork 59 deck) 1 7 5 f57057 4 168 8610 = true := by decide +kernel
theorem part57060 : scan (.fork 59 deck) 1 7 5 f57060 4 3168 8613 = true := by decide +kernel
theorem part57061 : scan (.fork 59 deck) 1 7 5 f57061 4 4168 8614 = true := by decide +kernel
theorem part57064 : scan (.fork 59 deck) 1 7 5 f57064 4 7168 8617 = true := by decide +kernel
theorem part57065 : scan (.fork 59 deck) 1 7 5 f57065 4 8168 8618 = true := by decide +kernel
theorem part57066 : scan (.fork 59 deck) 1 7 5 f57066 4 9168 8619 = true := by decide +kernel
theorem part57073 : scan (.fork 59 deck) 1 7 5 f57073 4 16168 8626 = true := by decide +kernel
theorem part3003 : scan (.fork 59 deck) 1 7 6 f3003 3 168 861 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57057
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57060
  · apply takeCell
    · decide +kernel
    · exact part57061
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57064
  · apply takeCell
    · decide +kernel
    · exact part57065
  · apply takeCell
    · decide +kernel
    · exact part57066
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57073
  · decide +kernel
  · decide +kernel

theorem part3004 : scan (.fork 59 deck) 1 7 6 f3004 3 268 862 = true := by decide +kernel
theorem part3005 : scan (.fork 59 deck) 1 7 6 f3005 3 368 863 = true := by decide +kernel
theorem part57116 : scan (.fork 59 deck) 1 7 5 f57116 4 2468 8642 = true := by decide +kernel
theorem part57117 : scan (.fork 59 deck) 1 7 5 f57117 4 3468 8643 = true := by decide +kernel
theorem part57124 : scan (.fork 59 deck) 1 7 5 f57124 4 10468 8650 = true := by decide +kernel
theorem part57126 : scan (.fork 59 deck) 1 7 5 f57126 4 12468 8652 = true := by decide +kernel
theorem part57128 : scan (.fork 59 deck) 1 7 5 f57128 4 14468 8654 = true := by decide +kernel
theorem part57130 : scan (.fork 59 deck) 1 7 5 f57130 4 16468 8656 = true := by decide +kernel
theorem part57132 : scan (.fork 59 deck) 1 7 5 f57132 4 18468 8658 = true := by decide +kernel
theorem part3006 : scan (.fork 59 deck) 1 7 6 f3006 3 468 864 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57116
  · apply takeCell
    · decide +kernel
    · exact part57117
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57124
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57126
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57128
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57130
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57132

theorem part57139 : scan (.fork 59 deck) 1 7 5 f57139 4 6568 8656 = true := by decide +kernel
theorem part57140 : scan (.fork 59 deck) 1 7 5 f57140 4 7568 8657 = true := by decide +kernel
theorem part57141 : scan (.fork 59 deck) 1 7 5 f57141 4 8568 8658 = true := by decide +kernel
theorem part57142 : scan (.fork 59 deck) 1 7 5 f57142 4 9568 8659 = true := by decide +kernel
theorem part3007 : scan (.fork 59 deck) 1 7 6 f3007 3 568 865 = true := by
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
    · exact part57139
  · apply takeCell
    · decide +kernel
    · exact part57140
  · apply takeCell
    · decide +kernel
    · exact part57141
  · apply takeCell
    · decide +kernel
    · exact part57142
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3008 : scan (.fork 59 deck) 1 7 6 f3008 3 668 866 = true := by decide +kernel
theorem part3010 : scan (.fork 59 deck) 1 7 6 f3010 3 868 868 = true := by decide +kernel
theorem part3011 : scan (.fork 59 deck) 1 7 6 f3011 3 968 869 = true := by decide +kernel
theorem part3012 : scan (.fork 59 deck) 1 7 6 f3012 3 1068 870 = true := by decide +kernel
theorem part3014 : scan (.fork 59 deck) 1 7 6 f3014 3 1268 872 = true := by decide +kernel
theorem part57287 : scan (.fork 59 deck) 1 7 5 f57287 4 3368 8732 = true := by decide +kernel
theorem part57288 : scan (.fork 59 deck) 1 7 5 f57288 4 4368 8733 = true := by decide +kernel
theorem part57289 : scan (.fork 59 deck) 1 7 5 f57289 4 5368 8734 = true := by decide +kernel
theorem part57294 : scan (.fork 59 deck) 1 7 5 f57294 4 10368 8739 = true := by decide +kernel
theorem part57301 : scan (.fork 59 deck) 1 7 5 f57301 4 17368 8746 = true := by decide +kernel
theorem part3015 : scan (.fork 59 deck) 1 7 6 f3015 3 1368 873 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57287
  · apply takeCell
    · decide +kernel
    · exact part57288
  · apply takeCell
    · decide +kernel
    · exact part57289
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57294
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57301
  · decide +kernel
  · decide +kernel

theorem part3016 : scan (.fork 59 deck) 1 7 6 f3016 3 1468 874 = true := by decide +kernel
theorem part3019 : scan (.fork 59 deck) 1 7 6 f3019 3 1768 877 = true := by decide +kernel
theorem part57380 : scan (.fork 59 deck) 1 7 5 f57380 4 1868 8780 = true := by decide +kernel
theorem part57381 : scan (.fork 59 deck) 1 7 5 f57381 4 2868 8781 = true := by decide +kernel
theorem part57382 : scan (.fork 59 deck) 1 7 5 f57382 4 3868 8782 = true := by decide +kernel
theorem part57383 : scan (.fork 59 deck) 1 7 5 f57383 4 4868 8783 = true := by decide +kernel
theorem part57384 : scan (.fork 59 deck) 1 7 5 f57384 4 5868 8784 = true := by decide +kernel
theorem part57385 : scan (.fork 59 deck) 1 7 5 f57385 4 6868 8785 = true := by decide +kernel
theorem part57386 : scan (.fork 59 deck) 1 7 5 f57386 4 7868 8786 = true := by decide +kernel
theorem part57388 : scan (.fork 59 deck) 1 7 5 f57388 4 9868 8788 = true := by decide +kernel
theorem part57389 : scan (.fork 59 deck) 1 7 5 f57389 4 10868 8789 = true := by decide +kernel
theorem part57390 : scan (.fork 59 deck) 1 7 5 f57390 4 11868 8790 = true := by decide +kernel
theorem part57392 : scan (.fork 59 deck) 1 7 5 f57392 4 13868 8792 = true := by decide +kernel
theorem part57393 : scan (.fork 59 deck) 1 7 5 f57393 4 14868 8793 = true := by decide +kernel
theorem part57394 : scan (.fork 59 deck) 1 7 5 f57394 4 15868 8794 = true := by decide +kernel
theorem part57398 : scan (.fork 59 deck) 1 7 5 f57398 4 19868 8798 = true := by decide +kernel
theorem part3020 : scan (.fork 59 deck) 1 7 6 f3020 3 1868 878 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57380
  · apply takeCell
    · decide +kernel
    · exact part57381
  · apply takeCell
    · decide +kernel
    · exact part57382
  · apply takeCell
    · decide +kernel
    · exact part57383
  · apply takeCell
    · decide +kernel
    · exact part57384
  · apply takeCell
    · decide +kernel
    · exact part57385
  · apply takeCell
    · decide +kernel
    · exact part57386
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57388
  · apply takeCell
    · decide +kernel
    · exact part57389
  · apply takeCell
    · decide +kernel
    · exact part57390
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57392
  · apply takeCell
    · decide +kernel
    · exact part57393
  · apply takeCell
    · decide +kernel
    · exact part57394
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57398

theorem part158 : scan (.fork 59 deck) 1 7 7 f158 2 68 86 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3002
  · apply takeCell
    · decide +kernel
    · exact part3003
  · apply takeCell
    · decide +kernel
    · exact part3004
  · apply takeCell
    · decide +kernel
    · exact part3005
  · apply takeCell
    · decide +kernel
    · exact part3006
  · apply takeCell
    · decide +kernel
    · exact part3007
  · apply takeCell
    · decide +kernel
    · exact part3008
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3010
  · apply takeCell
    · decide +kernel
    · exact part3011
  · apply takeCell
    · decide +kernel
    · exact part3012
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3014
  · apply takeCell
    · decide +kernel
    · exact part3015
  · apply takeCell
    · decide +kernel
    · exact part3016
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3019
  · apply takeCell
    · decide +kernel
    · exact part3020

theorem part3021 : scan (.fork 59 deck) 1 7 6 f3021 3 78 870 = true := by decide +kernel
theorem part3022 : scan (.fork 59 deck) 1 7 6 f3022 3 178 871 = true := by decide +kernel
theorem part3023 : scan (.fork 59 deck) 1 7 6 f3023 3 278 872 = true := by decide +kernel
theorem part3026 : scan (.fork 59 deck) 1 7 6 f3026 3 578 875 = true := by decide +kernel
theorem part3027 : scan (.fork 59 deck) 1 7 6 f3027 3 678 876 = true := by decide +kernel
theorem part3028 : scan (.fork 59 deck) 1 7 6 f3028 3 778 877 = true := by decide +kernel
theorem part3029 : scan (.fork 59 deck) 1 7 6 f3029 3 878 878 = true := by decide +kernel
theorem part57570 : scan (.fork 59 deck) 1 7 5 f57570 4 978 8790 = true := by decide +kernel
theorem part57571 : scan (.fork 59 deck) 1 7 5 f57571 4 1978 8791 = true := by decide +kernel
theorem part57573 : scan (.fork 59 deck) 1 7 5 f57573 4 3978 8793 = true := by decide +kernel
theorem part57575 : scan (.fork 59 deck) 1 7 5 f57575 4 5978 8795 = true := by decide +kernel
theorem part57576 : scan (.fork 59 deck) 1 7 5 f57576 4 6978 8796 = true := by decide +kernel
theorem part57578 : scan (.fork 59 deck) 1 7 5 f57578 4 8978 8798 = true := by decide +kernel
theorem part3030 : scan (.fork 59 deck) 1 7 6 f3030 3 978 879 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57570
  · apply takeCell
    · decide +kernel
    · exact part57571
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57573
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57575
  · apply takeCell
    · decide +kernel
    · exact part57576
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57578
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3031 : scan (.fork 59 deck) 1 7 6 f3031 3 1078 880 = true := by decide +kernel
theorem part57610 : scan (.fork 59 deck) 1 7 5 f57610 4 3178 8812 = true := by decide +kernel
theorem part57613 : scan (.fork 59 deck) 1 7 5 f57613 4 6178 8815 = true := by decide +kernel
theorem part57616 : scan (.fork 59 deck) 1 7 5 f57616 4 9178 8818 = true := by decide +kernel
theorem part57617 : scan (.fork 59 deck) 1 7 5 f57617 4 10178 8819 = true := by decide +kernel
theorem part57618 : scan (.fork 59 deck) 1 7 5 f57618 4 11178 8820 = true := by decide +kernel
theorem part3032 : scan (.fork 59 deck) 1 7 6 f3032 3 1178 881 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57610
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57613
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57616
  · apply takeCell
    · decide +kernel
    · exact part57617
  · apply takeCell
    · decide +kernel
    · exact part57618
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part57629 : scan (.fork 59 deck) 1 7 5 f57629 4 3278 8822 = true := by decide +kernel
theorem part57630 : scan (.fork 59 deck) 1 7 5 f57630 4 4278 8823 = true := by decide +kernel
theorem part57631 : scan (.fork 59 deck) 1 7 5 f57631 4 5278 8824 = true := by decide +kernel
theorem part57633 : scan (.fork 59 deck) 1 7 5 f57633 4 7278 8826 = true := by decide +kernel
theorem part57634 : scan (.fork 59 deck) 1 7 5 f57634 4 8278 8827 = true := by decide +kernel
theorem part57635 : scan (.fork 59 deck) 1 7 5 f57635 4 9278 8828 = true := by decide +kernel
theorem part57636 : scan (.fork 59 deck) 1 7 5 f57636 4 10278 8829 = true := by decide +kernel
theorem part57637 : scan (.fork 59 deck) 1 7 5 f57637 4 11278 8830 = true := by decide +kernel
theorem part3033 : scan (.fork 59 deck) 1 7 6 f3033 3 1278 882 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57629
  · apply takeCell
    · decide +kernel
    · exact part57630
  · apply takeCell
    · decide +kernel
    · exact part57631
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57633
  · apply takeCell
    · decide +kernel
    · exact part57634
  · apply takeCell
    · decide +kernel
    · exact part57635
  · apply takeCell
    · decide +kernel
    · exact part57636
  · apply takeCell
    · decide +kernel
    · exact part57637
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3034 : scan (.fork 59 deck) 1 7 6 f3034 3 1378 883 = true := by decide +kernel
theorem part3035 : scan (.fork 59 deck) 1 7 6 f3035 3 1478 884 = true := by decide +kernel
theorem part57684 : scan (.fork 59 deck) 1 7 5 f57684 4 1578 8850 = true := by decide +kernel
theorem part57685 : scan (.fork 59 deck) 1 7 5 f57685 4 2578 8851 = true := by decide +kernel
theorem part57686 : scan (.fork 59 deck) 1 7 5 f57686 4 3578 8852 = true := by decide +kernel
theorem part57687 : scan (.fork 59 deck) 1 7 5 f57687 4 4578 8853 = true := by decide +kernel
theorem part57692 : scan (.fork 59 deck) 1 7 5 f57692 4 9578 8858 = true := by decide +kernel
theorem part57695 : scan (.fork 59 deck) 1 7 5 f57695 4 12578 8861 = true := by decide +kernel
theorem part3036 : scan (.fork 59 deck) 1 7 6 f3036 3 1578 885 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57684
  · apply takeCell
    · decide +kernel
    · exact part57685
  · apply takeCell
    · decide +kernel
    · exact part57686
  · apply takeCell
    · decide +kernel
    · exact part57687
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57692
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57695
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3037 : scan (.fork 59 deck) 1 7 6 f3037 3 1678 886 = true := by decide +kernel
theorem part57727 : scan (.fork 59 deck) 1 7 5 f57727 4 6778 8875 = true := by decide +kernel
theorem part57728 : scan (.fork 59 deck) 1 7 5 f57728 4 7778 8876 = true := by decide +kernel
theorem part57730 : scan (.fork 59 deck) 1 7 5 f57730 4 9778 8878 = true := by decide +kernel
theorem part57732 : scan (.fork 59 deck) 1 7 5 f57732 4 11778 8880 = true := by decide +kernel
theorem part57735 : scan (.fork 59 deck) 1 7 5 f57735 4 14778 8883 = true := by decide +kernel
theorem part57736 : scan (.fork 59 deck) 1 7 5 f57736 4 15778 8884 = true := by decide +kernel
theorem part57737 : scan (.fork 59 deck) 1 7 5 f57737 4 16778 8885 = true := by decide +kernel
theorem part57739 : scan (.fork 59 deck) 1 7 5 f57739 4 18778 8887 = true := by decide +kernel
theorem part3038 : scan (.fork 59 deck) 1 7 6 f3038 3 1778 887 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57727
  · apply takeCell
    · decide +kernel
    · exact part57728
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57730
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57732
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57735
  · apply takeCell
    · decide +kernel
    · exact part57736
  · apply takeCell
    · decide +kernel
    · exact part57737
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57739
  · decide +kernel

theorem part3039 : scan (.fork 59 deck) 1 7 6 f3039 3 1878 888 = true := by decide +kernel
theorem part159 : scan (.fork 59 deck) 1 7 7 f159 2 78 87 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3021
  · apply takeCell
    · decide +kernel
    · exact part3022
  · apply takeCell
    · decide +kernel
    · exact part3023
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3026
  · apply takeCell
    · decide +kernel
    · exact part3027
  · apply takeCell
    · decide +kernel
    · exact part3028
  · apply takeCell
    · decide +kernel
    · exact part3029
  · apply takeCell
    · decide +kernel
    · exact part3030
  · apply takeCell
    · decide +kernel
    · exact part3031
  · apply takeCell
    · decide +kernel
    · exact part3032
  · apply takeCell
    · decide +kernel
    · exact part3033
  · apply takeCell
    · decide +kernel
    · exact part3034
  · apply takeCell
    · decide +kernel
    · exact part3035
  · apply takeCell
    · decide +kernel
    · exact part3036
  · apply takeCell
    · decide +kernel
    · exact part3037
  · apply takeCell
    · decide +kernel
    · exact part3038
  · apply takeCell
    · decide +kernel
    · exact part3039

theorem part1097440 : scan (.fork 59 deck) 1 7 4 f1097440 5 88 88000 = true := by decide +kernel
theorem part1097441 : scan (.fork 59 deck) 1 7 4 f1097441 5 10088 88001 = true := by decide +kernel
theorem part1097444 : scan (.fork 59 deck) 1 7 4 f1097444 5 40088 88004 = true := by decide +kernel
theorem part1097448 : scan (.fork 59 deck) 1 7 4 f1097448 5 80088 88008 = true := by decide +kernel
theorem part57760 : scan (.fork 59 deck) 1 7 5 f57760 4 88 8800 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1097440
  · apply takeCell
    · decide +kernel
    · exact part1097441
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097444
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097448
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part57761 : scan (.fork 59 deck) 1 7 5 f57761 4 1088 8801 = true := by decide +kernel
theorem part57762 : scan (.fork 59 deck) 1 7 5 f57762 4 2088 8802 = true := by decide +kernel
theorem part57763 : scan (.fork 59 deck) 1 7 5 f57763 4 3088 8803 = true := by decide +kernel
theorem part57764 : scan (.fork 59 deck) 1 7 5 f57764 4 4088 8804 = true := by decide +kernel
theorem part57765 : scan (.fork 59 deck) 1 7 5 f57765 4 5088 8805 = true := by decide +kernel
theorem part57766 : scan (.fork 59 deck) 1 7 5 f57766 4 6088 8806 = true := by decide +kernel
theorem part57767 : scan (.fork 59 deck) 1 7 5 f57767 4 7088 8807 = true := by decide +kernel
theorem part1097598 : scan (.fork 59 deck) 1 7 4 f1097598 5 68088 88086 = true := by decide +kernel
theorem part1097599 : scan (.fork 59 deck) 1 7 4 f1097599 5 78088 88087 = true := by decide +kernel
theorem part1097600 : scan (.fork 59 deck) 1 7 4 f1097600 5 88088 88088 = true := by decide +kernel
theorem part1097601 : scan (.fork 59 deck) 1 7 4 f1097601 5 98088 88089 = true := by decide +kernel
theorem part1097602 : scan (.fork 59 deck) 1 7 4 f1097602 5 108088 88090 = true := by decide +kernel
theorem part1097604 : scan (.fork 59 deck) 1 7 4 f1097604 5 128088 88092 = true := by decide +kernel
theorem part1097606 : scan (.fork 59 deck) 1 7 4 f1097606 5 148088 88094 = true := by decide +kernel
theorem part1097608 : scan (.fork 59 deck) 1 7 4 f1097608 5 168088 88096 = true := by decide +kernel
theorem part57768 : scan (.fork 59 deck) 1 7 5 f57768 4 8088 8808 = true := by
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
    · exact part1097598
  · apply takeCell
    · decide +kernel
    · exact part1097599
  · apply takeCell
    · decide +kernel
    · exact part1097600
  · apply takeCell
    · decide +kernel
    · exact part1097601
  · apply takeCell
    · decide +kernel
    · exact part1097602
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097604
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097608
  · decide +kernel
  · decide +kernel

theorem part57769 : scan (.fork 59 deck) 1 7 5 f57769 4 9088 8809 = true := by decide +kernel
theorem part57770 : scan (.fork 59 deck) 1 7 5 f57770 4 10088 8810 = true := by decide +kernel
theorem part57772 : scan (.fork 59 deck) 1 7 5 f57772 4 12088 8812 = true := by decide +kernel
theorem part57774 : scan (.fork 59 deck) 1 7 5 f57774 4 14088 8814 = true := by decide +kernel
theorem part57776 : scan (.fork 59 deck) 1 7 5 f57776 4 16088 8816 = true := by decide +kernel
theorem part57777 : scan (.fork 59 deck) 1 7 5 f57777 4 17088 8817 = true := by decide +kernel
theorem part57778 : scan (.fork 59 deck) 1 7 5 f57778 4 18088 8818 = true := by decide +kernel
theorem part3040 : scan (.fork 59 deck) 1 7 6 f3040 3 88 880 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57760
  · apply takeCell
    · decide +kernel
    · exact part57761
  · apply takeCell
    · decide +kernel
    · exact part57762
  · apply takeCell
    · decide +kernel
    · exact part57763
  · apply takeCell
    · decide +kernel
    · exact part57764
  · apply takeCell
    · decide +kernel
    · exact part57765
  · apply takeCell
    · decide +kernel
    · exact part57766
  · apply takeCell
    · decide +kernel
    · exact part57767
  · apply takeCell
    · decide +kernel
    · exact part57768
  · apply takeCell
    · decide +kernel
    · exact part57769
  · apply takeCell
    · decide +kernel
    · exact part57770
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57772
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57774
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57776
  · apply takeCell
    · decide +kernel
    · exact part57777
  · apply takeCell
    · decide +kernel
    · exact part57778

theorem part57779 : scan (.fork 59 deck) 1 7 5 f57779 4 188 8810 = true := by decide +kernel
theorem part57780 : scan (.fork 59 deck) 1 7 5 f57780 4 1188 8811 = true := by decide +kernel
theorem part1097840 : scan (.fork 59 deck) 1 7 4 f1097840 5 12188 88121 = true := by decide +kernel
theorem part1097842 : scan (.fork 59 deck) 1 7 4 f1097842 5 32188 88123 = true := by decide +kernel
theorem part1097843 : scan (.fork 59 deck) 1 7 4 f1097843 5 42188 88124 = true := by decide +kernel
theorem part1097844 : scan (.fork 59 deck) 1 7 4 f1097844 5 52188 88125 = true := by decide +kernel
theorem part1097845 : scan (.fork 59 deck) 1 7 4 f1097845 5 62188 88126 = true := by decide +kernel
theorem part1097846 : scan (.fork 59 deck) 1 7 4 f1097846 5 72188 88127 = true := by decide +kernel
theorem part57781 : scan (.fork 59 deck) 1 7 5 f57781 4 2188 8812 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097842
  · apply takeCell
    · decide +kernel
    · exact part1097843
  · apply takeCell
    · decide +kernel
    · exact part1097844
  · apply takeCell
    · decide +kernel
    · exact part1097845
  · apply takeCell
    · decide +kernel
    · exact part1097846
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part57782 : scan (.fork 59 deck) 1 7 5 f57782 4 3188 8813 = true := by decide +kernel
theorem part57783 : scan (.fork 59 deck) 1 7 5 f57783 4 4188 8814 = true := by decide +kernel
theorem part57784 : scan (.fork 59 deck) 1 7 5 f57784 4 5188 8815 = true := by decide +kernel
theorem part57785 : scan (.fork 59 deck) 1 7 5 f57785 4 6188 8816 = true := by decide +kernel
theorem part57787 : scan (.fork 59 deck) 1 7 5 f57787 4 8188 8818 = true := by decide +kernel
theorem part1097981 : scan (.fork 59 deck) 1 7 4 f1097981 5 99188 88199 = true := by decide +kernel
theorem part1097986 : scan (.fork 59 deck) 1 7 4 f1097986 5 149188 88204 = true := by decide +kernel
theorem part1097988 : scan (.fork 59 deck) 1 7 4 f1097988 5 169188 88206 = true := by decide +kernel
theorem part1097990 : scan (.fork 59 deck) 1 7 4 f1097990 5 189188 88208 = true := by decide +kernel
theorem part57788 : scan (.fork 59 deck) 1 7 5 f57788 4 9188 8819 = true := by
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
    · exact part1097981
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097986
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097988
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1097990

theorem part57789 : scan (.fork 59 deck) 1 7 5 f57789 4 10188 8820 = true := by decide +kernel
theorem part57792 : scan (.fork 59 deck) 1 7 5 f57792 4 13188 8823 = true := by decide +kernel
theorem part57794 : scan (.fork 59 deck) 1 7 5 f57794 4 15188 8825 = true := by decide +kernel
theorem part57796 : scan (.fork 59 deck) 1 7 5 f57796 4 17188 8827 = true := by decide +kernel
theorem part3041 : scan (.fork 59 deck) 1 7 6 f3041 3 188 881 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57779
  · apply takeCell
    · decide +kernel
    · exact part57780
  · apply takeCell
    · decide +kernel
    · exact part57781
  · apply takeCell
    · decide +kernel
    · exact part57782
  · apply takeCell
    · decide +kernel
    · exact part57783
  · apply takeCell
    · decide +kernel
    · exact part57784
  · apply takeCell
    · decide +kernel
    · exact part57785
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57787
  · apply takeCell
    · decide +kernel
    · exact part57788
  · apply takeCell
    · decide +kernel
    · exact part57789
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57792
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57794
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57796
  · decide +kernel

theorem part57799 : scan (.fork 59 deck) 1 7 5 f57799 4 1288 8821 = true := by decide +kernel
theorem part57800 : scan (.fork 59 deck) 1 7 5 f57800 4 2288 8822 = true := by decide +kernel
theorem part57801 : scan (.fork 59 deck) 1 7 5 f57801 4 3288 8823 = true := by decide +kernel
theorem part1098240 : scan (.fork 59 deck) 1 7 4 f1098240 5 24288 88242 = true := by decide +kernel
theorem part1098242 : scan (.fork 59 deck) 1 7 4 f1098242 5 44288 88244 = true := by decide +kernel
theorem part1098243 : scan (.fork 59 deck) 1 7 4 f1098243 5 54288 88245 = true := by decide +kernel
theorem part1098244 : scan (.fork 59 deck) 1 7 4 f1098244 5 64288 88246 = true := by decide +kernel
theorem part1098246 : scan (.fork 59 deck) 1 7 4 f1098246 5 84288 88248 = true := by decide +kernel
theorem part1098252 : scan (.fork 59 deck) 1 7 4 f1098252 5 144288 88254 = true := by decide +kernel
theorem part1098255 : scan (.fork 59 deck) 1 7 4 f1098255 5 174288 88257 = true := by decide +kernel
theorem part1098256 : scan (.fork 59 deck) 1 7 4 f1098256 5 184288 88258 = true := by decide +kernel
theorem part57802 : scan (.fork 59 deck) 1 7 5 f57802 4 4288 8824 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1098240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1098242
  · apply takeCell
    · decide +kernel
    · exact part1098243
  · apply takeCell
    · decide +kernel
    · exact part1098244
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1098246
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1098252
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1098255
  · apply takeCell
    · decide +kernel
    · exact part1098256

theorem part57803 : scan (.fork 59 deck) 1 7 5 f57803 4 5288 8825 = true := by decide +kernel
theorem part57804 : scan (.fork 59 deck) 1 7 5 f57804 4 6288 8826 = true := by decide +kernel
theorem part57805 : scan (.fork 59 deck) 1 7 5 f57805 4 7288 8827 = true := by decide +kernel
theorem part57806 : scan (.fork 59 deck) 1 7 5 f57806 4 8288 8828 = true := by decide +kernel
theorem part57807 : scan (.fork 59 deck) 1 7 5 f57807 4 9288 8829 = true := by decide +kernel
theorem part57808 : scan (.fork 59 deck) 1 7 5 f57808 4 10288 8830 = true := by decide +kernel
theorem part57809 : scan (.fork 59 deck) 1 7 5 f57809 4 11288 8831 = true := by decide +kernel
theorem part57810 : scan (.fork 59 deck) 1 7 5 f57810 4 12288 8832 = true := by decide +kernel
theorem part57811 : scan (.fork 59 deck) 1 7 5 f57811 4 13288 8833 = true := by decide +kernel
theorem part57812 : scan (.fork 59 deck) 1 7 5 f57812 4 14288 8834 = true := by decide +kernel
theorem part57813 : scan (.fork 59 deck) 1 7 5 f57813 4 15288 8835 = true := by decide +kernel
theorem part57815 : scan (.fork 59 deck) 1 7 5 f57815 4 17288 8837 = true := by decide +kernel
theorem part57816 : scan (.fork 59 deck) 1 7 5 f57816 4 18288 8838 = true := by decide +kernel
theorem part3042 : scan (.fork 59 deck) 1 7 6 f3042 3 288 882 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57799
  · apply takeCell
    · decide +kernel
    · exact part57800
  · apply takeCell
    · decide +kernel
    · exact part57801
  · apply takeCell
    · decide +kernel
    · exact part57802
  · apply takeCell
    · decide +kernel
    · exact part57803
  · apply takeCell
    · decide +kernel
    · exact part57804
  · apply takeCell
    · decide +kernel
    · exact part57805
  · apply takeCell
    · decide +kernel
    · exact part57806
  · apply takeCell
    · decide +kernel
    · exact part57807
  · apply takeCell
    · decide +kernel
    · exact part57808
  · apply takeCell
    · decide +kernel
    · exact part57809
  · apply takeCell
    · decide +kernel
    · exact part57810
  · apply takeCell
    · decide +kernel
    · exact part57811
  · apply takeCell
    · decide +kernel
    · exact part57812
  · apply takeCell
    · decide +kernel
    · exact part57813
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57815
  · apply takeCell
    · decide +kernel
    · exact part57816

theorem part57817 : scan (.fork 59 deck) 1 7 5 f57817 4 388 8830 = true := by decide +kernel
theorem part57818 : scan (.fork 59 deck) 1 7 5 f57818 4 1388 8831 = true := by decide +kernel
theorem part57820 : scan (.fork 59 deck) 1 7 5 f57820 4 3388 8833 = true := by decide +kernel
theorem part57821 : scan (.fork 59 deck) 1 7 5 f57821 4 4388 8834 = true := by decide +kernel
theorem part57822 : scan (.fork 59 deck) 1 7 5 f57822 4 5388 8835 = true := by decide +kernel
theorem part57823 : scan (.fork 59 deck) 1 7 5 f57823 4 6388 8836 = true := by decide +kernel
theorem part57825 : scan (.fork 59 deck) 1 7 5 f57825 4 8388 8838 = true := by decide +kernel
theorem part57826 : scan (.fork 59 deck) 1 7 5 f57826 4 9388 8839 = true := by decide +kernel
theorem part57828 : scan (.fork 59 deck) 1 7 5 f57828 4 11388 8841 = true := by decide +kernel
theorem part57829 : scan (.fork 59 deck) 1 7 5 f57829 4 12388 8842 = true := by decide +kernel
theorem part3043 : scan (.fork 59 deck) 1 7 6 f3043 3 388 883 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57817
  · apply takeCell
    · decide +kernel
    · exact part57818
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57820
  · apply takeCell
    · decide +kernel
    · exact part57821
  · apply takeCell
    · decide +kernel
    · exact part57822
  · apply takeCell
    · decide +kernel
    · exact part57823
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57825
  · apply takeCell
    · decide +kernel
    · exact part57826
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57828
  · apply takeCell
    · decide +kernel
    · exact part57829
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part57836 : scan (.fork 59 deck) 1 7 5 f57836 4 488 8840 = true := by decide +kernel
theorem part57837 : scan (.fork 59 deck) 1 7 5 f57837 4 1488 8841 = true := by decide +kernel
theorem part57838 : scan (.fork 59 deck) 1 7 5 f57838 4 2488 8842 = true := by decide +kernel
theorem part57839 : scan (.fork 59 deck) 1 7 5 f57839 4 3488 8843 = true := by decide +kernel
theorem part57840 : scan (.fork 59 deck) 1 7 5 f57840 4 4488 8844 = true := by decide +kernel
theorem part57841 : scan (.fork 59 deck) 1 7 5 f57841 4 5488 8845 = true := by decide +kernel
theorem part57842 : scan (.fork 59 deck) 1 7 5 f57842 4 6488 8846 = true := by decide +kernel
theorem part57843 : scan (.fork 59 deck) 1 7 5 f57843 4 7488 8847 = true := by decide +kernel
theorem part1099040 : scan (.fork 59 deck) 1 7 4 f1099040 5 48488 88484 = true := by decide +kernel
theorem part1099042 : scan (.fork 59 deck) 1 7 4 f1099042 5 68488 88486 = true := by decide +kernel
theorem part1099044 : scan (.fork 59 deck) 1 7 4 f1099044 5 88488 88488 = true := by decide +kernel
theorem part1099045 : scan (.fork 59 deck) 1 7 4 f1099045 5 98488 88489 = true := by decide +kernel
theorem part57844 : scan (.fork 59 deck) 1 7 5 f57844 4 8488 8848 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1099040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1099042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1099044
  · apply takeCell
    · decide +kernel
    · exact part1099045
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part57845 : scan (.fork 59 deck) 1 7 5 f57845 4 9488 8849 = true := by decide +kernel
theorem part57847 : scan (.fork 59 deck) 1 7 5 f57847 4 11488 8851 = true := by decide +kernel
theorem part57848 : scan (.fork 59 deck) 1 7 5 f57848 4 12488 8852 = true := by decide +kernel
theorem part57850 : scan (.fork 59 deck) 1 7 5 f57850 4 14488 8854 = true := by decide +kernel
theorem part57851 : scan (.fork 59 deck) 1 7 5 f57851 4 15488 8855 = true := by decide +kernel
theorem part57852 : scan (.fork 59 deck) 1 7 5 f57852 4 16488 8856 = true := by decide +kernel
theorem part57853 : scan (.fork 59 deck) 1 7 5 f57853 4 17488 8857 = true := by decide +kernel
theorem part57854 : scan (.fork 59 deck) 1 7 5 f57854 4 18488 8858 = true := by decide +kernel
theorem part3044 : scan (.fork 59 deck) 1 7 6 f3044 3 488 884 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57836
  · apply takeCell
    · decide +kernel
    · exact part57837
  · apply takeCell
    · decide +kernel
    · exact part57838
  · apply takeCell
    · decide +kernel
    · exact part57839
  · apply takeCell
    · decide +kernel
    · exact part57840
  · apply takeCell
    · decide +kernel
    · exact part57841
  · apply takeCell
    · decide +kernel
    · exact part57842
  · apply takeCell
    · decide +kernel
    · exact part57843
  · apply takeCell
    · decide +kernel
    · exact part57844
  · apply takeCell
    · decide +kernel
    · exact part57845
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57847
  · apply takeCell
    · decide +kernel
    · exact part57848
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57850
  · apply takeCell
    · decide +kernel
    · exact part57851
  · apply takeCell
    · decide +kernel
    · exact part57852
  · apply takeCell
    · decide +kernel
    · exact part57853
  · apply takeCell
    · decide +kernel
    · exact part57854

theorem part57855 : scan (.fork 59 deck) 1 7 5 f57855 4 588 8850 = true := by decide +kernel
theorem part57856 : scan (.fork 59 deck) 1 7 5 f57856 4 1588 8851 = true := by decide +kernel
theorem part57859 : scan (.fork 59 deck) 1 7 5 f57859 4 4588 8854 = true := by decide +kernel
theorem part57860 : scan (.fork 59 deck) 1 7 5 f57860 4 5588 8855 = true := by decide +kernel
theorem part57861 : scan (.fork 59 deck) 1 7 5 f57861 4 6588 8856 = true := by decide +kernel
theorem part57862 : scan (.fork 59 deck) 1 7 5 f57862 4 7588 8857 = true := by decide +kernel
theorem part57863 : scan (.fork 59 deck) 1 7 5 f57863 4 8588 8858 = true := by decide +kernel
theorem part1099424 : scan (.fork 59 deck) 1 7 4 f1099424 5 89588 88598 = true := by decide +kernel
theorem part1099425 : scan (.fork 59 deck) 1 7 4 f1099425 5 99588 88599 = true := by decide +kernel
theorem part1099429 : scan (.fork 59 deck) 1 7 4 f1099429 5 139588 88603 = true := by decide +kernel
theorem part57864 : scan (.fork 59 deck) 1 7 5 f57864 4 9588 8859 = true := by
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
    · exact part1099424
  · apply takeCell
    · decide +kernel
    · exact part1099425
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1099429
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part57865 : scan (.fork 59 deck) 1 7 5 f57865 4 10588 8860 = true := by decide +kernel
theorem part57868 : scan (.fork 59 deck) 1 7 5 f57868 4 13588 8863 = true := by decide +kernel
theorem part57869 : scan (.fork 59 deck) 1 7 5 f57869 4 14588 8864 = true := by decide +kernel
theorem part57870 : scan (.fork 59 deck) 1 7 5 f57870 4 15588 8865 = true := by decide +kernel
theorem part57871 : scan (.fork 59 deck) 1 7 5 f57871 4 16588 8866 = true := by decide +kernel
theorem part57872 : scan (.fork 59 deck) 1 7 5 f57872 4 17588 8867 = true := by decide +kernel
theorem part3045 : scan (.fork 59 deck) 1 7 6 f3045 3 588 885 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57855
  · apply takeCell
    · decide +kernel
    · exact part57856
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57859
  · apply takeCell
    · decide +kernel
    · exact part57860
  · apply takeCell
    · decide +kernel
    · exact part57861
  · apply takeCell
    · decide +kernel
    · exact part57862
  · apply takeCell
    · decide +kernel
    · exact part57863
  · apply takeCell
    · decide +kernel
    · exact part57864
  · apply takeCell
    · decide +kernel
    · exact part57865
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57868
  · apply takeCell
    · decide +kernel
    · exact part57869
  · apply takeCell
    · decide +kernel
    · exact part57870
  · apply takeCell
    · decide +kernel
    · exact part57871
  · apply takeCell
    · decide +kernel
    · exact part57872
  · decide +kernel

theorem part57879 : scan (.fork 59 deck) 1 7 5 f57879 4 5688 8865 = true := by decide +kernel
theorem part57880 : scan (.fork 59 deck) 1 7 5 f57880 4 6688 8866 = true := by decide +kernel
theorem part57881 : scan (.fork 59 deck) 1 7 5 f57881 4 7688 8867 = true := by decide +kernel
theorem part57882 : scan (.fork 59 deck) 1 7 5 f57882 4 8688 8868 = true := by decide +kernel
theorem part57883 : scan (.fork 59 deck) 1 7 5 f57883 4 9688 8869 = true := by decide +kernel
theorem part57884 : scan (.fork 59 deck) 1 7 5 f57884 4 10688 8870 = true := by decide +kernel
theorem part57885 : scan (.fork 59 deck) 1 7 5 f57885 4 11688 8871 = true := by decide +kernel
theorem part57887 : scan (.fork 59 deck) 1 7 5 f57887 4 13688 8873 = true := by decide +kernel
theorem part57889 : scan (.fork 59 deck) 1 7 5 f57889 4 15688 8875 = true := by decide +kernel
theorem part57890 : scan (.fork 59 deck) 1 7 5 f57890 4 16688 8876 = true := by decide +kernel
theorem part57892 : scan (.fork 59 deck) 1 7 5 f57892 4 18688 8878 = true := by decide +kernel
theorem part3046 : scan (.fork 59 deck) 1 7 6 f3046 3 688 886 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57879
  · apply takeCell
    · decide +kernel
    · exact part57880
  · apply takeCell
    · decide +kernel
    · exact part57881
  · apply takeCell
    · decide +kernel
    · exact part57882
  · apply takeCell
    · decide +kernel
    · exact part57883
  · apply takeCell
    · decide +kernel
    · exact part57884
  · apply takeCell
    · decide +kernel
    · exact part57885
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57887
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57889
  · apply takeCell
    · decide +kernel
    · exact part57890
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57892

theorem part57899 : scan (.fork 59 deck) 1 7 5 f57899 4 6788 8876 = true := by decide +kernel
theorem part57900 : scan (.fork 59 deck) 1 7 5 f57900 4 7788 8877 = true := by decide +kernel
theorem part57901 : scan (.fork 59 deck) 1 7 5 f57901 4 8788 8878 = true := by decide +kernel
theorem part57902 : scan (.fork 59 deck) 1 7 5 f57902 4 9788 8879 = true := by decide +kernel
theorem part57903 : scan (.fork 59 deck) 1 7 5 f57903 4 10788 8880 = true := by decide +kernel
theorem part57907 : scan (.fork 59 deck) 1 7 5 f57907 4 14788 8884 = true := by decide +kernel
theorem part57908 : scan (.fork 59 deck) 1 7 5 f57908 4 15788 8885 = true := by decide +kernel
theorem part57909 : scan (.fork 59 deck) 1 7 5 f57909 4 16788 8886 = true := by decide +kernel
theorem part3047 : scan (.fork 59 deck) 1 7 6 f3047 3 788 887 = true := by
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
    · exact part57899
  · apply takeCell
    · decide +kernel
    · exact part57900
  · apply takeCell
    · decide +kernel
    · exact part57901
  · apply takeCell
    · decide +kernel
    · exact part57902
  · apply takeCell
    · decide +kernel
    · exact part57903
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57907
  · apply takeCell
    · decide +kernel
    · exact part57908
  · apply takeCell
    · decide +kernel
    · exact part57909
  · decide +kernel
  · decide +kernel

theorem part57918 : scan (.fork 59 deck) 1 7 5 f57918 4 6888 8886 = true := by decide +kernel
theorem part57919 : scan (.fork 59 deck) 1 7 5 f57919 4 7888 8887 = true := by decide +kernel
theorem part57920 : scan (.fork 59 deck) 1 7 5 f57920 4 8888 8888 = true := by decide +kernel
theorem part57921 : scan (.fork 59 deck) 1 7 5 f57921 4 9888 8889 = true := by decide +kernel
theorem part57922 : scan (.fork 59 deck) 1 7 5 f57922 4 10888 8890 = true := by decide +kernel
theorem part57923 : scan (.fork 59 deck) 1 7 5 f57923 4 11888 8891 = true := by decide +kernel
theorem part57924 : scan (.fork 59 deck) 1 7 5 f57924 4 12888 8892 = true := by decide +kernel
theorem part57925 : scan (.fork 59 deck) 1 7 5 f57925 4 13888 8893 = true := by decide +kernel
theorem part57926 : scan (.fork 59 deck) 1 7 5 f57926 4 14888 8894 = true := by decide +kernel
theorem part57927 : scan (.fork 59 deck) 1 7 5 f57927 4 15888 8895 = true := by decide +kernel
theorem part57928 : scan (.fork 59 deck) 1 7 5 f57928 4 16888 8896 = true := by decide +kernel
theorem part57929 : scan (.fork 59 deck) 1 7 5 f57929 4 17888 8897 = true := by decide +kernel
theorem part57930 : scan (.fork 59 deck) 1 7 5 f57930 4 18888 8898 = true := by decide +kernel
theorem part3048 : scan (.fork 59 deck) 1 7 6 f3048 3 888 888 = true := by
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
    · exact part57918
  · apply takeCell
    · decide +kernel
    · exact part57919
  · apply takeCell
    · decide +kernel
    · exact part57920
  · apply takeCell
    · decide +kernel
    · exact part57921
  · apply takeCell
    · decide +kernel
    · exact part57922
  · apply takeCell
    · decide +kernel
    · exact part57923
  · apply takeCell
    · decide +kernel
    · exact part57924
  · apply takeCell
    · decide +kernel
    · exact part57925
  · apply takeCell
    · decide +kernel
    · exact part57926
  · apply takeCell
    · decide +kernel
    · exact part57927
  · apply takeCell
    · decide +kernel
    · exact part57928
  · apply takeCell
    · decide +kernel
    · exact part57929
  · apply takeCell
    · decide +kernel
    · exact part57930

theorem part57932 : scan (.fork 59 deck) 1 7 5 f57932 4 1988 8891 = true := by decide +kernel
theorem part57933 : scan (.fork 59 deck) 1 7 5 f57933 4 2988 8892 = true := by decide +kernel
theorem part57934 : scan (.fork 59 deck) 1 7 5 f57934 4 3988 8893 = true := by decide +kernel
theorem part57935 : scan (.fork 59 deck) 1 7 5 f57935 4 4988 8894 = true := by decide +kernel
theorem part57936 : scan (.fork 59 deck) 1 7 5 f57936 4 5988 8895 = true := by decide +kernel
theorem part57937 : scan (.fork 59 deck) 1 7 5 f57937 4 6988 8896 = true := by decide +kernel
theorem part57938 : scan (.fork 59 deck) 1 7 5 f57938 4 7988 8897 = true := by decide +kernel
theorem part57939 : scan (.fork 59 deck) 1 7 5 f57939 4 8988 8898 = true := by decide +kernel
theorem part57940 : scan (.fork 59 deck) 1 7 5 f57940 4 9988 8899 = true := by decide +kernel
theorem part57941 : scan (.fork 59 deck) 1 7 5 f57941 4 10988 8900 = true := by decide +kernel
theorem part57942 : scan (.fork 59 deck) 1 7 5 f57942 4 11988 8901 = true := by decide +kernel
theorem part57943 : scan (.fork 59 deck) 1 7 5 f57943 4 12988 8902 = true := by decide +kernel
theorem part57944 : scan (.fork 59 deck) 1 7 5 f57944 4 13988 8903 = true := by decide +kernel
theorem part57945 : scan (.fork 59 deck) 1 7 5 f57945 4 14988 8904 = true := by decide +kernel
theorem part57946 : scan (.fork 59 deck) 1 7 5 f57946 4 15988 8905 = true := by decide +kernel
theorem part57947 : scan (.fork 59 deck) 1 7 5 f57947 4 16988 8906 = true := by decide +kernel
theorem part57948 : scan (.fork 59 deck) 1 7 5 f57948 4 17988 8907 = true := by decide +kernel
theorem part57949 : scan (.fork 59 deck) 1 7 5 f57949 4 18988 8908 = true := by decide +kernel
theorem part3049 : scan (.fork 59 deck) 1 7 6 f3049 3 988 889 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57932
  · apply takeCell
    · decide +kernel
    · exact part57933
  · apply takeCell
    · decide +kernel
    · exact part57934
  · apply takeCell
    · decide +kernel
    · exact part57935
  · apply takeCell
    · decide +kernel
    · exact part57936
  · apply takeCell
    · decide +kernel
    · exact part57937
  · apply takeCell
    · decide +kernel
    · exact part57938
  · apply takeCell
    · decide +kernel
    · exact part57939
  · apply takeCell
    · decide +kernel
    · exact part57940
  · apply takeCell
    · decide +kernel
    · exact part57941
  · apply takeCell
    · decide +kernel
    · exact part57942
  · apply takeCell
    · decide +kernel
    · exact part57943
  · apply takeCell
    · decide +kernel
    · exact part57944
  · apply takeCell
    · decide +kernel
    · exact part57945
  · apply takeCell
    · decide +kernel
    · exact part57946
  · apply takeCell
    · decide +kernel
    · exact part57947
  · apply takeCell
    · decide +kernel
    · exact part57948
  · apply takeCell
    · decide +kernel
    · exact part57949

theorem part57951 : scan (.fork 59 deck) 1 7 5 f57951 4 2088 8901 = true := by decide +kernel
theorem part57952 : scan (.fork 59 deck) 1 7 5 f57952 4 3088 8902 = true := by decide +kernel
theorem part57953 : scan (.fork 59 deck) 1 7 5 f57953 4 4088 8903 = true := by decide +kernel
theorem part57955 : scan (.fork 59 deck) 1 7 5 f57955 4 6088 8905 = true := by decide +kernel
theorem part57956 : scan (.fork 59 deck) 1 7 5 f57956 4 7088 8906 = true := by decide +kernel
theorem part57957 : scan (.fork 59 deck) 1 7 5 f57957 4 8088 8907 = true := by decide +kernel
theorem part57958 : scan (.fork 59 deck) 1 7 5 f57958 4 9088 8908 = true := by decide +kernel
theorem part57959 : scan (.fork 59 deck) 1 7 5 f57959 4 10088 8909 = true := by decide +kernel
theorem part57960 : scan (.fork 59 deck) 1 7 5 f57960 4 11088 8910 = true := by decide +kernel
theorem part57962 : scan (.fork 59 deck) 1 7 5 f57962 4 13088 8912 = true := by decide +kernel
theorem part57963 : scan (.fork 59 deck) 1 7 5 f57963 4 14088 8913 = true := by decide +kernel
theorem part57964 : scan (.fork 59 deck) 1 7 5 f57964 4 15088 8914 = true := by decide +kernel
theorem part57966 : scan (.fork 59 deck) 1 7 5 f57966 4 17088 8916 = true := by decide +kernel
theorem part1101392 : scan (.fork 59 deck) 1 7 4 f1101392 5 19088 89180 = true := by decide +kernel
theorem part1101399 : scan (.fork 59 deck) 1 7 4 f1101399 5 89088 89187 = true := by decide +kernel
theorem part1101400 : scan (.fork 59 deck) 1 7 4 f1101400 5 99088 89188 = true := by decide +kernel
theorem part1101404 : scan (.fork 59 deck) 1 7 4 f1101404 5 139088 89192 = true := by decide +kernel
theorem part1101408 : scan (.fork 59 deck) 1 7 4 f1101408 5 179088 89196 = true := by decide +kernel
theorem part57968 : scan (.fork 59 deck) 1 7 5 f57968 4 19088 8918 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1101392
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1101399
  · apply takeCell
    · decide +kernel
    · exact part1101400
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1101404
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1101408
  · decide +kernel
  · decide +kernel

theorem part3050 : scan (.fork 59 deck) 1 7 6 f3050 3 1088 890 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57951
  · apply takeCell
    · decide +kernel
    · exact part57952
  · apply takeCell
    · decide +kernel
    · exact part57953
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57955
  · apply takeCell
    · decide +kernel
    · exact part57956
  · apply takeCell
    · decide +kernel
    · exact part57957
  · apply takeCell
    · decide +kernel
    · exact part57958
  · apply takeCell
    · decide +kernel
    · exact part57959
  · apply takeCell
    · decide +kernel
    · exact part57960
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57962
  · apply takeCell
    · decide +kernel
    · exact part57963
  · apply takeCell
    · decide +kernel
    · exact part57964
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57968

theorem part57969 : scan (.fork 59 deck) 1 7 5 f57969 4 1188 8910 = true := by decide +kernel
theorem part57970 : scan (.fork 59 deck) 1 7 5 f57970 4 2188 8911 = true := by decide +kernel
theorem part57971 : scan (.fork 59 deck) 1 7 5 f57971 4 3188 8912 = true := by decide +kernel
theorem part57972 : scan (.fork 59 deck) 1 7 5 f57972 4 4188 8913 = true := by decide +kernel
theorem part57974 : scan (.fork 59 deck) 1 7 5 f57974 4 6188 8915 = true := by decide +kernel
theorem part57975 : scan (.fork 59 deck) 1 7 5 f57975 4 7188 8916 = true := by decide +kernel
theorem part57976 : scan (.fork 59 deck) 1 7 5 f57976 4 8188 8917 = true := by decide +kernel
theorem part57978 : scan (.fork 59 deck) 1 7 5 f57978 4 10188 8919 = true := by decide +kernel
theorem part57984 : scan (.fork 59 deck) 1 7 5 f57984 4 16188 8925 = true := by decide +kernel
theorem part3051 : scan (.fork 59 deck) 1 7 6 f3051 3 1188 891 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57969
  · apply takeCell
    · decide +kernel
    · exact part57970
  · apply takeCell
    · decide +kernel
    · exact part57971
  · apply takeCell
    · decide +kernel
    · exact part57972
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57974
  · apply takeCell
    · decide +kernel
    · exact part57975
  · apply takeCell
    · decide +kernel
    · exact part57976
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57978
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57984
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3052 : scan (.fork 59 deck) 1 7 6 f3052 3 1288 892 = true := by decide +kernel
theorem part58007 : scan (.fork 59 deck) 1 7 5 f58007 4 1388 8930 = true := by decide +kernel
theorem part58008 : scan (.fork 59 deck) 1 7 5 f58008 4 2388 8931 = true := by decide +kernel
theorem part58009 : scan (.fork 59 deck) 1 7 5 f58009 4 3388 8932 = true := by decide +kernel
theorem part58010 : scan (.fork 59 deck) 1 7 5 f58010 4 4388 8933 = true := by decide +kernel
theorem part58011 : scan (.fork 59 deck) 1 7 5 f58011 4 5388 8934 = true := by decide +kernel
theorem part58012 : scan (.fork 59 deck) 1 7 5 f58012 4 6388 8935 = true := by decide +kernel
theorem part58013 : scan (.fork 59 deck) 1 7 5 f58013 4 7388 8936 = true := by decide +kernel
theorem part58014 : scan (.fork 59 deck) 1 7 5 f58014 4 8388 8937 = true := by decide +kernel
theorem part58015 : scan (.fork 59 deck) 1 7 5 f58015 4 9388 8938 = true := by decide +kernel
theorem part58016 : scan (.fork 59 deck) 1 7 5 f58016 4 10388 8939 = true := by decide +kernel
theorem part58018 : scan (.fork 59 deck) 1 7 5 f58018 4 12388 8941 = true := by decide +kernel
theorem part58020 : scan (.fork 59 deck) 1 7 5 f58020 4 14388 8943 = true := by decide +kernel
theorem part58023 : scan (.fork 59 deck) 1 7 5 f58023 4 17388 8946 = true := by decide +kernel
theorem part58024 : scan (.fork 59 deck) 1 7 5 f58024 4 18388 8947 = true := by decide +kernel
theorem part3053 : scan (.fork 59 deck) 1 7 6 f3053 3 1388 893 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58007
  · apply takeCell
    · decide +kernel
    · exact part58008
  · apply takeCell
    · decide +kernel
    · exact part58009
  · apply takeCell
    · decide +kernel
    · exact part58010
  · apply takeCell
    · decide +kernel
    · exact part58011
  · apply takeCell
    · decide +kernel
    · exact part58012
  · apply takeCell
    · decide +kernel
    · exact part58013
  · apply takeCell
    · decide +kernel
    · exact part58014
  · apply takeCell
    · decide +kernel
    · exact part58015
  · apply takeCell
    · decide +kernel
    · exact part58016
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58018
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58020
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58023
  · apply takeCell
    · decide +kernel
    · exact part58024
  · decide +kernel

theorem part58028 : scan (.fork 59 deck) 1 7 5 f58028 4 3488 8942 = true := by decide +kernel
theorem part58032 : scan (.fork 59 deck) 1 7 5 f58032 4 7488 8946 = true := by decide +kernel
theorem part58039 : scan (.fork 59 deck) 1 7 5 f58039 4 14488 8953 = true := by decide +kernel
theorem part58040 : scan (.fork 59 deck) 1 7 5 f58040 4 15488 8954 = true := by decide +kernel
theorem part58042 : scan (.fork 59 deck) 1 7 5 f58042 4 17488 8956 = true := by decide +kernel
theorem part58044 : scan (.fork 59 deck) 1 7 5 f58044 4 19488 8958 = true := by decide +kernel
theorem part3054 : scan (.fork 59 deck) 1 7 6 f3054 3 1488 894 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58028
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58032
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58039
  · apply takeCell
    · decide +kernel
    · exact part58040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58044

theorem part58046 : scan (.fork 59 deck) 1 7 5 f58046 4 2588 8951 = true := by decide +kernel
theorem part58048 : scan (.fork 59 deck) 1 7 5 f58048 4 4588 8953 = true := by decide +kernel
theorem part58050 : scan (.fork 59 deck) 1 7 5 f58050 4 6588 8955 = true := by decide +kernel
theorem part58053 : scan (.fork 59 deck) 1 7 5 f58053 4 9588 8958 = true := by decide +kernel
theorem part58054 : scan (.fork 59 deck) 1 7 5 f58054 4 10588 8959 = true := by decide +kernel
theorem part58056 : scan (.fork 59 deck) 1 7 5 f58056 4 12588 8961 = true := by decide +kernel
theorem part58058 : scan (.fork 59 deck) 1 7 5 f58058 4 14588 8963 = true := by decide +kernel
theorem part58059 : scan (.fork 59 deck) 1 7 5 f58059 4 15588 8964 = true := by decide +kernel
theorem part3055 : scan (.fork 59 deck) 1 7 6 f3055 3 1588 895 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58046
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58048
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58050
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58053
  · apply takeCell
    · decide +kernel
    · exact part58054
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58058
  · apply takeCell
    · decide +kernel
    · exact part58059
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58079 : scan (.fork 59 deck) 1 7 5 f58079 4 16688 8975 = true := by decide +kernel
theorem part1103520 : scan (.fork 59 deck) 1 7 4 f1103520 5 17688 89760 = true := by decide +kernel
theorem part1103522 : scan (.fork 59 deck) 1 7 4 f1103522 5 37688 89762 = true := by decide +kernel
theorem part1103524 : scan (.fork 59 deck) 1 7 4 f1103524 5 57688 89764 = true := by decide +kernel
theorem part1103526 : scan (.fork 59 deck) 1 7 4 f1103526 5 77688 89766 = true := by decide +kernel
theorem part1103528 : scan (.fork 59 deck) 1 7 4 f1103528 5 97688 89768 = true := by decide +kernel
theorem part1103532 : scan (.fork 59 deck) 1 7 4 f1103532 5 137688 89772 = true := by decide +kernel
theorem part1103537 : scan (.fork 59 deck) 1 7 4 f1103537 5 187688 89777 = true := by decide +kernel
theorem part58080 : scan (.fork 59 deck) 1 7 5 f58080 4 17688 8976 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1103520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1103522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1103524
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1103526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1103528
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1103532
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1103537
  · decide +kernel

theorem part58081 : scan (.fork 59 deck) 1 7 5 f58081 4 18688 8977 = true := by decide +kernel
theorem part58082 : scan (.fork 59 deck) 1 7 5 f58082 4 19688 8978 = true := by decide +kernel
theorem part3056 : scan (.fork 59 deck) 1 7 6 f3056 3 1688 896 = true := by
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
    · exact part58079
  · apply takeCell
    · decide +kernel
    · exact part58080
  · apply takeCell
    · decide +kernel
    · exact part58081
  · apply takeCell
    · decide +kernel
    · exact part58082

theorem part58087 : scan (.fork 59 deck) 1 7 5 f58087 4 5788 8974 = true := by decide +kernel
theorem part58088 : scan (.fork 59 deck) 1 7 5 f58088 4 6788 8975 = true := by decide +kernel
theorem part58090 : scan (.fork 59 deck) 1 7 5 f58090 4 8788 8977 = true := by decide +kernel
theorem part58092 : scan (.fork 59 deck) 1 7 5 f58092 4 10788 8979 = true := by decide +kernel
theorem part58093 : scan (.fork 59 deck) 1 7 5 f58093 4 11788 8980 = true := by decide +kernel
theorem part58094 : scan (.fork 59 deck) 1 7 5 f58094 4 12788 8981 = true := by decide +kernel
theorem part58095 : scan (.fork 59 deck) 1 7 5 f58095 4 13788 8982 = true := by decide +kernel
theorem part58096 : scan (.fork 59 deck) 1 7 5 f58096 4 14788 8983 = true := by decide +kernel
theorem part58097 : scan (.fork 59 deck) 1 7 5 f58097 4 15788 8984 = true := by decide +kernel
theorem part58098 : scan (.fork 59 deck) 1 7 5 f58098 4 16788 8985 = true := by decide +kernel
theorem part58099 : scan (.fork 59 deck) 1 7 5 f58099 4 17788 8986 = true := by decide +kernel
theorem part58100 : scan (.fork 59 deck) 1 7 5 f58100 4 18788 8987 = true := by decide +kernel
theorem part3057 : scan (.fork 59 deck) 1 7 6 f3057 3 1788 897 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58087
  · apply takeCell
    · decide +kernel
    · exact part58088
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58090
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58092
  · apply takeCell
    · decide +kernel
    · exact part58093
  · apply takeCell
    · decide +kernel
    · exact part58094
  · apply takeCell
    · decide +kernel
    · exact part58095
  · apply takeCell
    · decide +kernel
    · exact part58096
  · apply takeCell
    · decide +kernel
    · exact part58097
  · apply takeCell
    · decide +kernel
    · exact part58098
  · apply takeCell
    · decide +kernel
    · exact part58099
  · apply takeCell
    · decide +kernel
    · exact part58100
  · decide +kernel

theorem part58102 : scan (.fork 59 deck) 1 7 5 f58102 4 1888 8980 = true := by decide +kernel
theorem part58103 : scan (.fork 59 deck) 1 7 5 f58103 4 2888 8981 = true := by decide +kernel
theorem part58104 : scan (.fork 59 deck) 1 7 5 f58104 4 3888 8982 = true := by decide +kernel
theorem part58105 : scan (.fork 59 deck) 1 7 5 f58105 4 4888 8983 = true := by decide +kernel
theorem part58112 : scan (.fork 59 deck) 1 7 5 f58112 4 11888 8990 = true := by decide +kernel
theorem part58113 : scan (.fork 59 deck) 1 7 5 f58113 4 12888 8991 = true := by decide +kernel
theorem part58114 : scan (.fork 59 deck) 1 7 5 f58114 4 13888 8992 = true := by decide +kernel
theorem part58119 : scan (.fork 59 deck) 1 7 5 f58119 4 18888 8997 = true := by decide +kernel
theorem part1104280 : scan (.fork 59 deck) 1 7 4 f1104280 5 19888 89980 = true := by decide +kernel
theorem part1104282 : scan (.fork 59 deck) 1 7 4 f1104282 5 39888 89982 = true := by decide +kernel
theorem part1104284 : scan (.fork 59 deck) 1 7 4 f1104284 5 59888 89984 = true := by decide +kernel
theorem part1104286 : scan (.fork 59 deck) 1 7 4 f1104286 5 79888 89986 = true := by decide +kernel
theorem part1104288 : scan (.fork 59 deck) 1 7 4 f1104288 5 99888 89988 = true := by decide +kernel
theorem part1104290 : scan (.fork 59 deck) 1 7 4 f1104290 5 119888 89990 = true := by decide +kernel
theorem part1104298 : scan (.fork 59 deck) 1 7 4 f1104298 5 199888 89998 = true := by decide +kernel
theorem part58120 : scan (.fork 59 deck) 1 7 5 f58120 4 19888 8998 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1104280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104284
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104286
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104288
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104298

theorem part3058 : scan (.fork 59 deck) 1 7 6 f3058 3 1888 898 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58102
  · apply takeCell
    · decide +kernel
    · exact part58103
  · apply takeCell
    · decide +kernel
    · exact part58104
  · apply takeCell
    · decide +kernel
    · exact part58105
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58112
  · apply takeCell
    · decide +kernel
    · exact part58113
  · apply takeCell
    · decide +kernel
    · exact part58114
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58119
  · apply takeCell
    · decide +kernel
    · exact part58120

theorem part160 : scan (.fork 59 deck) 1 7 7 f160 2 88 88 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3040
  · apply takeCell
    · decide +kernel
    · exact part3041
  · apply takeCell
    · decide +kernel
    · exact part3042
  · apply takeCell
    · decide +kernel
    · exact part3043
  · apply takeCell
    · decide +kernel
    · exact part3044
  · apply takeCell
    · decide +kernel
    · exact part3045
  · apply takeCell
    · decide +kernel
    · exact part3046
  · apply takeCell
    · decide +kernel
    · exact part3047
  · apply takeCell
    · decide +kernel
    · exact part3048
  · apply takeCell
    · decide +kernel
    · exact part3049
  · apply takeCell
    · decide +kernel
    · exact part3050
  · apply takeCell
    · decide +kernel
    · exact part3051
  · apply takeCell
    · decide +kernel
    · exact part3052
  · apply takeCell
    · decide +kernel
    · exact part3053
  · apply takeCell
    · decide +kernel
    · exact part3054
  · apply takeCell
    · decide +kernel
    · exact part3055
  · apply takeCell
    · decide +kernel
    · exact part3056
  · apply takeCell
    · decide +kernel
    · exact part3057
  · apply takeCell
    · decide +kernel
    · exact part3058

theorem part58122 : scan (.fork 59 deck) 1 7 5 f58122 4 1098 8901 = true := by decide +kernel
theorem part58123 : scan (.fork 59 deck) 1 7 5 f58123 4 2098 8902 = true := by decide +kernel
theorem part58124 : scan (.fork 59 deck) 1 7 5 f58124 4 3098 8903 = true := by decide +kernel
theorem part58125 : scan (.fork 59 deck) 1 7 5 f58125 4 4098 8904 = true := by decide +kernel
theorem part58126 : scan (.fork 59 deck) 1 7 5 f58126 4 5098 8905 = true := by decide +kernel
theorem part58127 : scan (.fork 59 deck) 1 7 5 f58127 4 6098 8906 = true := by decide +kernel
theorem part1104432 : scan (.fork 59 deck) 1 7 4 f1104432 5 7098 89070 = true := by decide +kernel
theorem part1104439 : scan (.fork 59 deck) 1 7 4 f1104439 5 77098 89077 = true := by decide +kernel
theorem part1104442 : scan (.fork 59 deck) 1 7 4 f1104442 5 107098 89080 = true := by decide +kernel
theorem part1104444 : scan (.fork 59 deck) 1 7 4 f1104444 5 127098 89082 = true := by decide +kernel
theorem part1104448 : scan (.fork 59 deck) 1 7 4 f1104448 5 167098 89086 = true := by decide +kernel
theorem part1104450 : scan (.fork 59 deck) 1 7 4 f1104450 5 187098 89088 = true := by decide +kernel
theorem part58128 : scan (.fork 59 deck) 1 7 5 f58128 4 7098 8907 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1104432
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104439
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104442
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104444
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104448
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1104450

theorem part58129 : scan (.fork 59 deck) 1 7 5 f58129 4 8098 8908 = true := by decide +kernel
theorem part58130 : scan (.fork 59 deck) 1 7 5 f58130 4 9098 8909 = true := by decide +kernel
theorem part58133 : scan (.fork 59 deck) 1 7 5 f58133 4 12098 8912 = true := by decide +kernel
theorem part58134 : scan (.fork 59 deck) 1 7 5 f58134 4 13098 8913 = true := by decide +kernel
theorem part58135 : scan (.fork 59 deck) 1 7 5 f58135 4 14098 8914 = true := by decide +kernel
theorem part58136 : scan (.fork 59 deck) 1 7 5 f58136 4 15098 8915 = true := by decide +kernel
theorem part58137 : scan (.fork 59 deck) 1 7 5 f58137 4 16098 8916 = true := by decide +kernel
theorem part58138 : scan (.fork 59 deck) 1 7 5 f58138 4 17098 8917 = true := by decide +kernel
theorem part58139 : scan (.fork 59 deck) 1 7 5 f58139 4 18098 8918 = true := by decide +kernel
theorem part3059 : scan (.fork 59 deck) 1 7 6 f3059 3 98 890 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58122
  · apply takeCell
    · decide +kernel
    · exact part58123
  · apply takeCell
    · decide +kernel
    · exact part58124
  · apply takeCell
    · decide +kernel
    · exact part58125
  · apply takeCell
    · decide +kernel
    · exact part58126
  · apply takeCell
    · decide +kernel
    · exact part58127
  · apply takeCell
    · decide +kernel
    · exact part58128
  · apply takeCell
    · decide +kernel
    · exact part58129
  · apply takeCell
    · decide +kernel
    · exact part58130
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58133
  · apply takeCell
    · decide +kernel
    · exact part58134
  · apply takeCell
    · decide +kernel
    · exact part58135
  · apply takeCell
    · decide +kernel
    · exact part58136
  · apply takeCell
    · decide +kernel
    · exact part58137
  · apply takeCell
    · decide +kernel
    · exact part58138
  · apply takeCell
    · decide +kernel
    · exact part58139

theorem part58140 : scan (.fork 59 deck) 1 7 5 f58140 4 198 8910 = true := by decide +kernel
theorem part58141 : scan (.fork 59 deck) 1 7 5 f58141 4 1198 8911 = true := by decide +kernel
theorem part58142 : scan (.fork 59 deck) 1 7 5 f58142 4 2198 8912 = true := by decide +kernel
theorem part58143 : scan (.fork 59 deck) 1 7 5 f58143 4 3198 8913 = true := by decide +kernel
theorem part58145 : scan (.fork 59 deck) 1 7 5 f58145 4 5198 8915 = true := by decide +kernel
theorem part58146 : scan (.fork 59 deck) 1 7 5 f58146 4 6198 8916 = true := by decide +kernel
theorem part58147 : scan (.fork 59 deck) 1 7 5 f58147 4 7198 8917 = true := by decide +kernel
theorem part58148 : scan (.fork 59 deck) 1 7 5 f58148 4 8198 8918 = true := by decide +kernel
theorem part58149 : scan (.fork 59 deck) 1 7 5 f58149 4 9198 8919 = true := by decide +kernel
theorem part58150 : scan (.fork 59 deck) 1 7 5 f58150 4 10198 8920 = true := by decide +kernel
theorem part58154 : scan (.fork 59 deck) 1 7 5 f58154 4 14198 8924 = true := by decide +kernel
theorem part58157 : scan (.fork 59 deck) 1 7 5 f58157 4 17198 8927 = true := by decide +kernel
theorem part58158 : scan (.fork 59 deck) 1 7 5 f58158 4 18198 8928 = true := by decide +kernel
theorem part3060 : scan (.fork 59 deck) 1 7 6 f3060 3 198 891 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58140
  · apply takeCell
    · decide +kernel
    · exact part58141
  · apply takeCell
    · decide +kernel
    · exact part58142
  · apply takeCell
    · decide +kernel
    · exact part58143
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58145
  · apply takeCell
    · decide +kernel
    · exact part58146
  · apply takeCell
    · decide +kernel
    · exact part58147
  · apply takeCell
    · decide +kernel
    · exact part58148
  · apply takeCell
    · decide +kernel
    · exact part58149
  · apply takeCell
    · decide +kernel
    · exact part58150
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58154
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58157
  · apply takeCell
    · decide +kernel
    · exact part58158

theorem part58159 : scan (.fork 59 deck) 1 7 5 f58159 4 298 8920 = true := by decide +kernel
theorem part58160 : scan (.fork 59 deck) 1 7 5 f58160 4 1298 8921 = true := by decide +kernel
theorem part58161 : scan (.fork 59 deck) 1 7 5 f58161 4 2298 8922 = true := by decide +kernel
theorem part58162 : scan (.fork 59 deck) 1 7 5 f58162 4 3298 8923 = true := by decide +kernel
theorem part58163 : scan (.fork 59 deck) 1 7 5 f58163 4 4298 8924 = true := by decide +kernel
theorem part58164 : scan (.fork 59 deck) 1 7 5 f58164 4 5298 8925 = true := by decide +kernel
theorem part58165 : scan (.fork 59 deck) 1 7 5 f58165 4 6298 8926 = true := by decide +kernel
theorem part58166 : scan (.fork 59 deck) 1 7 5 f58166 4 7298 8927 = true := by decide +kernel
theorem part58168 : scan (.fork 59 deck) 1 7 5 f58168 4 9298 8929 = true := by decide +kernel
theorem part58169 : scan (.fork 59 deck) 1 7 5 f58169 4 10298 8930 = true := by decide +kernel
theorem part58170 : scan (.fork 59 deck) 1 7 5 f58170 4 11298 8931 = true := by decide +kernel
theorem part3061 : scan (.fork 59 deck) 1 7 6 f3061 3 298 892 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58159
  · apply takeCell
    · decide +kernel
    · exact part58160
  · apply takeCell
    · decide +kernel
    · exact part58161
  · apply takeCell
    · decide +kernel
    · exact part58162
  · apply takeCell
    · decide +kernel
    · exact part58163
  · apply takeCell
    · decide +kernel
    · exact part58164
  · apply takeCell
    · decide +kernel
    · exact part58165
  · apply takeCell
    · decide +kernel
    · exact part58166
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58168
  · apply takeCell
    · decide +kernel
    · exact part58169
  · apply takeCell
    · decide +kernel
    · exact part58170
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58180 : scan (.fork 59 deck) 1 7 5 f58180 4 2398 8932 = true := by decide +kernel
theorem part58181 : scan (.fork 59 deck) 1 7 5 f58181 4 3398 8933 = true := by decide +kernel
theorem part58182 : scan (.fork 59 deck) 1 7 5 f58182 4 4398 8934 = true := by decide +kernel
theorem part58183 : scan (.fork 59 deck) 1 7 5 f58183 4 5398 8935 = true := by decide +kernel
theorem part58184 : scan (.fork 59 deck) 1 7 5 f58184 4 6398 8936 = true := by decide +kernel
theorem part58185 : scan (.fork 59 deck) 1 7 5 f58185 4 7398 8937 = true := by decide +kernel
theorem part58186 : scan (.fork 59 deck) 1 7 5 f58186 4 8398 8938 = true := by decide +kernel
theorem part58187 : scan (.fork 59 deck) 1 7 5 f58187 4 9398 8939 = true := by decide +kernel
theorem part58189 : scan (.fork 59 deck) 1 7 5 f58189 4 11398 8941 = true := by decide +kernel
theorem part58190 : scan (.fork 59 deck) 1 7 5 f58190 4 12398 8942 = true := by decide +kernel
theorem part3062 : scan (.fork 59 deck) 1 7 6 f3062 3 398 893 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58180
  · apply takeCell
    · decide +kernel
    · exact part58181
  · apply takeCell
    · decide +kernel
    · exact part58182
  · apply takeCell
    · decide +kernel
    · exact part58183
  · apply takeCell
    · decide +kernel
    · exact part58184
  · apply takeCell
    · decide +kernel
    · exact part58185
  · apply takeCell
    · decide +kernel
    · exact part58186
  · apply takeCell
    · decide +kernel
    · exact part58187
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58189
  · apply takeCell
    · decide +kernel
    · exact part58190
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58201 : scan (.fork 59 deck) 1 7 5 f58201 4 4498 8944 = true := by decide +kernel
theorem part58202 : scan (.fork 59 deck) 1 7 5 f58202 4 5498 8945 = true := by decide +kernel
theorem part58203 : scan (.fork 59 deck) 1 7 5 f58203 4 6498 8946 = true := by decide +kernel
theorem part58204 : scan (.fork 59 deck) 1 7 5 f58204 4 7498 8947 = true := by decide +kernel
theorem part58205 : scan (.fork 59 deck) 1 7 5 f58205 4 8498 8948 = true := by decide +kernel
theorem part58206 : scan (.fork 59 deck) 1 7 5 f58206 4 9498 8949 = true := by decide +kernel
theorem part3063 : scan (.fork 59 deck) 1 7 6 f3063 3 498 894 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58201
  · apply takeCell
    · decide +kernel
    · exact part58202
  · apply takeCell
    · decide +kernel
    · exact part58203
  · apply takeCell
    · decide +kernel
    · exact part58204
  · apply takeCell
    · decide +kernel
    · exact part58205
  · apply takeCell
    · decide +kernel
    · exact part58206
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58219 : scan (.fork 59 deck) 1 7 5 f58219 4 3598 8953 = true := by decide +kernel
theorem part58220 : scan (.fork 59 deck) 1 7 5 f58220 4 4598 8954 = true := by decide +kernel
theorem part58221 : scan (.fork 59 deck) 1 7 5 f58221 4 5598 8955 = true := by decide +kernel
theorem part58222 : scan (.fork 59 deck) 1 7 5 f58222 4 6598 8956 = true := by decide +kernel
theorem part58223 : scan (.fork 59 deck) 1 7 5 f58223 4 7598 8957 = true := by decide +kernel
theorem part58224 : scan (.fork 59 deck) 1 7 5 f58224 4 8598 8958 = true := by decide +kernel
theorem part58225 : scan (.fork 59 deck) 1 7 5 f58225 4 9598 8959 = true := by decide +kernel
theorem part58229 : scan (.fork 59 deck) 1 7 5 f58229 4 13598 8963 = true := by decide +kernel
theorem part58230 : scan (.fork 59 deck) 1 7 5 f58230 4 14598 8964 = true := by decide +kernel
theorem part3064 : scan (.fork 59 deck) 1 7 6 f3064 3 598 895 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58219
  · apply takeCell
    · decide +kernel
    · exact part58220
  · apply takeCell
    · decide +kernel
    · exact part58221
  · apply takeCell
    · decide +kernel
    · exact part58222
  · apply takeCell
    · decide +kernel
    · exact part58223
  · apply takeCell
    · decide +kernel
    · exact part58224
  · apply takeCell
    · decide +kernel
    · exact part58225
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58229
  · apply takeCell
    · decide +kernel
    · exact part58230
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58237 : scan (.fork 59 deck) 1 7 5 f58237 4 2698 8962 = true := by decide +kernel
theorem part58238 : scan (.fork 59 deck) 1 7 5 f58238 4 3698 8963 = true := by decide +kernel
theorem part58240 : scan (.fork 59 deck) 1 7 5 f58240 4 5698 8965 = true := by decide +kernel
theorem part58241 : scan (.fork 59 deck) 1 7 5 f58241 4 6698 8966 = true := by decide +kernel
theorem part58242 : scan (.fork 59 deck) 1 7 5 f58242 4 7698 8967 = true := by decide +kernel
theorem part58243 : scan (.fork 59 deck) 1 7 5 f58243 4 8698 8968 = true := by decide +kernel
theorem part58244 : scan (.fork 59 deck) 1 7 5 f58244 4 9698 8969 = true := by decide +kernel
theorem part58245 : scan (.fork 59 deck) 1 7 5 f58245 4 10698 8970 = true := by decide +kernel
theorem part58246 : scan (.fork 59 deck) 1 7 5 f58246 4 11698 8971 = true := by decide +kernel
theorem part58247 : scan (.fork 59 deck) 1 7 5 f58247 4 12698 8972 = true := by decide +kernel
theorem part58248 : scan (.fork 59 deck) 1 7 5 f58248 4 13698 8973 = true := by decide +kernel
theorem part58249 : scan (.fork 59 deck) 1 7 5 f58249 4 14698 8974 = true := by decide +kernel
theorem part58250 : scan (.fork 59 deck) 1 7 5 f58250 4 15698 8975 = true := by decide +kernel
theorem part58251 : scan (.fork 59 deck) 1 7 5 f58251 4 16698 8976 = true := by decide +kernel
theorem part3065 : scan (.fork 59 deck) 1 7 6 f3065 3 698 896 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58237
  · apply takeCell
    · decide +kernel
    · exact part58238
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58240
  · apply takeCell
    · decide +kernel
    · exact part58241
  · apply takeCell
    · decide +kernel
    · exact part58242
  · apply takeCell
    · decide +kernel
    · exact part58243
  · apply takeCell
    · decide +kernel
    · exact part58244
  · apply takeCell
    · decide +kernel
    · exact part58245
  · apply takeCell
    · decide +kernel
    · exact part58246
  · apply takeCell
    · decide +kernel
    · exact part58247
  · apply takeCell
    · decide +kernel
    · exact part58248
  · apply takeCell
    · decide +kernel
    · exact part58249
  · apply takeCell
    · decide +kernel
    · exact part58250
  · apply takeCell
    · decide +kernel
    · exact part58251
  · decide +kernel
  · decide +kernel

theorem part58254 : scan (.fork 59 deck) 1 7 5 f58254 4 798 8970 = true := by decide +kernel
theorem part58256 : scan (.fork 59 deck) 1 7 5 f58256 4 2798 8972 = true := by decide +kernel
theorem part58257 : scan (.fork 59 deck) 1 7 5 f58257 4 3798 8973 = true := by decide +kernel
theorem part58258 : scan (.fork 59 deck) 1 7 5 f58258 4 4798 8974 = true := by decide +kernel
theorem part58259 : scan (.fork 59 deck) 1 7 5 f58259 4 5798 8975 = true := by decide +kernel
theorem part58260 : scan (.fork 59 deck) 1 7 5 f58260 4 6798 8976 = true := by decide +kernel
theorem part58261 : scan (.fork 59 deck) 1 7 5 f58261 4 7798 8977 = true := by decide +kernel
theorem part58262 : scan (.fork 59 deck) 1 7 5 f58262 4 8798 8978 = true := by decide +kernel
theorem part58265 : scan (.fork 59 deck) 1 7 5 f58265 4 11798 8981 = true := by decide +kernel
theorem part58268 : scan (.fork 59 deck) 1 7 5 f58268 4 14798 8984 = true := by decide +kernel
theorem part58269 : scan (.fork 59 deck) 1 7 5 f58269 4 15798 8985 = true := by decide +kernel
theorem part58270 : scan (.fork 59 deck) 1 7 5 f58270 4 16798 8986 = true := by decide +kernel
theorem part3066 : scan (.fork 59 deck) 1 7 6 f3066 3 798 897 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58254
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58256
  · apply takeCell
    · decide +kernel
    · exact part58257
  · apply takeCell
    · decide +kernel
    · exact part58258
  · apply takeCell
    · decide +kernel
    · exact part58259
  · apply takeCell
    · decide +kernel
    · exact part58260
  · apply takeCell
    · decide +kernel
    · exact part58261
  · apply takeCell
    · decide +kernel
    · exact part58262
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58265
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58268
  · apply takeCell
    · decide +kernel
    · exact part58269
  · apply takeCell
    · decide +kernel
    · exact part58270
  · decide +kernel
  · decide +kernel

theorem part58278 : scan (.fork 59 deck) 1 7 5 f58278 4 5898 8985 = true := by decide +kernel
theorem part58279 : scan (.fork 59 deck) 1 7 5 f58279 4 6898 8986 = true := by decide +kernel
theorem part58280 : scan (.fork 59 deck) 1 7 5 f58280 4 7898 8987 = true := by decide +kernel
theorem part58281 : scan (.fork 59 deck) 1 7 5 f58281 4 8898 8988 = true := by decide +kernel
theorem part58282 : scan (.fork 59 deck) 1 7 5 f58282 4 9898 8989 = true := by decide +kernel
theorem part58283 : scan (.fork 59 deck) 1 7 5 f58283 4 10898 8990 = true := by decide +kernel
theorem part58287 : scan (.fork 59 deck) 1 7 5 f58287 4 14898 8994 = true := by decide +kernel
theorem part58290 : scan (.fork 59 deck) 1 7 5 f58290 4 17898 8997 = true := by decide +kernel
theorem part3067 : scan (.fork 59 deck) 1 7 6 f3067 3 898 898 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58278
  · apply takeCell
    · decide +kernel
    · exact part58279
  · apply takeCell
    · decide +kernel
    · exact part58280
  · apply takeCell
    · decide +kernel
    · exact part58281
  · apply takeCell
    · decide +kernel
    · exact part58282
  · apply takeCell
    · decide +kernel
    · exact part58283
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58287
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58290
  · decide +kernel

theorem part58292 : scan (.fork 59 deck) 1 7 5 f58292 4 998 8990 = true := by decide +kernel
theorem part58297 : scan (.fork 59 deck) 1 7 5 f58297 4 5998 8995 = true := by decide +kernel
theorem part58298 : scan (.fork 59 deck) 1 7 5 f58298 4 6998 8996 = true := by decide +kernel
theorem part58299 : scan (.fork 59 deck) 1 7 5 f58299 4 7998 8997 = true := by decide +kernel
theorem part58300 : scan (.fork 59 deck) 1 7 5 f58300 4 8998 8998 = true := by decide +kernel
theorem part58301 : scan (.fork 59 deck) 1 7 5 f58301 4 9998 8999 = true := by decide +kernel
theorem part58306 : scan (.fork 59 deck) 1 7 5 f58306 4 14998 9004 = true := by decide +kernel
theorem part58307 : scan (.fork 59 deck) 1 7 5 f58307 4 15998 9005 = true := by decide +kernel
theorem part58308 : scan (.fork 59 deck) 1 7 5 f58308 4 16998 9006 = true := by decide +kernel
theorem part58309 : scan (.fork 59 deck) 1 7 5 f58309 4 17998 9007 = true := by decide +kernel
theorem part58310 : scan (.fork 59 deck) 1 7 5 f58310 4 18998 9008 = true := by decide +kernel
theorem part3068 : scan (.fork 59 deck) 1 7 6 f3068 3 998 899 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58292
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58297
  · apply takeCell
    · decide +kernel
    · exact part58298
  · apply takeCell
    · decide +kernel
    · exact part58299
  · apply takeCell
    · decide +kernel
    · exact part58300
  · apply takeCell
    · decide +kernel
    · exact part58301
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58306
  · apply takeCell
    · decide +kernel
    · exact part58307
  · apply takeCell
    · decide +kernel
    · exact part58308
  · apply takeCell
    · decide +kernel
    · exact part58309
  · apply takeCell
    · decide +kernel
    · exact part58310

theorem part3069 : scan (.fork 59 deck) 1 7 6 f3069 3 1098 900 = true := by decide +kernel
theorem part3070 : scan (.fork 59 deck) 1 7 6 f3070 3 1198 901 = true := by decide +kernel
theorem part58379 : scan (.fork 59 deck) 1 7 5 f58379 4 12398 9041 = true := by decide +kernel
theorem part58381 : scan (.fork 59 deck) 1 7 5 f58381 4 14398 9043 = true := by decide +kernel
theorem part58382 : scan (.fork 59 deck) 1 7 5 f58382 4 15398 9044 = true := by decide +kernel
theorem part58385 : scan (.fork 59 deck) 1 7 5 f58385 4 18398 9047 = true := by decide +kernel
theorem part58386 : scan (.fork 59 deck) 1 7 5 f58386 4 19398 9048 = true := by decide +kernel
theorem part3072 : scan (.fork 59 deck) 1 7 6 f3072 3 1398 903 = true := by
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
    · exact part58379
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58381
  · apply takeCell
    · decide +kernel
    · exact part58382
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58385
  · apply takeCell
    · decide +kernel
    · exact part58386

theorem part3073 : scan (.fork 59 deck) 1 7 6 f3073 3 1498 904 = true := by decide +kernel
theorem part58412 : scan (.fork 59 deck) 1 7 5 f58412 4 7598 9056 = true := by decide +kernel
theorem part58413 : scan (.fork 59 deck) 1 7 5 f58413 4 8598 9057 = true := by decide +kernel
theorem part58414 : scan (.fork 59 deck) 1 7 5 f58414 4 9598 9058 = true := by decide +kernel
theorem part58417 : scan (.fork 59 deck) 1 7 5 f58417 4 12598 9061 = true := by decide +kernel
theorem part58422 : scan (.fork 59 deck) 1 7 5 f58422 4 17598 9066 = true := by decide +kernel
theorem part3074 : scan (.fork 59 deck) 1 7 6 f3074 3 1598 905 = true := by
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
    · exact part58412
  · apply takeCell
    · decide +kernel
    · exact part58413
  · apply takeCell
    · decide +kernel
    · exact part58414
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58417
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58422
  · decide +kernel
  · decide +kernel

theorem part3075 : scan (.fork 59 deck) 1 7 6 f3075 3 1698 906 = true := by decide +kernel
theorem part3076 : scan (.fork 59 deck) 1 7 6 f3076 3 1798 907 = true := by decide +kernel
theorem part161 : scan (.fork 59 deck) 1 7 7 f161 2 98 89 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3059
  · apply takeCell
    · decide +kernel
    · exact part3060
  · apply takeCell
    · decide +kernel
    · exact part3061
  · apply takeCell
    · decide +kernel
    · exact part3062
  · apply takeCell
    · decide +kernel
    · exact part3063
  · apply takeCell
    · decide +kernel
    · exact part3064
  · apply takeCell
    · decide +kernel
    · exact part3065
  · apply takeCell
    · decide +kernel
    · exact part3066
  · apply takeCell
    · decide +kernel
    · exact part3067
  · apply takeCell
    · decide +kernel
    · exact part3068
  · apply takeCell
    · decide +kernel
    · exact part3069
  · apply takeCell
    · decide +kernel
    · exact part3070
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3072
  · apply takeCell
    · decide +kernel
    · exact part3073
  · apply takeCell
    · decide +kernel
    · exact part3074
  · apply takeCell
    · decide +kernel
    · exact part3075
  · apply takeCell
    · decide +kernel
    · exact part3076
  · decide +kernel

theorem part3078 : scan (.fork 59 deck) 1 7 6 f3078 3 108 900 = true := by decide +kernel
theorem part3079 : scan (.fork 59 deck) 1 7 6 f3079 3 208 901 = true := by decide +kernel
theorem part58520 : scan (.fork 59 deck) 1 7 5 f58520 4 308 9020 = true := by decide +kernel
theorem part58522 : scan (.fork 59 deck) 1 7 5 f58522 4 2308 9022 = true := by decide +kernel
theorem part58524 : scan (.fork 59 deck) 1 7 5 f58524 4 4308 9024 = true := by decide +kernel
theorem part58525 : scan (.fork 59 deck) 1 7 5 f58525 4 5308 9025 = true := by decide +kernel
theorem part58526 : scan (.fork 59 deck) 1 7 5 f58526 4 6308 9026 = true := by decide +kernel
theorem part58530 : scan (.fork 59 deck) 1 7 5 f58530 4 10308 9030 = true := by decide +kernel
theorem part58531 : scan (.fork 59 deck) 1 7 5 f58531 4 11308 9031 = true := by decide +kernel
theorem part58532 : scan (.fork 59 deck) 1 7 5 f58532 4 12308 9032 = true := by decide +kernel
theorem part58534 : scan (.fork 59 deck) 1 7 5 f58534 4 14308 9034 = true := by decide +kernel
theorem part58535 : scan (.fork 59 deck) 1 7 5 f58535 4 15308 9035 = true := by decide +kernel
theorem part3080 : scan (.fork 59 deck) 1 7 6 f3080 3 308 902 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58524
  · apply takeCell
    · decide +kernel
    · exact part58525
  · apply takeCell
    · decide +kernel
    · exact part58526
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58530
  · apply takeCell
    · decide +kernel
    · exact part58531
  · apply takeCell
    · decide +kernel
    · exact part58532
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58534
  · apply takeCell
    · decide +kernel
    · exact part58535
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58539 : scan (.fork 59 deck) 1 7 5 f58539 4 408 9030 = true := by decide +kernel
theorem part58540 : scan (.fork 59 deck) 1 7 5 f58540 4 1408 9031 = true := by decide +kernel
theorem part58545 : scan (.fork 59 deck) 1 7 5 f58545 4 6408 9036 = true := by decide +kernel
theorem part58547 : scan (.fork 59 deck) 1 7 5 f58547 4 8408 9038 = true := by decide +kernel
theorem part58548 : scan (.fork 59 deck) 1 7 5 f58548 4 9408 9039 = true := by decide +kernel
theorem part58549 : scan (.fork 59 deck) 1 7 5 f58549 4 10408 9040 = true := by decide +kernel
theorem part3081 : scan (.fork 59 deck) 1 7 6 f3081 3 408 903 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58539
  · apply takeCell
    · decide +kernel
    · exact part58540
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58545
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58547
  · apply takeCell
    · decide +kernel
    · exact part58548
  · apply takeCell
    · decide +kernel
    · exact part58549
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58560 : scan (.fork 59 deck) 1 7 5 f58560 4 2508 9042 = true := by decide +kernel
theorem part58561 : scan (.fork 59 deck) 1 7 5 f58561 4 3508 9043 = true := by decide +kernel
theorem part58562 : scan (.fork 59 deck) 1 7 5 f58562 4 4508 9044 = true := by decide +kernel
theorem part58564 : scan (.fork 59 deck) 1 7 5 f58564 4 6508 9046 = true := by decide +kernel
theorem part58566 : scan (.fork 59 deck) 1 7 5 f58566 4 8508 9048 = true := by decide +kernel
theorem part58567 : scan (.fork 59 deck) 1 7 5 f58567 4 9508 9049 = true := by decide +kernel
theorem part1112800 : scan (.fork 59 deck) 1 7 4 f1112800 5 90508 90508 = true := by decide +kernel
theorem part1112802 : scan (.fork 59 deck) 1 7 4 f1112802 5 110508 90510 = true := by decide +kernel
theorem part1112803 : scan (.fork 59 deck) 1 7 4 f1112803 5 120508 90511 = true := by decide +kernel
theorem part1112804 : scan (.fork 59 deck) 1 7 4 f1112804 5 130508 90512 = true := by decide +kernel
theorem part1112807 : scan (.fork 59 deck) 1 7 4 f1112807 5 160508 90515 = true := by decide +kernel
theorem part1112808 : scan (.fork 59 deck) 1 7 4 f1112808 5 170508 90516 = true := by decide +kernel
theorem part58568 : scan (.fork 59 deck) 1 7 5 f58568 4 10508 9050 = true := by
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
    · exact part1112800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1112802
  · apply takeCell
    · decide +kernel
    · exact part1112803
  · apply takeCell
    · decide +kernel
    · exact part1112804
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1112807
  · apply takeCell
    · decide +kernel
    · exact part1112808
  · decide +kernel
  · decide +kernel

theorem part58569 : scan (.fork 59 deck) 1 7 5 f58569 4 11508 9051 = true := by decide +kernel
theorem part58570 : scan (.fork 59 deck) 1 7 5 f58570 4 12508 9052 = true := by decide +kernel
theorem part58572 : scan (.fork 59 deck) 1 7 5 f58572 4 14508 9054 = true := by decide +kernel
theorem part58573 : scan (.fork 59 deck) 1 7 5 f58573 4 15508 9055 = true := by decide +kernel
theorem part58574 : scan (.fork 59 deck) 1 7 5 f58574 4 16508 9056 = true := by decide +kernel
theorem part58576 : scan (.fork 59 deck) 1 7 5 f58576 4 18508 9058 = true := by decide +kernel
theorem part3082 : scan (.fork 59 deck) 1 7 6 f3082 3 508 904 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58560
  · apply takeCell
    · decide +kernel
    · exact part58561
  · apply takeCell
    · decide +kernel
    · exact part58562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58564
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58566
  · apply takeCell
    · decide +kernel
    · exact part58567
  · apply takeCell
    · decide +kernel
    · exact part58568
  · apply takeCell
    · decide +kernel
    · exact part58569
  · apply takeCell
    · decide +kernel
    · exact part58570
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58572
  · apply takeCell
    · decide +kernel
    · exact part58573
  · apply takeCell
    · decide +kernel
    · exact part58574
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58576

theorem part58578 : scan (.fork 59 deck) 1 7 5 f58578 4 1608 9051 = true := by decide +kernel
theorem part58581 : scan (.fork 59 deck) 1 7 5 f58581 4 4608 9054 = true := by decide +kernel
theorem part58582 : scan (.fork 59 deck) 1 7 5 f58582 4 5608 9055 = true := by decide +kernel
theorem part58583 : scan (.fork 59 deck) 1 7 5 f58583 4 6608 9056 = true := by decide +kernel
theorem part58585 : scan (.fork 59 deck) 1 7 5 f58585 4 8608 9058 = true := by decide +kernel
theorem part58587 : scan (.fork 59 deck) 1 7 5 f58587 4 10608 9060 = true := by decide +kernel
theorem part58588 : scan (.fork 59 deck) 1 7 5 f58588 4 11608 9061 = true := by decide +kernel
theorem part58589 : scan (.fork 59 deck) 1 7 5 f58589 4 12608 9062 = true := by decide +kernel
theorem part3083 : scan (.fork 59 deck) 1 7 6 f3083 3 608 905 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58578
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58581
  · apply takeCell
    · decide +kernel
    · exact part58582
  · apply takeCell
    · decide +kernel
    · exact part58583
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58585
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58587
  · apply takeCell
    · decide +kernel
    · exact part58588
  · apply takeCell
    · decide +kernel
    · exact part58589
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58596 : scan (.fork 59 deck) 1 7 5 f58596 4 708 9060 = true := by decide +kernel
theorem part58600 : scan (.fork 59 deck) 1 7 5 f58600 4 4708 9064 = true := by decide +kernel
theorem part58601 : scan (.fork 59 deck) 1 7 5 f58601 4 5708 9065 = true := by decide +kernel
theorem part58602 : scan (.fork 59 deck) 1 7 5 f58602 4 6708 9066 = true := by decide +kernel
theorem part58603 : scan (.fork 59 deck) 1 7 5 f58603 4 7708 9067 = true := by decide +kernel
theorem part58604 : scan (.fork 59 deck) 1 7 5 f58604 4 8708 9068 = true := by decide +kernel
theorem part58605 : scan (.fork 59 deck) 1 7 5 f58605 4 9708 9069 = true := by decide +kernel
theorem part58606 : scan (.fork 59 deck) 1 7 5 f58606 4 10708 9070 = true := by decide +kernel
theorem part58607 : scan (.fork 59 deck) 1 7 5 f58607 4 11708 9071 = true := by decide +kernel
theorem part58610 : scan (.fork 59 deck) 1 7 5 f58610 4 14708 9074 = true := by decide +kernel
theorem part58611 : scan (.fork 59 deck) 1 7 5 f58611 4 15708 9075 = true := by decide +kernel
theorem part58612 : scan (.fork 59 deck) 1 7 5 f58612 4 16708 9076 = true := by decide +kernel
theorem part3084 : scan (.fork 59 deck) 1 7 6 f3084 3 708 906 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58596
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58600
  · apply takeCell
    · decide +kernel
    · exact part58601
  · apply takeCell
    · decide +kernel
    · exact part58602
  · apply takeCell
    · decide +kernel
    · exact part58603
  · apply takeCell
    · decide +kernel
    · exact part58604
  · apply takeCell
    · decide +kernel
    · exact part58605
  · apply takeCell
    · decide +kernel
    · exact part58606
  · apply takeCell
    · decide +kernel
    · exact part58607
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58610
  · apply takeCell
    · decide +kernel
    · exact part58611
  · apply takeCell
    · decide +kernel
    · exact part58612
  · decide +kernel
  · decide +kernel

theorem part58615 : scan (.fork 59 deck) 1 7 5 f58615 4 808 9070 = true := by decide +kernel
theorem part58619 : scan (.fork 59 deck) 1 7 5 f58619 4 4808 9074 = true := by decide +kernel
theorem part58620 : scan (.fork 59 deck) 1 7 5 f58620 4 5808 9075 = true := by decide +kernel
theorem part58625 : scan (.fork 59 deck) 1 7 5 f58625 4 10808 9080 = true := by decide +kernel
theorem part58626 : scan (.fork 59 deck) 1 7 5 f58626 4 11808 9081 = true := by decide +kernel
theorem part58629 : scan (.fork 59 deck) 1 7 5 f58629 4 14808 9084 = true := by decide +kernel
theorem part58630 : scan (.fork 59 deck) 1 7 5 f58630 4 15808 9085 = true := by decide +kernel
theorem part3085 : scan (.fork 59 deck) 1 7 6 f3085 3 808 907 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58615
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58619
  · apply takeCell
    · decide +kernel
    · exact part58620
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58625
  · apply takeCell
    · decide +kernel
    · exact part58626
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58629
  · apply takeCell
    · decide +kernel
    · exact part58630
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58640 : scan (.fork 59 deck) 1 7 5 f58640 4 6908 9086 = true := by decide +kernel
theorem part58641 : scan (.fork 59 deck) 1 7 5 f58641 4 7908 9087 = true := by decide +kernel
theorem part58642 : scan (.fork 59 deck) 1 7 5 f58642 4 8908 9088 = true := by decide +kernel
theorem part58643 : scan (.fork 59 deck) 1 7 5 f58643 4 9908 9089 = true := by decide +kernel
theorem part58644 : scan (.fork 59 deck) 1 7 5 f58644 4 10908 9090 = true := by decide +kernel
theorem part58645 : scan (.fork 59 deck) 1 7 5 f58645 4 11908 9091 = true := by decide +kernel
theorem part58646 : scan (.fork 59 deck) 1 7 5 f58646 4 12908 9092 = true := by decide +kernel
theorem part58647 : scan (.fork 59 deck) 1 7 5 f58647 4 13908 9093 = true := by decide +kernel
theorem part58648 : scan (.fork 59 deck) 1 7 5 f58648 4 14908 9094 = true := by decide +kernel
theorem part58649 : scan (.fork 59 deck) 1 7 5 f58649 4 15908 9095 = true := by decide +kernel
theorem part58650 : scan (.fork 59 deck) 1 7 5 f58650 4 16908 9096 = true := by decide +kernel
theorem part58652 : scan (.fork 59 deck) 1 7 5 f58652 4 18908 9098 = true := by decide +kernel
theorem part3086 : scan (.fork 59 deck) 1 7 6 f3086 3 908 908 = true := by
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
    · exact part58640
  · apply takeCell
    · decide +kernel
    · exact part58641
  · apply takeCell
    · decide +kernel
    · exact part58642
  · apply takeCell
    · decide +kernel
    · exact part58643
  · apply takeCell
    · decide +kernel
    · exact part58644
  · apply takeCell
    · decide +kernel
    · exact part58645
  · apply takeCell
    · decide +kernel
    · exact part58646
  · apply takeCell
    · decide +kernel
    · exact part58647
  · apply takeCell
    · decide +kernel
    · exact part58648
  · apply takeCell
    · decide +kernel
    · exact part58649
  · apply takeCell
    · decide +kernel
    · exact part58650
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58652

theorem part58654 : scan (.fork 59 deck) 1 7 5 f58654 4 2008 9091 = true := by decide +kernel
theorem part58655 : scan (.fork 59 deck) 1 7 5 f58655 4 3008 9092 = true := by decide +kernel
theorem part58656 : scan (.fork 59 deck) 1 7 5 f58656 4 4008 9093 = true := by decide +kernel
theorem part58658 : scan (.fork 59 deck) 1 7 5 f58658 4 6008 9095 = true := by decide +kernel
theorem part58659 : scan (.fork 59 deck) 1 7 5 f58659 4 7008 9096 = true := by decide +kernel
theorem part58660 : scan (.fork 59 deck) 1 7 5 f58660 4 8008 9097 = true := by decide +kernel
theorem part58661 : scan (.fork 59 deck) 1 7 5 f58661 4 9008 9098 = true := by decide +kernel
theorem part58662 : scan (.fork 59 deck) 1 7 5 f58662 4 10008 9099 = true := by decide +kernel
theorem part58663 : scan (.fork 59 deck) 1 7 5 f58663 4 11008 9100 = true := by decide +kernel
theorem part58664 : scan (.fork 59 deck) 1 7 5 f58664 4 12008 9101 = true := by decide +kernel
theorem part58665 : scan (.fork 59 deck) 1 7 5 f58665 4 13008 9102 = true := by decide +kernel
theorem part58666 : scan (.fork 59 deck) 1 7 5 f58666 4 14008 9103 = true := by decide +kernel
theorem part58668 : scan (.fork 59 deck) 1 7 5 f58668 4 16008 9105 = true := by decide +kernel
theorem part58669 : scan (.fork 59 deck) 1 7 5 f58669 4 17008 9106 = true := by decide +kernel
theorem part3087 : scan (.fork 59 deck) 1 7 6 f3087 3 1008 909 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58654
  · apply takeCell
    · decide +kernel
    · exact part58655
  · apply takeCell
    · decide +kernel
    · exact part58656
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58658
  · apply takeCell
    · decide +kernel
    · exact part58659
  · apply takeCell
    · decide +kernel
    · exact part58660
  · apply takeCell
    · decide +kernel
    · exact part58661
  · apply takeCell
    · decide +kernel
    · exact part58662
  · apply takeCell
    · decide +kernel
    · exact part58663
  · apply takeCell
    · decide +kernel
    · exact part58664
  · apply takeCell
    · decide +kernel
    · exact part58665
  · apply takeCell
    · decide +kernel
    · exact part58666
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58668
  · apply takeCell
    · decide +kernel
    · exact part58669
  · decide +kernel
  · decide +kernel

theorem part58680 : scan (.fork 59 deck) 1 7 5 f58680 4 9108 9108 = true := by decide +kernel
theorem part58681 : scan (.fork 59 deck) 1 7 5 f58681 4 10108 9109 = true := by decide +kernel
theorem part58682 : scan (.fork 59 deck) 1 7 5 f58682 4 11108 9110 = true := by decide +kernel
theorem part58683 : scan (.fork 59 deck) 1 7 5 f58683 4 12108 9111 = true := by decide +kernel
theorem part58684 : scan (.fork 59 deck) 1 7 5 f58684 4 13108 9112 = true := by decide +kernel
theorem part58686 : scan (.fork 59 deck) 1 7 5 f58686 4 15108 9114 = true := by decide +kernel
theorem part58687 : scan (.fork 59 deck) 1 7 5 f58687 4 16108 9115 = true := by decide +kernel
theorem part58688 : scan (.fork 59 deck) 1 7 5 f58688 4 17108 9116 = true := by decide +kernel
theorem part58689 : scan (.fork 59 deck) 1 7 5 f58689 4 18108 9117 = true := by decide +kernel
theorem part58690 : scan (.fork 59 deck) 1 7 5 f58690 4 19108 9118 = true := by decide +kernel
theorem part3088 : scan (.fork 59 deck) 1 7 6 f3088 3 1108 910 = true := by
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
    · exact part58680
  · apply takeCell
    · decide +kernel
    · exact part58681
  · apply takeCell
    · decide +kernel
    · exact part58682
  · apply takeCell
    · decide +kernel
    · exact part58683
  · apply takeCell
    · decide +kernel
    · exact part58684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58686
  · apply takeCell
    · decide +kernel
    · exact part58687
  · apply takeCell
    · decide +kernel
    · exact part58688
  · apply takeCell
    · decide +kernel
    · exact part58689
  · apply takeCell
    · decide +kernel
    · exact part58690

theorem part58691 : scan (.fork 59 deck) 1 7 5 f58691 4 1208 9110 = true := by decide +kernel
theorem part58692 : scan (.fork 59 deck) 1 7 5 f58692 4 2208 9111 = true := by decide +kernel
theorem part58695 : scan (.fork 59 deck) 1 7 5 f58695 4 5208 9114 = true := by decide +kernel
theorem part58696 : scan (.fork 59 deck) 1 7 5 f58696 4 6208 9115 = true := by decide +kernel
theorem part58700 : scan (.fork 59 deck) 1 7 5 f58700 4 10208 9119 = true := by decide +kernel
theorem part58701 : scan (.fork 59 deck) 1 7 5 f58701 4 11208 9120 = true := by decide +kernel
theorem part58702 : scan (.fork 59 deck) 1 7 5 f58702 4 12208 9121 = true := by decide +kernel
theorem part58706 : scan (.fork 59 deck) 1 7 5 f58706 4 16208 9125 = true := by decide +kernel
theorem part58707 : scan (.fork 59 deck) 1 7 5 f58707 4 17208 9126 = true := by decide +kernel
theorem part3089 : scan (.fork 59 deck) 1 7 6 f3089 3 1208 911 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58691
  · apply takeCell
    · decide +kernel
    · exact part58692
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58695
  · apply takeCell
    · decide +kernel
    · exact part58696
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58700
  · apply takeCell
    · decide +kernel
    · exact part58701
  · apply takeCell
    · decide +kernel
    · exact part58702
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58706
  · apply takeCell
    · decide +kernel
    · exact part58707
  · decide +kernel
  · decide +kernel

theorem part58710 : scan (.fork 59 deck) 1 7 5 f58710 4 1308 9120 = true := by decide +kernel
theorem part58714 : scan (.fork 59 deck) 1 7 5 f58714 4 5308 9124 = true := by decide +kernel
theorem part58715 : scan (.fork 59 deck) 1 7 5 f58715 4 6308 9125 = true := by decide +kernel
theorem part58716 : scan (.fork 59 deck) 1 7 5 f58716 4 7308 9126 = true := by decide +kernel
theorem part58717 : scan (.fork 59 deck) 1 7 5 f58717 4 8308 9127 = true := by decide +kernel
theorem part58720 : scan (.fork 59 deck) 1 7 5 f58720 4 11308 9130 = true := by decide +kernel
theorem part58722 : scan (.fork 59 deck) 1 7 5 f58722 4 13308 9132 = true := by decide +kernel
theorem part58728 : scan (.fork 59 deck) 1 7 5 f58728 4 19308 9138 = true := by decide +kernel
theorem part3090 : scan (.fork 59 deck) 1 7 6 f3090 3 1308 912 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58710
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58714
  · apply takeCell
    · decide +kernel
    · exact part58715
  · apply takeCell
    · decide +kernel
    · exact part58716
  · apply takeCell
    · decide +kernel
    · exact part58717
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58722
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58728

theorem part58729 : scan (.fork 59 deck) 1 7 5 f58729 4 1408 9130 = true := by decide +kernel
theorem part58730 : scan (.fork 59 deck) 1 7 5 f58730 4 2408 9131 = true := by decide +kernel
theorem part58733 : scan (.fork 59 deck) 1 7 5 f58733 4 5408 9134 = true := by decide +kernel
theorem part58734 : scan (.fork 59 deck) 1 7 5 f58734 4 6408 9135 = true := by decide +kernel
theorem part58736 : scan (.fork 59 deck) 1 7 5 f58736 4 8408 9137 = true := by decide +kernel
theorem part58738 : scan (.fork 59 deck) 1 7 5 f58738 4 10408 9139 = true := by decide +kernel
theorem part3091 : scan (.fork 59 deck) 1 7 6 f3091 3 1408 913 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58729
  · apply takeCell
    · decide +kernel
    · exact part58730
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58733
  · apply takeCell
    · decide +kernel
    · exact part58734
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58736
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58738
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58758 : scan (.fork 59 deck) 1 7 5 f58758 4 11508 9150 = true := by decide +kernel
theorem part58759 : scan (.fork 59 deck) 1 7 5 f58759 4 12508 9151 = true := by decide +kernel
theorem part58760 : scan (.fork 59 deck) 1 7 5 f58760 4 13508 9152 = true := by decide +kernel
theorem part58762 : scan (.fork 59 deck) 1 7 5 f58762 4 15508 9154 = true := by decide +kernel
theorem part58763 : scan (.fork 59 deck) 1 7 5 f58763 4 16508 9155 = true := by decide +kernel
theorem part58764 : scan (.fork 59 deck) 1 7 5 f58764 4 17508 9156 = true := by decide +kernel
theorem part58765 : scan (.fork 59 deck) 1 7 5 f58765 4 18508 9157 = true := by decide +kernel
theorem part58766 : scan (.fork 59 deck) 1 7 5 f58766 4 19508 9158 = true := by decide +kernel
theorem part3092 : scan (.fork 59 deck) 1 7 6 f3092 3 1508 914 = true := by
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
    · exact part58758
  · apply takeCell
    · decide +kernel
    · exact part58759
  · apply takeCell
    · decide +kernel
    · exact part58760
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58762
  · apply takeCell
    · decide +kernel
    · exact part58763
  · apply takeCell
    · decide +kernel
    · exact part58764
  · apply takeCell
    · decide +kernel
    · exact part58765
  · apply takeCell
    · decide +kernel
    · exact part58766

theorem part58770 : scan (.fork 59 deck) 1 7 5 f58770 4 4608 9153 = true := by decide +kernel
theorem part58772 : scan (.fork 59 deck) 1 7 5 f58772 4 6608 9155 = true := by decide +kernel
theorem part58774 : scan (.fork 59 deck) 1 7 5 f58774 4 8608 9157 = true := by decide +kernel
theorem part58778 : scan (.fork 59 deck) 1 7 5 f58778 4 12608 9161 = true := by decide +kernel
theorem part58779 : scan (.fork 59 deck) 1 7 5 f58779 4 13608 9162 = true := by decide +kernel
theorem part3093 : scan (.fork 59 deck) 1 7 6 f3093 3 1608 915 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58770
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58772
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58774
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58778
  · apply takeCell
    · decide +kernel
    · exact part58779
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part58800 : scan (.fork 59 deck) 1 7 5 f58800 4 15708 9174 = true := by decide +kernel
theorem part58802 : scan (.fork 59 deck) 1 7 5 f58802 4 17708 9176 = true := by decide +kernel
theorem part58804 : scan (.fork 59 deck) 1 7 5 f58804 4 19708 9178 = true := by decide +kernel
theorem part3094 : scan (.fork 59 deck) 1 7 6 f3094 3 1708 916 = true := by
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
    · exact part58800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58802
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58804

theorem part58805 : scan (.fork 59 deck) 1 7 5 f58805 4 1808 9170 = true := by decide +kernel
theorem part58814 : scan (.fork 59 deck) 1 7 5 f58814 4 10808 9179 = true := by decide +kernel
theorem part58816 : scan (.fork 59 deck) 1 7 5 f58816 4 12808 9181 = true := by decide +kernel
theorem part58818 : scan (.fork 59 deck) 1 7 5 f58818 4 14808 9183 = true := by decide +kernel
theorem part58819 : scan (.fork 59 deck) 1 7 5 f58819 4 15808 9184 = true := by decide +kernel
theorem part3095 : scan (.fork 59 deck) 1 7 6 f3095 3 1808 917 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58805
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
    · exact part58814
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58816
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58818
  · apply takeCell
    · decide +kernel
    · exact part58819
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3096 : scan (.fork 59 deck) 1 7 6 f3096 3 1908 918 = true := by decide +kernel
theorem part162 : scan (.fork 59 deck) 1 7 7 f162 2 108 90 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3078
  · apply takeCell
    · decide +kernel
    · exact part3079
  · apply takeCell
    · decide +kernel
    · exact part3080
  · apply takeCell
    · decide +kernel
    · exact part3081
  · apply takeCell
    · decide +kernel
    · exact part3082
  · apply takeCell
    · decide +kernel
    · exact part3083
  · apply takeCell
    · decide +kernel
    · exact part3084
  · apply takeCell
    · decide +kernel
    · exact part3085
  · apply takeCell
    · decide +kernel
    · exact part3086
  · apply takeCell
    · decide +kernel
    · exact part3087
  · apply takeCell
    · decide +kernel
    · exact part3088
  · apply takeCell
    · decide +kernel
    · exact part3089
  · apply takeCell
    · decide +kernel
    · exact part3090
  · apply takeCell
    · decide +kernel
    · exact part3091
  · apply takeCell
    · decide +kernel
    · exact part3092
  · apply takeCell
    · decide +kernel
    · exact part3093
  · apply takeCell
    · decide +kernel
    · exact part3094
  · apply takeCell
    · decide +kernel
    · exact part3095
  · apply takeCell
    · decide +kernel
    · exact part3096

theorem part58852 : scan (.fork 59 deck) 1 7 5 f58852 4 9118 9109 = true := by decide +kernel
theorem part58861 : scan (.fork 59 deck) 1 7 5 f58861 4 18118 9118 = true := by decide +kernel
theorem part3097 : scan (.fork 59 deck) 1 7 6 f3097 3 118 910 = true := by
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
    · exact part58852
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
    · exact part58861

theorem part58863 : scan (.fork 59 deck) 1 7 5 f58863 4 1218 9111 = true := by decide +kernel
theorem part58872 : scan (.fork 59 deck) 1 7 5 f58872 4 10218 9120 = true := by decide +kernel
theorem part58877 : scan (.fork 59 deck) 1 7 5 f58877 4 15218 9125 = true := by decide +kernel
theorem part58880 : scan (.fork 59 deck) 1 7 5 f58880 4 18218 9128 = true := by decide +kernel
theorem part3098 : scan (.fork 59 deck) 1 7 6 f3098 3 218 911 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58863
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
    · exact part58872
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58877
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58880

theorem part58890 : scan (.fork 59 deck) 1 7 5 f58890 4 9318 9129 = true := by decide +kernel
theorem part58896 : scan (.fork 59 deck) 1 7 5 f58896 4 15318 9135 = true := by decide +kernel
theorem part58898 : scan (.fork 59 deck) 1 7 5 f58898 4 17318 9137 = true := by decide +kernel
theorem part3099 : scan (.fork 59 deck) 1 7 6 f3099 3 318 912 = true := by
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
    · exact part58890
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58896
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58898
  · decide +kernel

theorem part58900 : scan (.fork 59 deck) 1 7 5 f58900 4 418 9130 = true := by decide +kernel
theorem part58901 : scan (.fork 59 deck) 1 7 5 f58901 4 1418 9131 = true := by decide +kernel
theorem part58903 : scan (.fork 59 deck) 1 7 5 f58903 4 3418 9133 = true := by decide +kernel
theorem part58904 : scan (.fork 59 deck) 1 7 5 f58904 4 4418 9134 = true := by decide +kernel
theorem part58905 : scan (.fork 59 deck) 1 7 5 f58905 4 5418 9135 = true := by decide +kernel
theorem part58906 : scan (.fork 59 deck) 1 7 5 f58906 4 6418 9136 = true := by decide +kernel
theorem part58907 : scan (.fork 59 deck) 1 7 5 f58907 4 7418 9137 = true := by decide +kernel
theorem part58908 : scan (.fork 59 deck) 1 7 5 f58908 4 8418 9138 = true := by decide +kernel
theorem part3100 : scan (.fork 59 deck) 1 7 6 f3100 3 418 913 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part58900
  · apply takeCell
    · decide +kernel
    · exact part58901
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58903
  · apply takeCell
    · decide +kernel
    · exact part58904
  · apply takeCell
    · decide +kernel
    · exact part58905
  · apply takeCell
    · decide +kernel
    · exact part58906
  · apply takeCell
    · decide +kernel
    · exact part58907
  · apply takeCell
    · decide +kernel
    · exact part58908
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3101 : scan (.fork 59 deck) 1 7 6 f3101 3 518 914 = true := by decide +kernel
theorem part3102 : scan (.fork 59 deck) 1 7 6 f3102 3 618 915 = true := by decide +kernel
theorem part3103 : scan (.fork 59 deck) 1 7 6 f3103 3 718 916 = true := by decide +kernel
theorem part58981 : scan (.fork 59 deck) 1 7 5 f58981 4 5818 9175 = true := by decide +kernel
theorem part58983 : scan (.fork 59 deck) 1 7 5 f58983 4 7818 9177 = true := by decide +kernel
theorem part58984 : scan (.fork 59 deck) 1 7 5 f58984 4 8818 9178 = true := by decide +kernel
theorem part58985 : scan (.fork 59 deck) 1 7 5 f58985 4 9818 9179 = true := by decide +kernel
theorem part58986 : scan (.fork 59 deck) 1 7 5 f58986 4 10818 9180 = true := by decide +kernel
theorem part58987 : scan (.fork 59 deck) 1 7 5 f58987 4 11818 9181 = true := by decide +kernel
theorem part58992 : scan (.fork 59 deck) 1 7 5 f58992 4 16818 9186 = true := by decide +kernel
theorem part3104 : scan (.fork 59 deck) 1 7 6 f3104 3 818 917 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58981
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58983
  · apply takeCell
    · decide +kernel
    · exact part58984
  · apply takeCell
    · decide +kernel
    · exact part58985
  · apply takeCell
    · decide +kernel
    · exact part58986
  · apply takeCell
    · decide +kernel
    · exact part58987
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58992
  · decide +kernel
  · decide +kernel

theorem part3105 : scan (.fork 59 deck) 1 7 6 f3105 3 918 918 = true := by decide +kernel
theorem part59014 : scan (.fork 59 deck) 1 7 5 f59014 4 1018 9190 = true := by decide +kernel
theorem part59016 : scan (.fork 59 deck) 1 7 5 f59016 4 3018 9192 = true := by decide +kernel
theorem part59018 : scan (.fork 59 deck) 1 7 5 f59018 4 5018 9194 = true := by decide +kernel
theorem part59020 : scan (.fork 59 deck) 1 7 5 f59020 4 7018 9196 = true := by decide +kernel
theorem part59021 : scan (.fork 59 deck) 1 7 5 f59021 4 8018 9197 = true := by decide +kernel
theorem part59022 : scan (.fork 59 deck) 1 7 5 f59022 4 9018 9198 = true := by decide +kernel
theorem part59023 : scan (.fork 59 deck) 1 7 5 f59023 4 10018 9199 = true := by decide +kernel
theorem part59025 : scan (.fork 59 deck) 1 7 5 f59025 4 12018 9201 = true := by decide +kernel
theorem part3106 : scan (.fork 59 deck) 1 7 6 f3106 3 1018 919 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part59014
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59016
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59018
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59020
  · apply takeCell
    · decide +kernel
    · exact part59021
  · apply takeCell
    · decide +kernel
    · exact part59022
  · apply takeCell
    · decide +kernel
    · exact part59023
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59025
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3107 : scan (.fork 59 deck) 1 7 6 f3107 3 1118 920 = true := by decide +kernel
theorem part59059 : scan (.fork 59 deck) 1 7 5 f59059 4 8218 9217 = true := by decide +kernel
theorem part59060 : scan (.fork 59 deck) 1 7 5 f59060 4 9218 9218 = true := by decide +kernel
theorem part59061 : scan (.fork 59 deck) 1 7 5 f59061 4 10218 9219 = true := by decide +kernel
theorem part59062 : scan (.fork 59 deck) 1 7 5 f59062 4 11218 9220 = true := by decide +kernel
theorem part59063 : scan (.fork 59 deck) 1 7 5 f59063 4 12218 9221 = true := by decide +kernel
theorem part59065 : scan (.fork 59 deck) 1 7 5 f59065 4 14218 9223 = true := by decide +kernel
theorem part59067 : scan (.fork 59 deck) 1 7 5 f59067 4 16218 9225 = true := by decide +kernel
theorem part59068 : scan (.fork 59 deck) 1 7 5 f59068 4 17218 9226 = true := by decide +kernel
theorem part59069 : scan (.fork 59 deck) 1 7 5 f59069 4 18218 9227 = true := by decide +kernel
theorem part3108 : scan (.fork 59 deck) 1 7 6 f3108 3 1218 921 = true := by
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
    · exact part59059
  · apply takeCell
    · decide +kernel
    · exact part59060
  · apply takeCell
    · decide +kernel
    · exact part59061
  · apply takeCell
    · decide +kernel
    · exact part59062
  · apply takeCell
    · decide +kernel
    · exact part59063
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59065
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59067
  · apply takeCell
    · decide +kernel
    · exact part59068
  · apply takeCell
    · decide +kernel
    · exact part59069
  · decide +kernel

theorem part3109 : scan (.fork 59 deck) 1 7 6 f3109 3 1318 922 = true := by decide +kernel
theorem part163 : scan (.fork 59 deck) 1 7 7 f163 2 118 91 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3097
  · apply takeCell
    · decide +kernel
    · exact part3098
  · apply takeCell
    · decide +kernel
    · exact part3099
  · apply takeCell
    · decide +kernel
    · exact part3100
  · apply takeCell
    · decide +kernel
    · exact part3101
  · apply takeCell
    · decide +kernel
    · exact part3102
  · apply takeCell
    · decide +kernel
    · exact part3103
  · apply takeCell
    · decide +kernel
    · exact part3104
  · apply takeCell
    · decide +kernel
    · exact part3105
  · apply takeCell
    · decide +kernel
    · exact part3106
  · apply takeCell
    · decide +kernel
    · exact part3107
  · apply takeCell
    · decide +kernel
    · exact part3108
  · apply takeCell
    · decide +kernel
    · exact part3109
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3116 : scan (.fork 59 deck) 1 7 6 f3116 3 128 920 = true := by decide +kernel
theorem part3117 : scan (.fork 59 deck) 1 7 6 f3117 3 228 921 = true := by decide +kernel
theorem part3118 : scan (.fork 59 deck) 1 7 6 f3118 3 328 922 = true := by decide +kernel
theorem part3119 : scan (.fork 59 deck) 1 7 6 f3119 3 428 923 = true := by decide +kernel
theorem part59280 : scan (.fork 59 deck) 1 7 5 f59280 4 528 9240 = true := by decide +kernel
theorem part59282 : scan (.fork 59 deck) 1 7 5 f59282 4 2528 9242 = true := by decide +kernel
theorem part59283 : scan (.fork 59 deck) 1 7 5 f59283 4 3528 9243 = true := by decide +kernel
theorem part59284 : scan (.fork 59 deck) 1 7 5 f59284 4 4528 9244 = true := by decide +kernel
theorem part59286 : scan (.fork 59 deck) 1 7 5 f59286 4 6528 9246 = true := by decide +kernel
theorem part59287 : scan (.fork 59 deck) 1 7 5 f59287 4 7528 9247 = true := by decide +kernel
theorem part59288 : scan (.fork 59 deck) 1 7 5 f59288 4 8528 9248 = true := by decide +kernel
theorem part3120 : scan (.fork 59 deck) 1 7 6 f3120 3 528 924 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part59280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59282
  · apply takeCell
    · decide +kernel
    · exact part59283
  · apply takeCell
    · decide +kernel
    · exact part59284
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59286
  · apply takeCell
    · decide +kernel
    · exact part59287
  · apply takeCell
    · decide +kernel
    · exact part59288
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3121 : scan (.fork 59 deck) 1 7 6 f3121 3 628 925 = true := by decide +kernel
theorem part3122 : scan (.fork 59 deck) 1 7 6 f3122 3 728 926 = true := by decide +kernel
theorem part3123 : scan (.fork 59 deck) 1 7 6 f3123 3 828 927 = true := by decide +kernel
theorem part59360 : scan (.fork 59 deck) 1 7 5 f59360 4 4928 9284 = true := by decide +kernel
theorem part59361 : scan (.fork 59 deck) 1 7 5 f59361 4 5928 9285 = true := by decide +kernel
theorem part59363 : scan (.fork 59 deck) 1 7 5 f59363 4 7928 9287 = true := by decide +kernel
theorem part59364 : scan (.fork 59 deck) 1 7 5 f59364 4 8928 9288 = true := by decide +kernel
theorem part59365 : scan (.fork 59 deck) 1 7 5 f59365 4 9928 9289 = true := by decide +kernel
theorem part59366 : scan (.fork 59 deck) 1 7 5 f59366 4 10928 9290 = true := by decide +kernel
theorem part59368 : scan (.fork 59 deck) 1 7 5 f59368 4 12928 9292 = true := by decide +kernel
theorem part59369 : scan (.fork 59 deck) 1 7 5 f59369 4 13928 9293 = true := by decide +kernel
theorem part59372 : scan (.fork 59 deck) 1 7 5 f59372 4 16928 9296 = true := by decide +kernel
theorem part3124 : scan (.fork 59 deck) 1 7 6 f3124 3 928 928 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59360
  · apply takeCell
    · decide +kernel
    · exact part59361
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59363
  · apply takeCell
    · decide +kernel
    · exact part59364
  · apply takeCell
    · decide +kernel
    · exact part59365
  · apply takeCell
    · decide +kernel
    · exact part59366
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59368
  · apply takeCell
    · decide +kernel
    · exact part59369
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59372
  · decide +kernel
  · decide +kernel

theorem part3125 : scan (.fork 59 deck) 1 7 6 f3125 3 1028 929 = true := by decide +kernel
theorem part59401 : scan (.fork 59 deck) 1 7 5 f59401 4 8128 9307 = true := by decide +kernel
theorem part59402 : scan (.fork 59 deck) 1 7 5 f59402 4 9128 9308 = true := by decide +kernel
theorem part59404 : scan (.fork 59 deck) 1 7 5 f59404 4 11128 9310 = true := by decide +kernel
theorem part59405 : scan (.fork 59 deck) 1 7 5 f59405 4 12128 9311 = true := by decide +kernel
theorem part59406 : scan (.fork 59 deck) 1 7 5 f59406 4 13128 9312 = true := by decide +kernel
theorem part59408 : scan (.fork 59 deck) 1 7 5 f59408 4 15128 9314 = true := by decide +kernel
theorem part59412 : scan (.fork 59 deck) 1 7 5 f59412 4 19128 9318 = true := by decide +kernel
theorem part3126 : scan (.fork 59 deck) 1 7 6 f3126 3 1128 930 = true := by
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
    · exact part59401
  · apply takeCell
    · decide +kernel
    · exact part59402
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59404
  · apply takeCell
    · decide +kernel
    · exact part59405
  · apply takeCell
    · decide +kernel
    · exact part59406
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59408
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59412

theorem part59414 : scan (.fork 59 deck) 1 7 5 f59414 4 2228 9311 = true := by decide +kernel
theorem part59419 : scan (.fork 59 deck) 1 7 5 f59419 4 7228 9316 = true := by decide +kernel
theorem part59420 : scan (.fork 59 deck) 1 7 5 f59420 4 8228 9317 = true := by decide +kernel
theorem part59421 : scan (.fork 59 deck) 1 7 5 f59421 4 9228 9318 = true := by decide +kernel
theorem part59422 : scan (.fork 59 deck) 1 7 5 f59422 4 10228 9319 = true := by decide +kernel
theorem part59423 : scan (.fork 59 deck) 1 7 5 f59423 4 11228 9320 = true := by decide +kernel
theorem part59424 : scan (.fork 59 deck) 1 7 5 f59424 4 12228 9321 = true := by decide +kernel
theorem part59425 : scan (.fork 59 deck) 1 7 5 f59425 4 13228 9322 = true := by decide +kernel
theorem part59426 : scan (.fork 59 deck) 1 7 5 f59426 4 14228 9323 = true := by decide +kernel
theorem part59428 : scan (.fork 59 deck) 1 7 5 f59428 4 16228 9325 = true := by decide +kernel
theorem part59429 : scan (.fork 59 deck) 1 7 5 f59429 4 17228 9326 = true := by decide +kernel
theorem part3127 : scan (.fork 59 deck) 1 7 6 f3127 3 1228 931 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59414
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59419
  · apply takeCell
    · decide +kernel
    · exact part59420
  · apply takeCell
    · decide +kernel
    · exact part59421
  · apply takeCell
    · decide +kernel
    · exact part59422
  · apply takeCell
    · decide +kernel
    · exact part59423
  · apply takeCell
    · decide +kernel
    · exact part59424
  · apply takeCell
    · decide +kernel
    · exact part59425
  · apply takeCell
    · decide +kernel
    · exact part59426
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59428
  · apply takeCell
    · decide +kernel
    · exact part59429
  · decide +kernel
  · decide +kernel

theorem part59439 : scan (.fork 59 deck) 1 7 5 f59439 4 8328 9327 = true := by decide +kernel
theorem part59440 : scan (.fork 59 deck) 1 7 5 f59440 4 9328 9328 = true := by decide +kernel
theorem part59441 : scan (.fork 59 deck) 1 7 5 f59441 4 10328 9329 = true := by decide +kernel
theorem part59442 : scan (.fork 59 deck) 1 7 5 f59442 4 11328 9330 = true := by decide +kernel
theorem part59444 : scan (.fork 59 deck) 1 7 5 f59444 4 13328 9332 = true := by decide +kernel
theorem part59445 : scan (.fork 59 deck) 1 7 5 f59445 4 14328 9333 = true := by decide +kernel
theorem part59446 : scan (.fork 59 deck) 1 7 5 f59446 4 15328 9334 = true := by decide +kernel
theorem part59447 : scan (.fork 59 deck) 1 7 5 f59447 4 16328 9335 = true := by decide +kernel
theorem part59448 : scan (.fork 59 deck) 1 7 5 f59448 4 17328 9336 = true := by decide +kernel
theorem part59449 : scan (.fork 59 deck) 1 7 5 f59449 4 18328 9337 = true := by decide +kernel
theorem part59450 : scan (.fork 59 deck) 1 7 5 f59450 4 19328 9338 = true := by decide +kernel
theorem part3128 : scan (.fork 59 deck) 1 7 6 f3128 3 1328 932 = true := by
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
    · exact part59439
  · apply takeCell
    · decide +kernel
    · exact part59440
  · apply takeCell
    · decide +kernel
    · exact part59441
  · apply takeCell
    · decide +kernel
    · exact part59442
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59444
  · apply takeCell
    · decide +kernel
    · exact part59445
  · apply takeCell
    · decide +kernel
    · exact part59446
  · apply takeCell
    · decide +kernel
    · exact part59447
  · apply takeCell
    · decide +kernel
    · exact part59448
  · apply takeCell
    · decide +kernel
    · exact part59449
  · apply takeCell
    · decide +kernel
    · exact part59450

theorem part59460 : scan (.fork 59 deck) 1 7 5 f59460 4 10428 9339 = true := by decide +kernel
theorem part59461 : scan (.fork 59 deck) 1 7 5 f59461 4 11428 9340 = true := by decide +kernel
theorem part59464 : scan (.fork 59 deck) 1 7 5 f59464 4 14428 9343 = true := by decide +kernel
theorem part59465 : scan (.fork 59 deck) 1 7 5 f59465 4 15428 9344 = true := by decide +kernel
theorem part59466 : scan (.fork 59 deck) 1 7 5 f59466 4 16428 9345 = true := by decide +kernel
theorem part59467 : scan (.fork 59 deck) 1 7 5 f59467 4 17428 9346 = true := by decide +kernel
theorem part59468 : scan (.fork 59 deck) 1 7 5 f59468 4 18428 9347 = true := by decide +kernel
theorem part59469 : scan (.fork 59 deck) 1 7 5 f59469 4 19428 9348 = true := by decide +kernel
theorem part3129 : scan (.fork 59 deck) 1 7 6 f3129 3 1428 933 = true := by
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
    · exact part59460
  · apply takeCell
    · decide +kernel
    · exact part59461
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59464
  · apply takeCell
    · decide +kernel
    · exact part59465
  · apply takeCell
    · decide +kernel
    · exact part59466
  · apply takeCell
    · decide +kernel
    · exact part59467
  · apply takeCell
    · decide +kernel
    · exact part59468
  · apply takeCell
    · decide +kernel
    · exact part59469

theorem part59472 : scan (.fork 59 deck) 1 7 5 f59472 4 3528 9342 = true := by decide +kernel
theorem part59473 : scan (.fork 59 deck) 1 7 5 f59473 4 4528 9343 = true := by decide +kernel
theorem part59474 : scan (.fork 59 deck) 1 7 5 f59474 4 5528 9344 = true := by decide +kernel
theorem part59475 : scan (.fork 59 deck) 1 7 5 f59475 4 6528 9345 = true := by decide +kernel
theorem part59476 : scan (.fork 59 deck) 1 7 5 f59476 4 7528 9346 = true := by decide +kernel
theorem part59477 : scan (.fork 59 deck) 1 7 5 f59477 4 8528 9347 = true := by decide +kernel
theorem part3130 : scan (.fork 59 deck) 1 7 6 f3130 3 1528 934 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59472
  · apply takeCell
    · decide +kernel
    · exact part59473
  · apply takeCell
    · decide +kernel
    · exact part59474
  · apply takeCell
    · decide +kernel
    · exact part59475
  · apply takeCell
    · decide +kernel
    · exact part59476
  · apply takeCell
    · decide +kernel
    · exact part59477
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3132 : scan (.fork 59 deck) 1 7 6 f3132 3 1728 936 = true := by decide +kernel
theorem part3134 : scan (.fork 59 deck) 1 7 6 f3134 3 1928 938 = true := by decide +kernel
theorem part164 : scan (.fork 59 deck) 1 7 7 f164 2 128 92 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3116
  · apply takeCell
    · decide +kernel
    · exact part3117
  · apply takeCell
    · decide +kernel
    · exact part3118
  · apply takeCell
    · decide +kernel
    · exact part3119
  · apply takeCell
    · decide +kernel
    · exact part3120
  · apply takeCell
    · decide +kernel
    · exact part3121
  · apply takeCell
    · decide +kernel
    · exact part3122
  · apply takeCell
    · decide +kernel
    · exact part3123
  · apply takeCell
    · decide +kernel
    · exact part3124
  · apply takeCell
    · decide +kernel
    · exact part3125
  · apply takeCell
    · decide +kernel
    · exact part3126
  · apply takeCell
    · decide +kernel
    · exact part3127
  · apply takeCell
    · decide +kernel
    · exact part3128
  · apply takeCell
    · decide +kernel
    · exact part3129
  · apply takeCell
    · decide +kernel
    · exact part3130
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3132
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3134

theorem part3136 : scan (.fork 59 deck) 1 7 6 f3136 3 238 931 = true := by decide +kernel
theorem part3138 : scan (.fork 59 deck) 1 7 6 f3138 3 438 933 = true := by decide +kernel
theorem part3139 : scan (.fork 59 deck) 1 7 6 f3139 3 538 934 = true := by decide +kernel
theorem part3140 : scan (.fork 59 deck) 1 7 6 f3140 3 638 935 = true := by decide +kernel
theorem part59681 : scan (.fork 59 deck) 1 7 5 f59681 4 2738 9362 = true := by decide +kernel
theorem part59683 : scan (.fork 59 deck) 1 7 5 f59683 4 4738 9364 = true := by decide +kernel
theorem part59684 : scan (.fork 59 deck) 1 7 5 f59684 4 5738 9365 = true := by decide +kernel
theorem part59686 : scan (.fork 59 deck) 1 7 5 f59686 4 7738 9367 = true := by decide +kernel
theorem part59687 : scan (.fork 59 deck) 1 7 5 f59687 4 8738 9368 = true := by decide +kernel
theorem part59688 : scan (.fork 59 deck) 1 7 5 f59688 4 9738 9369 = true := by decide +kernel
theorem part3141 : scan (.fork 59 deck) 1 7 6 f3141 3 738 936 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59681
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59683
  · apply takeCell
    · decide +kernel
    · exact part59684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59686
  · apply takeCell
    · decide +kernel
    · exact part59687
  · apply takeCell
    · decide +kernel
    · exact part59688
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part59701 : scan (.fork 59 deck) 1 7 5 f59701 4 3838 9373 = true := by decide +kernel
theorem part59702 : scan (.fork 59 deck) 1 7 5 f59702 4 4838 9374 = true := by decide +kernel
theorem part59703 : scan (.fork 59 deck) 1 7 5 f59703 4 5838 9375 = true := by decide +kernel
theorem part59704 : scan (.fork 59 deck) 1 7 5 f59704 4 6838 9376 = true := by decide +kernel
theorem part59705 : scan (.fork 59 deck) 1 7 5 f59705 4 7838 9377 = true := by decide +kernel
theorem part3142 : scan (.fork 59 deck) 1 7 6 f3142 3 838 937 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59701
  · apply takeCell
    · decide +kernel
    · exact part59702
  · apply takeCell
    · decide +kernel
    · exact part59703
  · apply takeCell
    · decide +kernel
    · exact part59704
  · apply takeCell
    · decide +kernel
    · exact part59705
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part59719 : scan (.fork 59 deck) 1 7 5 f59719 4 2938 9382 = true := by decide +kernel
theorem part59720 : scan (.fork 59 deck) 1 7 5 f59720 4 3938 9383 = true := by decide +kernel
theorem part59721 : scan (.fork 59 deck) 1 7 5 f59721 4 4938 9384 = true := by decide +kernel
theorem part59723 : scan (.fork 59 deck) 1 7 5 f59723 4 6938 9386 = true := by decide +kernel
theorem part59724 : scan (.fork 59 deck) 1 7 5 f59724 4 7938 9387 = true := by decide +kernel
theorem part59725 : scan (.fork 59 deck) 1 7 5 f59725 4 8938 9388 = true := by decide +kernel
theorem part59726 : scan (.fork 59 deck) 1 7 5 f59726 4 9938 9389 = true := by decide +kernel
theorem part59727 : scan (.fork 59 deck) 1 7 5 f59727 4 10938 9390 = true := by decide +kernel
theorem part59728 : scan (.fork 59 deck) 1 7 5 f59728 4 11938 9391 = true := by decide +kernel
theorem part59730 : scan (.fork 59 deck) 1 7 5 f59730 4 13938 9393 = true := by decide +kernel
theorem part3143 : scan (.fork 59 deck) 1 7 6 f3143 3 938 938 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59719
  · apply takeCell
    · decide +kernel
    · exact part59720
  · apply takeCell
    · decide +kernel
    · exact part59721
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59723
  · apply takeCell
    · decide +kernel
    · exact part59724
  · apply takeCell
    · decide +kernel
    · exact part59725
  · apply takeCell
    · decide +kernel
    · exact part59726
  · apply takeCell
    · decide +kernel
    · exact part59727
  · apply takeCell
    · decide +kernel
    · exact part59728
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59730
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part59740 : scan (.fork 59 deck) 1 7 5 f59740 4 5038 9394 = true := by decide +kernel
theorem part59741 : scan (.fork 59 deck) 1 7 5 f59741 4 6038 9395 = true := by decide +kernel
theorem part59742 : scan (.fork 59 deck) 1 7 5 f59742 4 7038 9396 = true := by decide +kernel
theorem part59743 : scan (.fork 59 deck) 1 7 5 f59743 4 8038 9397 = true := by decide +kernel
theorem part59745 : scan (.fork 59 deck) 1 7 5 f59745 4 10038 9399 = true := by decide +kernel
theorem part59746 : scan (.fork 59 deck) 1 7 5 f59746 4 11038 9400 = true := by decide +kernel
theorem part59747 : scan (.fork 59 deck) 1 7 5 f59747 4 12038 9401 = true := by decide +kernel
theorem part59748 : scan (.fork 59 deck) 1 7 5 f59748 4 13038 9402 = true := by decide +kernel
theorem part59750 : scan (.fork 59 deck) 1 7 5 f59750 4 15038 9404 = true := by decide +kernel
theorem part3144 : scan (.fork 59 deck) 1 7 6 f3144 3 1038 939 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59740
  · apply takeCell
    · decide +kernel
    · exact part59741
  · apply takeCell
    · decide +kernel
    · exact part59742
  · apply takeCell
    · decide +kernel
    · exact part59743
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59745
  · apply takeCell
    · decide +kernel
    · exact part59746
  · apply takeCell
    · decide +kernel
    · exact part59747
  · apply takeCell
    · decide +kernel
    · exact part59748
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59750
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part59762 : scan (.fork 59 deck) 1 7 5 f59762 4 8138 9407 = true := by decide +kernel
theorem part59763 : scan (.fork 59 deck) 1 7 5 f59763 4 9138 9408 = true := by decide +kernel
theorem part59764 : scan (.fork 59 deck) 1 7 5 f59764 4 10138 9409 = true := by decide +kernel
theorem part59765 : scan (.fork 59 deck) 1 7 5 f59765 4 11138 9410 = true := by decide +kernel
theorem part59768 : scan (.fork 59 deck) 1 7 5 f59768 4 14138 9413 = true := by decide +kernel
theorem part59769 : scan (.fork 59 deck) 1 7 5 f59769 4 15138 9414 = true := by decide +kernel
theorem part59770 : scan (.fork 59 deck) 1 7 5 f59770 4 16138 9415 = true := by decide +kernel
theorem part3145 : scan (.fork 59 deck) 1 7 6 f3145 3 1138 940 = true := by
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
    · exact part59762
  · apply takeCell
    · decide +kernel
    · exact part59763
  · apply takeCell
    · decide +kernel
    · exact part59764
  · apply takeCell
    · decide +kernel
    · exact part59765
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59768
  · apply takeCell
    · decide +kernel
    · exact part59769
  · apply takeCell
    · decide +kernel
    · exact part59770
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part59781 : scan (.fork 59 deck) 1 7 5 f59781 4 8238 9417 = true := by decide +kernel
theorem part59782 : scan (.fork 59 deck) 1 7 5 f59782 4 9238 9418 = true := by decide +kernel
theorem part59783 : scan (.fork 59 deck) 1 7 5 f59783 4 10238 9419 = true := by decide +kernel
theorem part59785 : scan (.fork 59 deck) 1 7 5 f59785 4 12238 9421 = true := by decide +kernel
theorem part59786 : scan (.fork 59 deck) 1 7 5 f59786 4 13238 9422 = true := by decide +kernel
theorem part59787 : scan (.fork 59 deck) 1 7 5 f59787 4 14238 9423 = true := by decide +kernel
theorem part59788 : scan (.fork 59 deck) 1 7 5 f59788 4 15238 9424 = true := by decide +kernel
theorem part59789 : scan (.fork 59 deck) 1 7 5 f59789 4 16238 9425 = true := by decide +kernel
theorem part59790 : scan (.fork 59 deck) 1 7 5 f59790 4 17238 9426 = true := by decide +kernel
theorem part3146 : scan (.fork 59 deck) 1 7 6 f3146 3 1238 941 = true := by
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
    · exact part59781
  · apply takeCell
    · decide +kernel
    · exact part59782
  · apply takeCell
    · decide +kernel
    · exact part59783
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59785
  · apply takeCell
    · decide +kernel
    · exact part59786
  · apply takeCell
    · decide +kernel
    · exact part59787
  · apply takeCell
    · decide +kernel
    · exact part59788
  · apply takeCell
    · decide +kernel
    · exact part59789
  · apply takeCell
    · decide +kernel
    · exact part59790
  · decide +kernel
  · decide +kernel

theorem part59799 : scan (.fork 59 deck) 1 7 5 f59799 4 7338 9426 = true := by decide +kernel
theorem part59800 : scan (.fork 59 deck) 1 7 5 f59800 4 8338 9427 = true := by decide +kernel
theorem part59801 : scan (.fork 59 deck) 1 7 5 f59801 4 9338 9428 = true := by decide +kernel
theorem part59803 : scan (.fork 59 deck) 1 7 5 f59803 4 11338 9430 = true := by decide +kernel
theorem part59804 : scan (.fork 59 deck) 1 7 5 f59804 4 12338 9431 = true := by decide +kernel
theorem part59806 : scan (.fork 59 deck) 1 7 5 f59806 4 14338 9433 = true := by decide +kernel
theorem part59809 : scan (.fork 59 deck) 1 7 5 f59809 4 17338 9436 = true := by decide +kernel
theorem part59810 : scan (.fork 59 deck) 1 7 5 f59810 4 18338 9437 = true := by decide +kernel
theorem part3147 : scan (.fork 59 deck) 1 7 6 f3147 3 1338 942 = true := by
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
    · exact part59799
  · apply takeCell
    · decide +kernel
    · exact part59800
  · apply takeCell
    · decide +kernel
    · exact part59801
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59803
  · apply takeCell
    · decide +kernel
    · exact part59804
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59806
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59809
  · apply takeCell
    · decide +kernel
    · exact part59810
  · decide +kernel

theorem part59821 : scan (.fork 59 deck) 1 7 5 f59821 4 10438 9439 = true := by decide +kernel
theorem part59822 : scan (.fork 59 deck) 1 7 5 f59822 4 11438 9440 = true := by decide +kernel
theorem part59823 : scan (.fork 59 deck) 1 7 5 f59823 4 12438 9441 = true := by decide +kernel
theorem part59824 : scan (.fork 59 deck) 1 7 5 f59824 4 13438 9442 = true := by decide +kernel
theorem part59825 : scan (.fork 59 deck) 1 7 5 f59825 4 14438 9443 = true := by decide +kernel
theorem part59827 : scan (.fork 59 deck) 1 7 5 f59827 4 16438 9445 = true := by decide +kernel
theorem part59828 : scan (.fork 59 deck) 1 7 5 f59828 4 17438 9446 = true := by decide +kernel
theorem part59829 : scan (.fork 59 deck) 1 7 5 f59829 4 18438 9447 = true := by decide +kernel
theorem part59830 : scan (.fork 59 deck) 1 7 5 f59830 4 19438 9448 = true := by decide +kernel
theorem part3148 : scan (.fork 59 deck) 1 7 6 f3148 3 1438 943 = true := by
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
    · exact part59821
  · apply takeCell
    · decide +kernel
    · exact part59822
  · apply takeCell
    · decide +kernel
    · exact part59823
  · apply takeCell
    · decide +kernel
    · exact part59824
  · apply takeCell
    · decide +kernel
    · exact part59825
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part59827
  · apply takeCell
    · decide +kernel
    · exact part59828
  · apply takeCell
    · decide +kernel
    · exact part59829
  · apply takeCell
    · decide +kernel
    · exact part59830

theorem part3149 : scan (.fork 59 deck) 1 7 6 f3149 3 1538 944 = true := by decide +kernel
theorem part3150 : scan (.fork 59 deck) 1 7 6 f3150 3 1638 945 = true := by decide +kernel
theorem part3152 : scan (.fork 59 deck) 1 7 6 f3152 3 1838 947 = true := by decide +kernel
theorem part165 : scan (.fork 59 deck) 1 7 7 f165 2 138 93 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3136
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3138
  · apply takeCell
    · decide +kernel
    · exact part3139
  · apply takeCell
    · decide +kernel
    · exact part3140
  · apply takeCell
    · decide +kernel
    · exact part3141
  · apply takeCell
    · decide +kernel
    · exact part3142
  · apply takeCell
    · decide +kernel
    · exact part3143
  · apply takeCell
    · decide +kernel
    · exact part3144
  · apply takeCell
    · decide +kernel
    · exact part3145
  · apply takeCell
    · decide +kernel
    · exact part3146
  · apply takeCell
    · decide +kernel
    · exact part3147
  · apply takeCell
    · decide +kernel
    · exact part3148
  · apply takeCell
    · decide +kernel
    · exact part3149
  · apply takeCell
    · decide +kernel
    · exact part3150
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3152
  · decide +kernel

theorem part3156 : scan (.fork 59 deck) 1 7 6 f3156 3 348 942 = true := by decide +kernel
theorem part3159 : scan (.fork 59 deck) 1 7 6 f3159 3 648 945 = true := by decide +kernel
theorem part3160 : scan (.fork 59 deck) 1 7 6 f3160 3 748 946 = true := by decide +kernel
theorem part3161 : scan (.fork 59 deck) 1 7 6 f3161 3 848 947 = true := by decide +kernel
theorem part3162 : scan (.fork 59 deck) 1 7 6 f3162 3 948 948 = true := by decide +kernel
theorem part3163 : scan (.fork 59 deck) 1 7 6 f3163 3 1048 949 = true := by decide +kernel
theorem part60119 : scan (.fork 59 deck) 1 7 5 f60119 4 4148 9503 = true := by decide +kernel
theorem part60120 : scan (.fork 59 deck) 1 7 5 f60120 4 5148 9504 = true := by decide +kernel
theorem part60122 : scan (.fork 59 deck) 1 7 5 f60122 4 7148 9506 = true := by decide +kernel
theorem part60124 : scan (.fork 59 deck) 1 7 5 f60124 4 9148 9508 = true := by decide +kernel
theorem part60125 : scan (.fork 59 deck) 1 7 5 f60125 4 10148 9509 = true := by decide +kernel
theorem part60126 : scan (.fork 59 deck) 1 7 5 f60126 4 11148 9510 = true := by decide +kernel
theorem part60127 : scan (.fork 59 deck) 1 7 5 f60127 4 12148 9511 = true := by decide +kernel
theorem part60128 : scan (.fork 59 deck) 1 7 5 f60128 4 13148 9512 = true := by decide +kernel
theorem part60129 : scan (.fork 59 deck) 1 7 5 f60129 4 14148 9513 = true := by decide +kernel
theorem part3164 : scan (.fork 59 deck) 1 7 6 f3164 3 1148 950 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60119
  · apply takeCell
    · decide +kernel
    · exact part60120
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60122
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60124
  · apply takeCell
    · decide +kernel
    · exact part60125
  · apply takeCell
    · decide +kernel
    · exact part60126
  · apply takeCell
    · decide +kernel
    · exact part60127
  · apply takeCell
    · decide +kernel
    · exact part60128
  · apply takeCell
    · decide +kernel
    · exact part60129
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3165 : scan (.fork 59 deck) 1 7 6 f3165 3 1248 951 = true := by decide +kernel
theorem part60159 : scan (.fork 59 deck) 1 7 5 f60159 4 6348 9525 = true := by decide +kernel
theorem part60161 : scan (.fork 59 deck) 1 7 5 f60161 4 8348 9527 = true := by decide +kernel
theorem part60164 : scan (.fork 59 deck) 1 7 5 f60164 4 11348 9530 = true := by decide +kernel
theorem part60166 : scan (.fork 59 deck) 1 7 5 f60166 4 13348 9532 = true := by decide +kernel
theorem part60167 : scan (.fork 59 deck) 1 7 5 f60167 4 14348 9533 = true := by decide +kernel
theorem part60168 : scan (.fork 59 deck) 1 7 5 f60168 4 15348 9534 = true := by decide +kernel
theorem part3166 : scan (.fork 59 deck) 1 7 6 f3166 3 1348 952 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60159
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60161
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60164
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60166
  · apply takeCell
    · decide +kernel
    · exact part60167
  · apply takeCell
    · decide +kernel
    · exact part60168
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3167 : scan (.fork 59 deck) 1 7 6 f3167 3 1448 953 = true := by decide +kernel
theorem part60201 : scan (.fork 59 deck) 1 7 5 f60201 4 10548 9549 = true := by decide +kernel
theorem part60202 : scan (.fork 59 deck) 1 7 5 f60202 4 11548 9550 = true := by decide +kernel
theorem part60203 : scan (.fork 59 deck) 1 7 5 f60203 4 12548 9551 = true := by decide +kernel
theorem part60205 : scan (.fork 59 deck) 1 7 5 f60205 4 14548 9553 = true := by decide +kernel
theorem part60206 : scan (.fork 59 deck) 1 7 5 f60206 4 15548 9554 = true := by decide +kernel
theorem part60207 : scan (.fork 59 deck) 1 7 5 f60207 4 16548 9555 = true := by decide +kernel
theorem part60208 : scan (.fork 59 deck) 1 7 5 f60208 4 17548 9556 = true := by decide +kernel
theorem part60209 : scan (.fork 59 deck) 1 7 5 f60209 4 18548 9557 = true := by decide +kernel
theorem part60210 : scan (.fork 59 deck) 1 7 5 f60210 4 19548 9558 = true := by decide +kernel
theorem part3168 : scan (.fork 59 deck) 1 7 6 f3168 3 1548 954 = true := by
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
    · exact part60201
  · apply takeCell
    · decide +kernel
    · exact part60202
  · apply takeCell
    · decide +kernel
    · exact part60203
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60205
  · apply takeCell
    · decide +kernel
    · exact part60206
  · apply takeCell
    · decide +kernel
    · exact part60207
  · apply takeCell
    · decide +kernel
    · exact part60208
  · apply takeCell
    · decide +kernel
    · exact part60209
  · apply takeCell
    · decide +kernel
    · exact part60210

theorem part60219 : scan (.fork 59 deck) 1 7 5 f60219 4 9648 9558 = true := by decide +kernel
theorem part60220 : scan (.fork 59 deck) 1 7 5 f60220 4 10648 9559 = true := by decide +kernel
theorem part60221 : scan (.fork 59 deck) 1 7 5 f60221 4 11648 9560 = true := by decide +kernel
theorem part60223 : scan (.fork 59 deck) 1 7 5 f60223 4 13648 9562 = true := by decide +kernel
theorem part60226 : scan (.fork 59 deck) 1 7 5 f60226 4 16648 9565 = true := by decide +kernel
theorem part60229 : scan (.fork 59 deck) 1 7 5 f60229 4 19648 9568 = true := by decide +kernel
theorem part3169 : scan (.fork 59 deck) 1 7 6 f3169 3 1648 955 = true := by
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
    · exact part60219
  · apply takeCell
    · decide +kernel
    · exact part60220
  · apply takeCell
    · decide +kernel
    · exact part60221
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60223
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60226
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60229

theorem part60231 : scan (.fork 59 deck) 1 7 5 f60231 4 2748 9561 = true := by decide +kernel
theorem part60234 : scan (.fork 59 deck) 1 7 5 f60234 4 5748 9564 = true := by decide +kernel
theorem part60235 : scan (.fork 59 deck) 1 7 5 f60235 4 6748 9565 = true := by decide +kernel
theorem part60236 : scan (.fork 59 deck) 1 7 5 f60236 4 7748 9566 = true := by decide +kernel
theorem part60239 : scan (.fork 59 deck) 1 7 5 f60239 4 10748 9569 = true := by decide +kernel
theorem part3170 : scan (.fork 59 deck) 1 7 6 f3170 3 1748 956 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60231
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60234
  · apply takeCell
    · decide +kernel
    · exact part60235
  · apply takeCell
    · decide +kernel
    · exact part60236
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60239
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3172 : scan (.fork 59 deck) 1 7 6 f3172 3 1948 958 = true := by decide +kernel
theorem part166 : scan (.fork 59 deck) 1 7 7 f166 2 148 94 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3156
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3159
  · apply takeCell
    · decide +kernel
    · exact part3160
  · apply takeCell
    · decide +kernel
    · exact part3161
  · apply takeCell
    · decide +kernel
    · exact part3162
  · apply takeCell
    · decide +kernel
    · exact part3163
  · apply takeCell
    · decide +kernel
    · exact part3164
  · apply takeCell
    · decide +kernel
    · exact part3165
  · apply takeCell
    · decide +kernel
    · exact part3166
  · apply takeCell
    · decide +kernel
    · exact part3167
  · apply takeCell
    · decide +kernel
    · exact part3168
  · apply takeCell
    · decide +kernel
    · exact part3169
  · apply takeCell
    · decide +kernel
    · exact part3170
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3172

theorem part3174 : scan (.fork 59 deck) 1 7 6 f3174 3 258 951 = true := by decide +kernel
theorem part3179 : scan (.fork 59 deck) 1 7 6 f3179 3 758 956 = true := by decide +kernel
theorem part3180 : scan (.fork 59 deck) 1 7 6 f3180 3 858 957 = true := by decide +kernel
theorem part3181 : scan (.fork 59 deck) 1 7 6 f3181 3 958 958 = true := by decide +kernel
theorem part60459 : scan (.fork 59 deck) 1 7 5 f60459 4 2058 9591 = true := by decide +kernel
theorem part60460 : scan (.fork 59 deck) 1 7 5 f60460 4 3058 9592 = true := by decide +kernel
theorem part60461 : scan (.fork 59 deck) 1 7 5 f60461 4 4058 9593 = true := by decide +kernel
theorem part60462 : scan (.fork 59 deck) 1 7 5 f60462 4 5058 9594 = true := by decide +kernel
theorem part60463 : scan (.fork 59 deck) 1 7 5 f60463 4 6058 9595 = true := by decide +kernel
theorem part60465 : scan (.fork 59 deck) 1 7 5 f60465 4 8058 9597 = true := by decide +kernel
theorem part60467 : scan (.fork 59 deck) 1 7 5 f60467 4 10058 9599 = true := by decide +kernel
theorem part60468 : scan (.fork 59 deck) 1 7 5 f60468 4 11058 9600 = true := by decide +kernel
theorem part3182 : scan (.fork 59 deck) 1 7 6 f3182 3 1058 959 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60459
  · apply takeCell
    · decide +kernel
    · exact part60460
  · apply takeCell
    · decide +kernel
    · exact part60461
  · apply takeCell
    · decide +kernel
    · exact part60462
  · apply takeCell
    · decide +kernel
    · exact part60463
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60465
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60467
  · apply takeCell
    · decide +kernel
    · exact part60468
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3183 : scan (.fork 59 deck) 1 7 6 f3183 3 1158 960 = true := by decide +kernel
theorem part60501 : scan (.fork 59 deck) 1 7 5 f60501 4 6258 9615 = true := by decide +kernel
theorem part60502 : scan (.fork 59 deck) 1 7 5 f60502 4 7258 9616 = true := by decide +kernel
theorem part60503 : scan (.fork 59 deck) 1 7 5 f60503 4 8258 9617 = true := by decide +kernel
theorem part60504 : scan (.fork 59 deck) 1 7 5 f60504 4 9258 9618 = true := by decide +kernel
theorem part60506 : scan (.fork 59 deck) 1 7 5 f60506 4 11258 9620 = true := by decide +kernel
theorem part60508 : scan (.fork 59 deck) 1 7 5 f60508 4 13258 9622 = true := by decide +kernel
theorem part3184 : scan (.fork 59 deck) 1 7 6 f3184 3 1258 961 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60501
  · apply takeCell
    · decide +kernel
    · exact part60502
  · apply takeCell
    · decide +kernel
    · exact part60503
  · apply takeCell
    · decide +kernel
    · exact part60504
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60506
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60508
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part60523 : scan (.fork 59 deck) 1 7 5 f60523 4 9358 9628 = true := by decide +kernel
theorem part60524 : scan (.fork 59 deck) 1 7 5 f60524 4 10358 9629 = true := by decide +kernel
theorem part60525 : scan (.fork 59 deck) 1 7 5 f60525 4 11358 9630 = true := by decide +kernel
theorem part60526 : scan (.fork 59 deck) 1 7 5 f60526 4 12358 9631 = true := by decide +kernel
theorem part60528 : scan (.fork 59 deck) 1 7 5 f60528 4 14358 9633 = true := by decide +kernel
theorem part60529 : scan (.fork 59 deck) 1 7 5 f60529 4 15358 9634 = true := by decide +kernel
theorem part3185 : scan (.fork 59 deck) 1 7 6 f3185 3 1358 962 = true := by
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
    · exact part60523
  · apply takeCell
    · decide +kernel
    · exact part60524
  · apply takeCell
    · decide +kernel
    · exact part60525
  · apply takeCell
    · decide +kernel
    · exact part60526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60528
  · apply takeCell
    · decide +kernel
    · exact part60529
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3186 : scan (.fork 59 deck) 1 7 6 f3186 3 1458 963 = true := by decide +kernel
theorem part3187 : scan (.fork 59 deck) 1 7 6 f3187 3 1558 964 = true := by decide +kernel
theorem part60580 : scan (.fork 59 deck) 1 7 5 f60580 4 9658 9658 = true := by decide +kernel
theorem part60582 : scan (.fork 59 deck) 1 7 5 f60582 4 11658 9660 = true := by decide +kernel
theorem part60583 : scan (.fork 59 deck) 1 7 5 f60583 4 12658 9661 = true := by decide +kernel
theorem part60584 : scan (.fork 59 deck) 1 7 5 f60584 4 13658 9662 = true := by decide +kernel
theorem part60585 : scan (.fork 59 deck) 1 7 5 f60585 4 14658 9663 = true := by decide +kernel
theorem part60586 : scan (.fork 59 deck) 1 7 5 f60586 4 15658 9664 = true := by decide +kernel
theorem part60587 : scan (.fork 59 deck) 1 7 5 f60587 4 16658 9665 = true := by decide +kernel
theorem part60588 : scan (.fork 59 deck) 1 7 5 f60588 4 17658 9666 = true := by decide +kernel
theorem part60590 : scan (.fork 59 deck) 1 7 5 f60590 4 19658 9668 = true := by decide +kernel
theorem part3188 : scan (.fork 59 deck) 1 7 6 f3188 3 1658 965 = true := by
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
    · exact part60580
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60582
  · apply takeCell
    · decide +kernel
    · exact part60583
  · apply takeCell
    · decide +kernel
    · exact part60584
  · apply takeCell
    · decide +kernel
    · exact part60585
  · apply takeCell
    · decide +kernel
    · exact part60586
  · apply takeCell
    · decide +kernel
    · exact part60587
  · apply takeCell
    · decide +kernel
    · exact part60588
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60590

theorem part3189 : scan (.fork 59 deck) 1 7 6 f3189 3 1758 966 = true := by decide +kernel
theorem part167 : scan (.fork 59 deck) 1 7 7 f167 2 158 95 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3174
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3179
  · apply takeCell
    · decide +kernel
    · exact part3180
  · apply takeCell
    · decide +kernel
    · exact part3181
  · apply takeCell
    · decide +kernel
    · exact part3182
  · apply takeCell
    · decide +kernel
    · exact part3183
  · apply takeCell
    · decide +kernel
    · exact part3184
  · apply takeCell
    · decide +kernel
    · exact part3185
  · apply takeCell
    · decide +kernel
    · exact part3186
  · apply takeCell
    · decide +kernel
    · exact part3187
  · apply takeCell
    · decide +kernel
    · exact part3188
  · apply takeCell
    · decide +kernel
    · exact part3189
  · decide +kernel
  · decide +kernel

theorem part3199 : scan (.fork 59 deck) 1 7 6 f3199 3 868 967 = true := by decide +kernel
theorem part60800 : scan (.fork 59 deck) 1 7 5 f60800 4 968 9680 = true := by decide +kernel
theorem part60802 : scan (.fork 59 deck) 1 7 5 f60802 4 2968 9682 = true := by decide +kernel
theorem part60804 : scan (.fork 59 deck) 1 7 5 f60804 4 4968 9684 = true := by decide +kernel
theorem part60805 : scan (.fork 59 deck) 1 7 5 f60805 4 5968 9685 = true := by decide +kernel
theorem part60806 : scan (.fork 59 deck) 1 7 5 f60806 4 6968 9686 = true := by decide +kernel
theorem part60808 : scan (.fork 59 deck) 1 7 5 f60808 4 8968 9688 = true := by decide +kernel
theorem part60809 : scan (.fork 59 deck) 1 7 5 f60809 4 9968 9689 = true := by decide +kernel
theorem part60810 : scan (.fork 59 deck) 1 7 5 f60810 4 10968 9690 = true := by decide +kernel
theorem part60811 : scan (.fork 59 deck) 1 7 5 f60811 4 11968 9691 = true := by decide +kernel
theorem part60818 : scan (.fork 59 deck) 1 7 5 f60818 4 18968 9698 = true := by decide +kernel
theorem part3200 : scan (.fork 59 deck) 1 7 6 f3200 3 968 968 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part60800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60802
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60804
  · apply takeCell
    · decide +kernel
    · exact part60805
  · apply takeCell
    · decide +kernel
    · exact part60806
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60808
  · apply takeCell
    · decide +kernel
    · exact part60809
  · apply takeCell
    · decide +kernel
    · exact part60810
  · apply takeCell
    · decide +kernel
    · exact part60811
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60818

theorem part60821 : scan (.fork 59 deck) 1 7 5 f60821 4 3068 9692 = true := by decide +kernel
theorem part60822 : scan (.fork 59 deck) 1 7 5 f60822 4 4068 9693 = true := by decide +kernel
theorem part60823 : scan (.fork 59 deck) 1 7 5 f60823 4 5068 9694 = true := by decide +kernel
theorem part60824 : scan (.fork 59 deck) 1 7 5 f60824 4 6068 9695 = true := by decide +kernel
theorem part60825 : scan (.fork 59 deck) 1 7 5 f60825 4 7068 9696 = true := by decide +kernel
theorem part60826 : scan (.fork 59 deck) 1 7 5 f60826 4 8068 9697 = true := by decide +kernel
theorem part60828 : scan (.fork 59 deck) 1 7 5 f60828 4 10068 9699 = true := by decide +kernel
theorem part60829 : scan (.fork 59 deck) 1 7 5 f60829 4 11068 9700 = true := by decide +kernel
theorem part3201 : scan (.fork 59 deck) 1 7 6 f3201 3 1068 969 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60821
  · apply takeCell
    · decide +kernel
    · exact part60822
  · apply takeCell
    · decide +kernel
    · exact part60823
  · apply takeCell
    · decide +kernel
    · exact part60824
  · apply takeCell
    · decide +kernel
    · exact part60825
  · apply takeCell
    · decide +kernel
    · exact part60826
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60828
  · apply takeCell
    · decide +kernel
    · exact part60829
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3202 : scan (.fork 59 deck) 1 7 6 f3202 3 1168 970 = true := by decide +kernel
theorem part3203 : scan (.fork 59 deck) 1 7 6 f3203 3 1268 971 = true := by decide +kernel
theorem part3204 : scan (.fork 59 deck) 1 7 6 f3204 3 1368 972 = true := by decide +kernel
theorem part60900 : scan (.fork 59 deck) 1 7 5 f60900 4 6468 9735 = true := by decide +kernel
theorem part60901 : scan (.fork 59 deck) 1 7 5 f60901 4 7468 9736 = true := by decide +kernel
theorem part60904 : scan (.fork 59 deck) 1 7 5 f60904 4 10468 9739 = true := by decide +kernel
theorem part60905 : scan (.fork 59 deck) 1 7 5 f60905 4 11468 9740 = true := by decide +kernel
theorem part60909 : scan (.fork 59 deck) 1 7 5 f60909 4 15468 9744 = true := by decide +kernel
theorem part60910 : scan (.fork 59 deck) 1 7 5 f60910 4 16468 9745 = true := by decide +kernel
theorem part3205 : scan (.fork 59 deck) 1 7 6 f3205 3 1468 973 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60900
  · apply takeCell
    · decide +kernel
    · exact part60901
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60904
  · apply takeCell
    · decide +kernel
    · exact part60905
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60909
  · apply takeCell
    · decide +kernel
    · exact part60910
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3206 : scan (.fork 59 deck) 1 7 6 f3206 3 1568 974 = true := by decide +kernel
theorem part3207 : scan (.fork 59 deck) 1 7 6 f3207 3 1668 975 = true := by decide +kernel
theorem part3208 : scan (.fork 59 deck) 1 7 6 f3208 3 1768 976 = true := by decide +kernel
theorem part60971 : scan (.fork 59 deck) 1 7 5 f60971 4 1868 9770 = true := by decide +kernel
theorem part60979 : scan (.fork 59 deck) 1 7 5 f60979 4 9868 9778 = true := by decide +kernel
theorem part60981 : scan (.fork 59 deck) 1 7 5 f60981 4 11868 9780 = true := by decide +kernel
theorem part60982 : scan (.fork 59 deck) 1 7 5 f60982 4 12868 9781 = true := by decide +kernel
theorem part60983 : scan (.fork 59 deck) 1 7 5 f60983 4 13868 9782 = true := by decide +kernel
theorem part60984 : scan (.fork 59 deck) 1 7 5 f60984 4 14868 9783 = true := by decide +kernel
theorem part60985 : scan (.fork 59 deck) 1 7 5 f60985 4 15868 9784 = true := by decide +kernel
theorem part60986 : scan (.fork 59 deck) 1 7 5 f60986 4 16868 9785 = true := by decide +kernel
theorem part3209 : scan (.fork 59 deck) 1 7 6 f3209 3 1868 977 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part60971
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60979
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part60981
  · apply takeCell
    · decide +kernel
    · exact part60982
  · apply takeCell
    · decide +kernel
    · exact part60983
  · apply takeCell
    · decide +kernel
    · exact part60984
  · apply takeCell
    · decide +kernel
    · exact part60985
  · apply takeCell
    · decide +kernel
    · exact part60986
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3210 : scan (.fork 59 deck) 1 7 6 f3210 3 1968 978 = true := by decide +kernel
theorem part168 : scan (.fork 59 deck) 1 7 7 f168 2 168 96 = true := by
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
    · exact part3199
  · apply takeCell
    · decide +kernel
    · exact part3200
  · apply takeCell
    · decide +kernel
    · exact part3201
  · apply takeCell
    · decide +kernel
    · exact part3202
  · apply takeCell
    · decide +kernel
    · exact part3203
  · apply takeCell
    · decide +kernel
    · exact part3204
  · apply takeCell
    · decide +kernel
    · exact part3205
  · apply takeCell
    · decide +kernel
    · exact part3206
  · apply takeCell
    · decide +kernel
    · exact part3207
  · apply takeCell
    · decide +kernel
    · exact part3208
  · apply takeCell
    · decide +kernel
    · exact part3209
  · apply takeCell
    · decide +kernel
    · exact part3210

theorem part3211 : scan (.fork 59 deck) 1 7 6 f3211 3 178 970 = true := by decide +kernel
theorem part3212 : scan (.fork 59 deck) 1 7 6 f3212 3 278 971 = true := by decide +kernel
theorem part61101 : scan (.fork 59 deck) 1 7 5 f61101 4 16578 9756 = true := by decide +kernel
theorem part61102 : scan (.fork 59 deck) 1 7 5 f61102 4 17578 9757 = true := by decide +kernel
theorem part61103 : scan (.fork 59 deck) 1 7 5 f61103 4 18578 9758 = true := by decide +kernel
theorem part3215 : scan (.fork 59 deck) 1 7 6 f3215 3 578 974 = true := by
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
    · exact part61101
  · apply takeCell
    · decide +kernel
    · exact part61102
  · apply takeCell
    · decide +kernel
    · exact part61103

theorem part61109 : scan (.fork 59 deck) 1 7 5 f61109 4 5678 9755 = true := by decide +kernel
theorem part61110 : scan (.fork 59 deck) 1 7 5 f61110 4 6678 9756 = true := by decide +kernel
theorem part61116 : scan (.fork 59 deck) 1 7 5 f61116 4 12678 9762 = true := by decide +kernel
theorem part61117 : scan (.fork 59 deck) 1 7 5 f61117 4 13678 9763 = true := by decide +kernel
theorem part61118 : scan (.fork 59 deck) 1 7 5 f61118 4 14678 9764 = true := by decide +kernel
theorem part61119 : scan (.fork 59 deck) 1 7 5 f61119 4 15678 9765 = true := by decide +kernel
theorem part61120 : scan (.fork 59 deck) 1 7 5 f61120 4 16678 9766 = true := by decide +kernel
theorem part61121 : scan (.fork 59 deck) 1 7 5 f61121 4 17678 9767 = true := by decide +kernel
theorem part3216 : scan (.fork 59 deck) 1 7 6 f3216 3 678 975 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61109
  · apply takeCell
    · decide +kernel
    · exact part61110
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61116
  · apply takeCell
    · decide +kernel
    · exact part61117
  · apply takeCell
    · decide +kernel
    · exact part61118
  · apply takeCell
    · decide +kernel
    · exact part61119
  · apply takeCell
    · decide +kernel
    · exact part61120
  · apply takeCell
    · decide +kernel
    · exact part61121
  · decide +kernel

theorem part61125 : scan (.fork 59 deck) 1 7 5 f61125 4 2778 9762 = true := by decide +kernel
theorem part61127 : scan (.fork 59 deck) 1 7 5 f61127 4 4778 9764 = true := by decide +kernel
theorem part61132 : scan (.fork 59 deck) 1 7 5 f61132 4 9778 9769 = true := by decide +kernel
theorem part61134 : scan (.fork 59 deck) 1 7 5 f61134 4 11778 9771 = true := by decide +kernel
theorem part61135 : scan (.fork 59 deck) 1 7 5 f61135 4 12778 9772 = true := by decide +kernel
theorem part3217 : scan (.fork 59 deck) 1 7 6 f3217 3 778 976 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61125
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61127
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61132
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61134
  · apply takeCell
    · decide +kernel
    · exact part61135
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part61143 : scan (.fork 59 deck) 1 7 5 f61143 4 1878 9771 = true := by decide +kernel
theorem part61147 : scan (.fork 59 deck) 1 7 5 f61147 4 5878 9775 = true := by decide +kernel
theorem part61149 : scan (.fork 59 deck) 1 7 5 f61149 4 7878 9777 = true := by decide +kernel
theorem part61150 : scan (.fork 59 deck) 1 7 5 f61150 4 8878 9778 = true := by decide +kernel
theorem part61151 : scan (.fork 59 deck) 1 7 5 f61151 4 9878 9779 = true := by decide +kernel
theorem part61152 : scan (.fork 59 deck) 1 7 5 f61152 4 10878 9780 = true := by decide +kernel
theorem part61154 : scan (.fork 59 deck) 1 7 5 f61154 4 12878 9782 = true := by decide +kernel
theorem part61158 : scan (.fork 59 deck) 1 7 5 f61158 4 16878 9786 = true := by decide +kernel
theorem part3218 : scan (.fork 59 deck) 1 7 6 f3218 3 878 977 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61143
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61147
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61149
  · apply takeCell
    · decide +kernel
    · exact part61150
  · apply takeCell
    · decide +kernel
    · exact part61151
  · apply takeCell
    · decide +kernel
    · exact part61152
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61154
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61158
  · decide +kernel
  · decide +kernel

theorem part3219 : scan (.fork 59 deck) 1 7 6 f3219 3 978 978 = true := by decide +kernel
theorem part3220 : scan (.fork 59 deck) 1 7 6 f3220 3 1078 979 = true := by decide +kernel
theorem part61261 : scan (.fork 59 deck) 1 7 5 f61261 4 6478 9835 = true := by decide +kernel
theorem part61262 : scan (.fork 59 deck) 1 7 5 f61262 4 7478 9836 = true := by decide +kernel
theorem part61269 : scan (.fork 59 deck) 1 7 5 f61269 4 14478 9843 = true := by decide +kernel
theorem part61270 : scan (.fork 59 deck) 1 7 5 f61270 4 15478 9844 = true := by decide +kernel
theorem part61271 : scan (.fork 59 deck) 1 7 5 f61271 4 16478 9845 = true := by decide +kernel
theorem part61273 : scan (.fork 59 deck) 1 7 5 f61273 4 18478 9847 = true := by decide +kernel
theorem part61274 : scan (.fork 59 deck) 1 7 5 f61274 4 19478 9848 = true := by decide +kernel
theorem part3224 : scan (.fork 59 deck) 1 7 6 f3224 3 1478 983 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61261
  · apply takeCell
    · decide +kernel
    · exact part61262
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61269
  · apply takeCell
    · decide +kernel
    · exact part61270
  · apply takeCell
    · decide +kernel
    · exact part61271
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61273
  · apply takeCell
    · decide +kernel
    · exact part61274

theorem part3225 : scan (.fork 59 deck) 1 7 6 f3225 3 1578 984 = true := by decide +kernel
theorem part3226 : scan (.fork 59 deck) 1 7 6 f3226 3 1678 985 = true := by decide +kernel
theorem part3227 : scan (.fork 59 deck) 1 7 6 f3227 3 1778 986 = true := by decide +kernel
theorem part3228 : scan (.fork 59 deck) 1 7 6 f3228 3 1878 987 = true := by decide +kernel
theorem part169 : scan (.fork 59 deck) 1 7 7 f169 2 178 97 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3211
  · apply takeCell
    · decide +kernel
    · exact part3212
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3215
  · apply takeCell
    · decide +kernel
    · exact part3216
  · apply takeCell
    · decide +kernel
    · exact part3217
  · apply takeCell
    · decide +kernel
    · exact part3218
  · apply takeCell
    · decide +kernel
    · exact part3219
  · apply takeCell
    · decide +kernel
    · exact part3220
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3224
  · apply takeCell
    · decide +kernel
    · exact part3225
  · apply takeCell
    · decide +kernel
    · exact part3226
  · apply takeCell
    · decide +kernel
    · exact part3227
  · apply takeCell
    · decide +kernel
    · exact part3228
  · decide +kernel

theorem part3230 : scan (.fork 59 deck) 1 7 6 f3230 3 188 980 = true := by decide +kernel
theorem part3231 : scan (.fork 59 deck) 1 7 6 f3231 3 288 981 = true := by decide +kernel
theorem part61410 : scan (.fork 59 deck) 1 7 5 f61410 4 2388 9822 = true := by decide +kernel
theorem part61414 : scan (.fork 59 deck) 1 7 5 f61414 4 6388 9826 = true := by decide +kernel
theorem part61420 : scan (.fork 59 deck) 1 7 5 f61420 4 12388 9832 = true := by decide +kernel
theorem part61422 : scan (.fork 59 deck) 1 7 5 f61422 4 14388 9834 = true := by decide +kernel
theorem part3232 : scan (.fork 59 deck) 1 7 6 f3232 3 388 982 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61410
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61414
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61420
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61422
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3233 : scan (.fork 59 deck) 1 7 6 f3233 3 488 983 = true := by decide +kernel
theorem part3234 : scan (.fork 59 deck) 1 7 6 f3234 3 588 984 = true := by decide +kernel
theorem part3235 : scan (.fork 59 deck) 1 7 6 f3235 3 688 985 = true := by decide +kernel
theorem part3238 : scan (.fork 59 deck) 1 7 6 f3238 3 988 988 = true := by decide +kernel
theorem part3240 : scan (.fork 59 deck) 1 7 6 f3240 3 1188 990 = true := by decide +kernel
theorem part3241 : scan (.fork 59 deck) 1 7 6 f3241 3 1288 991 = true := by decide +kernel
theorem part61602 : scan (.fork 59 deck) 1 7 5 f61602 4 5388 9924 = true := by decide +kernel
theorem part61604 : scan (.fork 59 deck) 1 7 5 f61604 4 7388 9926 = true := by decide +kernel
theorem part61606 : scan (.fork 59 deck) 1 7 5 f61606 4 9388 9928 = true := by decide +kernel
theorem part61608 : scan (.fork 59 deck) 1 7 5 f61608 4 11388 9930 = true := by decide +kernel
theorem part61610 : scan (.fork 59 deck) 1 7 5 f61610 4 13388 9932 = true := by decide +kernel
theorem part61612 : scan (.fork 59 deck) 1 7 5 f61612 4 15388 9934 = true := by decide +kernel
theorem part3242 : scan (.fork 59 deck) 1 7 6 f3242 3 1388 992 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61602
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61604
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61608
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61610
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61612
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3243 : scan (.fork 59 deck) 1 7 6 f3243 3 1488 993 = true := by decide +kernel
theorem part61640 : scan (.fork 59 deck) 1 7 5 f61640 4 5588 9944 = true := by decide +kernel
theorem part61642 : scan (.fork 59 deck) 1 7 5 f61642 4 7588 9946 = true := by decide +kernel
theorem part61643 : scan (.fork 59 deck) 1 7 5 f61643 4 8588 9947 = true := by decide +kernel
theorem part61644 : scan (.fork 59 deck) 1 7 5 f61644 4 9588 9948 = true := by decide +kernel
theorem part61646 : scan (.fork 59 deck) 1 7 5 f61646 4 11588 9950 = true := by decide +kernel
theorem part61647 : scan (.fork 59 deck) 1 7 5 f61647 4 12588 9951 = true := by decide +kernel
theorem part61648 : scan (.fork 59 deck) 1 7 5 f61648 4 13588 9952 = true := by decide +kernel
theorem part61650 : scan (.fork 59 deck) 1 7 5 f61650 4 15588 9954 = true := by decide +kernel
theorem part61652 : scan (.fork 59 deck) 1 7 5 f61652 4 17588 9956 = true := by decide +kernel
theorem part61653 : scan (.fork 59 deck) 1 7 5 f61653 4 18588 9957 = true := by decide +kernel
theorem part61654 : scan (.fork 59 deck) 1 7 5 f61654 4 19588 9958 = true := by decide +kernel
theorem part3244 : scan (.fork 59 deck) 1 7 6 f3244 3 1588 994 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61640
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61642
  · apply takeCell
    · decide +kernel
    · exact part61643
  · apply takeCell
    · decide +kernel
    · exact part61644
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61646
  · apply takeCell
    · decide +kernel
    · exact part61647
  · apply takeCell
    · decide +kernel
    · exact part61648
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61650
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61652
  · apply takeCell
    · decide +kernel
    · exact part61653
  · apply takeCell
    · decide +kernel
    · exact part61654

theorem part3246 : scan (.fork 59 deck) 1 7 6 f3246 3 1788 996 = true := by decide +kernel
theorem part3248 : scan (.fork 59 deck) 1 7 6 f3248 3 1988 998 = true := by decide +kernel
theorem part170 : scan (.fork 59 deck) 1 7 7 f170 2 188 98 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3230
  · apply takeCell
    · decide +kernel
    · exact part3231
  · apply takeCell
    · decide +kernel
    · exact part3232
  · apply takeCell
    · decide +kernel
    · exact part3233
  · apply takeCell
    · decide +kernel
    · exact part3234
  · apply takeCell
    · decide +kernel
    · exact part3235
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3238
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3240
  · apply takeCell
    · decide +kernel
    · exact part3241
  · apply takeCell
    · decide +kernel
    · exact part3242
  · apply takeCell
    · decide +kernel
    · exact part3243
  · apply takeCell
    · decide +kernel
    · exact part3244
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3246
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3248

theorem part8 : scan (.fork 59 deck) 1 7 8 f8 1 8 8 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part152
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part156
  · apply takeCell
    · decide +kernel
    · exact part157
  · apply takeCell
    · decide +kernel
    · exact part158
  · apply takeCell
    · decide +kernel
    · exact part159
  · apply takeCell
    · decide +kernel
    · exact part160
  · apply takeCell
    · decide +kernel
    · exact part161
  · apply takeCell
    · decide +kernel
    · exact part162
  · apply takeCell
    · decide +kernel
    · exact part163
  · apply takeCell
    · decide +kernel
    · exact part164
  · apply takeCell
    · decide +kernel
    · exact part165
  · apply takeCell
    · decide +kernel
    · exact part166
  · apply takeCell
    · decide +kernel
    · exact part167
  · apply takeCell
    · decide +kernel
    · exact part168
  · apply takeCell
    · decide +kernel
    · exact part169
  · apply takeCell
    · decide +kernel
    · exact part170

end FourPhase.Prefix.Numeric.CardsSeven
