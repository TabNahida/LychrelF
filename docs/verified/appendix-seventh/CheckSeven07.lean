import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part2536 : scan (.fork 59 deck) 1 7 6 f2536 3 907 709 = true := by decide +kernel
theorem part48340 : scan (.fork 59 deck) 1 7 5 f48340 4 5707 7174 = true := by decide +kernel
theorem part48344 : scan (.fork 59 deck) 1 7 5 f48344 4 9707 7178 = true := by decide +kernel
theorem part48345 : scan (.fork 59 deck) 1 7 5 f48345 4 10707 7179 = true := by decide +kernel
theorem part48346 : scan (.fork 59 deck) 1 7 5 f48346 4 11707 7180 = true := by decide +kernel
theorem part48347 : scan (.fork 59 deck) 1 7 5 f48347 4 12707 7181 = true := by decide +kernel
theorem part48350 : scan (.fork 59 deck) 1 7 5 f48350 4 15707 7184 = true := by decide +kernel
theorem part48351 : scan (.fork 59 deck) 1 7 5 f48351 4 16707 7185 = true := by decide +kernel
theorem part48352 : scan (.fork 59 deck) 1 7 5 f48352 4 17707 7186 = true := by decide +kernel
theorem part48353 : scan (.fork 59 deck) 1 7 5 f48353 4 18707 7187 = true := by decide +kernel
theorem part48354 : scan (.fork 59 deck) 1 7 5 f48354 4 19707 7188 = true := by decide +kernel
theorem part2544 : scan (.fork 59 deck) 1 7 6 f2544 3 1707 717 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48340
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48344
  · apply takeCell
    · decide +kernel
    · exact part48345
  · apply takeCell
    · decide +kernel
    · exact part48346
  · apply takeCell
    · decide +kernel
    · exact part48347
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48350
  · apply takeCell
    · decide +kernel
    · exact part48351
  · apply takeCell
    · decide +kernel
    · exact part48352
  · apply takeCell
    · decide +kernel
    · exact part48353
  · apply takeCell
    · decide +kernel
    · exact part48354

theorem part2545 : scan (.fork 59 deck) 1 7 6 f2545 3 1807 718 = true := by decide +kernel
theorem part133 : scan (.fork 59 deck) 1 7 7 f133 2 7 70 = true := by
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
    · exact part2536
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2544
  · apply takeCell
    · decide +kernel
    · exact part2545

theorem part2546 : scan (.fork 59 deck) 1 7 6 f2546 3 17 710 = true := by decide +kernel
theorem part48399 : scan (.fork 59 deck) 1 7 5 f48399 4 6117 7116 = true := by decide +kernel
theorem part48400 : scan (.fork 59 deck) 1 7 5 f48400 4 7117 7117 = true := by decide +kernel
theorem part48402 : scan (.fork 59 deck) 1 7 5 f48402 4 9117 7119 = true := by decide +kernel
theorem part48404 : scan (.fork 59 deck) 1 7 5 f48404 4 11117 7121 = true := by decide +kernel
theorem part48405 : scan (.fork 59 deck) 1 7 5 f48405 4 12117 7122 = true := by decide +kernel
theorem part48406 : scan (.fork 59 deck) 1 7 5 f48406 4 13117 7123 = true := by decide +kernel
theorem part48410 : scan (.fork 59 deck) 1 7 5 f48410 4 17117 7127 = true := by decide +kernel
theorem part2547 : scan (.fork 59 deck) 1 7 6 f2547 3 117 711 = true := by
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
    · exact part48399
  · apply takeCell
    · decide +kernel
    · exact part48400
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48402
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48404
  · apply takeCell
    · decide +kernel
    · exact part48405
  · apply takeCell
    · decide +kernel
    · exact part48406
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48410
  · decide +kernel

theorem part48412 : scan (.fork 59 deck) 1 7 5 f48412 4 217 7120 = true := by decide +kernel
theorem part48413 : scan (.fork 59 deck) 1 7 5 f48413 4 1217 7121 = true := by decide +kernel
theorem part48414 : scan (.fork 59 deck) 1 7 5 f48414 4 2217 7122 = true := by decide +kernel
theorem part48415 : scan (.fork 59 deck) 1 7 5 f48415 4 3217 7123 = true := by decide +kernel
theorem part48416 : scan (.fork 59 deck) 1 7 5 f48416 4 4217 7124 = true := by decide +kernel
theorem part48418 : scan (.fork 59 deck) 1 7 5 f48418 4 6217 7126 = true := by decide +kernel
theorem part48419 : scan (.fork 59 deck) 1 7 5 f48419 4 7217 7127 = true := by decide +kernel
theorem part2548 : scan (.fork 59 deck) 1 7 6 f2548 3 217 712 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part48412
  · apply takeCell
    · decide +kernel
    · exact part48413
  · apply takeCell
    · decide +kernel
    · exact part48414
  · apply takeCell
    · decide +kernel
    · exact part48415
  · apply takeCell
    · decide +kernel
    · exact part48416
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48418
  · apply takeCell
    · decide +kernel
    · exact part48419
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part920360 : scan (.fork 59 deck) 1 7 4 f920360 5 9317 71390 = true := by decide +kernel
theorem part920362 : scan (.fork 59 deck) 1 7 4 f920362 5 29317 71392 = true := by decide +kernel
theorem part920363 : scan (.fork 59 deck) 1 7 4 f920363 5 39317 71393 = true := by decide +kernel
theorem part920364 : scan (.fork 59 deck) 1 7 4 f920364 5 49317 71394 = true := by decide +kernel
theorem part920365 : scan (.fork 59 deck) 1 7 4 f920365 5 59317 71395 = true := by decide +kernel
theorem part920367 : scan (.fork 59 deck) 1 7 4 f920367 5 79317 71397 = true := by decide +kernel
theorem part920369 : scan (.fork 59 deck) 1 7 4 f920369 5 99317 71399 = true := by decide +kernel
theorem part920371 : scan (.fork 59 deck) 1 7 4 f920371 5 119317 71401 = true := by decide +kernel
theorem part920373 : scan (.fork 59 deck) 1 7 4 f920373 5 139317 71403 = true := by decide +kernel
theorem part48440 : scan (.fork 59 deck) 1 7 5 f48440 4 9317 7139 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part920360
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part920362
  · apply takeCell
    · decide +kernel
    · exact part920363
  · apply takeCell
    · decide +kernel
    · exact part920364
  · apply takeCell
    · decide +kernel
    · exact part920365
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part920367
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part920369
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part920371
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part920373
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part48441 : scan (.fork 59 deck) 1 7 5 f48441 4 10317 7140 = true := by decide +kernel
theorem part48442 : scan (.fork 59 deck) 1 7 5 f48442 4 11317 7141 = true := by decide +kernel
theorem part48446 : scan (.fork 59 deck) 1 7 5 f48446 4 15317 7145 = true := by decide +kernel
theorem part48447 : scan (.fork 59 deck) 1 7 5 f48447 4 16317 7146 = true := by decide +kernel
theorem part48448 : scan (.fork 59 deck) 1 7 5 f48448 4 17317 7147 = true := by decide +kernel
theorem part48449 : scan (.fork 59 deck) 1 7 5 f48449 4 18317 7148 = true := by decide +kernel
theorem part2549 : scan (.fork 59 deck) 1 7 6 f2549 3 317 713 = true := by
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
    · exact part48440
  · apply takeCell
    · decide +kernel
    · exact part48441
  · apply takeCell
    · decide +kernel
    · exact part48442
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48446
  · apply takeCell
    · decide +kernel
    · exact part48447
  · apply takeCell
    · decide +kernel
    · exact part48448
  · apply takeCell
    · decide +kernel
    · exact part48449

theorem part48450 : scan (.fork 59 deck) 1 7 5 f48450 4 417 7140 = true := by decide +kernel
theorem part48451 : scan (.fork 59 deck) 1 7 5 f48451 4 1417 7141 = true := by decide +kernel
theorem part48452 : scan (.fork 59 deck) 1 7 5 f48452 4 2417 7142 = true := by decide +kernel
theorem part48453 : scan (.fork 59 deck) 1 7 5 f48453 4 3417 7143 = true := by decide +kernel
theorem part920627 : scan (.fork 59 deck) 1 7 4 f920627 5 14417 71441 = true := by decide +kernel
theorem part920628 : scan (.fork 59 deck) 1 7 4 f920628 5 24417 71442 = true := by decide +kernel
theorem part920632 : scan (.fork 59 deck) 1 7 4 f920632 5 64417 71446 = true := by decide +kernel
theorem part920634 : scan (.fork 59 deck) 1 7 4 f920634 5 84417 71448 = true := by decide +kernel
theorem part48454 : scan (.fork 59 deck) 1 7 5 f48454 4 4417 7144 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part920627
  · apply takeCell
    · decide +kernel
    · exact part920628
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part920632
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part920634
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part48455 : scan (.fork 59 deck) 1 7 5 f48455 4 5417 7145 = true := by decide +kernel
theorem part48456 : scan (.fork 59 deck) 1 7 5 f48456 4 6417 7146 = true := by decide +kernel
theorem part48458 : scan (.fork 59 deck) 1 7 5 f48458 4 8417 7148 = true := by decide +kernel
theorem part2550 : scan (.fork 59 deck) 1 7 6 f2550 3 417 714 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part48450
  · apply takeCell
    · decide +kernel
    · exact part48451
  · apply takeCell
    · decide +kernel
    · exact part48452
  · apply takeCell
    · decide +kernel
    · exact part48453
  · apply takeCell
    · decide +kernel
    · exact part48454
  · apply takeCell
    · decide +kernel
    · exact part48455
  · apply takeCell
    · decide +kernel
    · exact part48456
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48458
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part48478 : scan (.fork 59 deck) 1 7 5 f48478 4 9517 7159 = true := by decide +kernel
theorem part48482 : scan (.fork 59 deck) 1 7 5 f48482 4 13517 7163 = true := by decide +kernel
theorem part48483 : scan (.fork 59 deck) 1 7 5 f48483 4 14517 7164 = true := by decide +kernel
theorem part48486 : scan (.fork 59 deck) 1 7 5 f48486 4 17517 7167 = true := by decide +kernel
theorem part48487 : scan (.fork 59 deck) 1 7 5 f48487 4 18517 7168 = true := by decide +kernel
theorem part2551 : scan (.fork 59 deck) 1 7 6 f2551 3 517 715 = true := by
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
    · exact part48478
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48482
  · apply takeCell
    · decide +kernel
    · exact part48483
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48486
  · apply takeCell
    · decide +kernel
    · exact part48487

theorem part48488 : scan (.fork 59 deck) 1 7 5 f48488 4 617 7160 = true := by decide +kernel
theorem part48490 : scan (.fork 59 deck) 1 7 5 f48490 4 2617 7162 = true := by decide +kernel
theorem part48493 : scan (.fork 59 deck) 1 7 5 f48493 4 5617 7165 = true := by decide +kernel
theorem part48494 : scan (.fork 59 deck) 1 7 5 f48494 4 6617 7166 = true := by decide +kernel
theorem part48495 : scan (.fork 59 deck) 1 7 5 f48495 4 7617 7167 = true := by decide +kernel
theorem part48496 : scan (.fork 59 deck) 1 7 5 f48496 4 8617 7168 = true := by decide +kernel
theorem part48498 : scan (.fork 59 deck) 1 7 5 f48498 4 10617 7170 = true := by decide +kernel
theorem part2552 : scan (.fork 59 deck) 1 7 6 f2552 3 617 716 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part48488
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48490
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48493
  · apply takeCell
    · decide +kernel
    · exact part48494
  · apply takeCell
    · decide +kernel
    · exact part48495
  · apply takeCell
    · decide +kernel
    · exact part48496
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48498
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part48516 : scan (.fork 59 deck) 1 7 5 f48516 4 9717 7179 = true := by decide +kernel
theorem part48520 : scan (.fork 59 deck) 1 7 5 f48520 4 13717 7183 = true := by decide +kernel
theorem part921922 : scan (.fork 59 deck) 1 7 4 f921922 5 55717 71854 = true := by decide +kernel
theorem part921923 : scan (.fork 59 deck) 1 7 4 f921923 5 65717 71855 = true := by decide +kernel
theorem part921924 : scan (.fork 59 deck) 1 7 4 f921924 5 75717 71856 = true := by decide +kernel
theorem part921926 : scan (.fork 59 deck) 1 7 4 f921926 5 95717 71858 = true := by decide +kernel
theorem part921927 : scan (.fork 59 deck) 1 7 4 f921927 5 105717 71859 = true := by decide +kernel
theorem part921935 : scan (.fork 59 deck) 1 7 4 f921935 5 185717 71867 = true := by decide +kernel
theorem part48522 : scan (.fork 59 deck) 1 7 5 f48522 4 15717 7185 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part921922
  · apply takeCell
    · decide +kernel
    · exact part921923
  · apply takeCell
    · decide +kernel
    · exact part921924
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part921926
  · apply takeCell
    · decide +kernel
    · exact part921927
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part921935
  · decide +kernel

theorem part48523 : scan (.fork 59 deck) 1 7 5 f48523 4 16717 7186 = true := by decide +kernel
theorem part48524 : scan (.fork 59 deck) 1 7 5 f48524 4 17717 7187 = true := by decide +kernel
theorem part48525 : scan (.fork 59 deck) 1 7 5 f48525 4 18717 7188 = true := by decide +kernel
theorem part2553 : scan (.fork 59 deck) 1 7 6 f2553 3 717 717 = true := by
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
    · exact part48516
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48522
  · apply takeCell
    · decide +kernel
    · exact part48523
  · apply takeCell
    · decide +kernel
    · exact part48524
  · apply takeCell
    · decide +kernel
    · exact part48525

theorem part48526 : scan (.fork 59 deck) 1 7 5 f48526 4 817 7180 = true := by decide +kernel
theorem part48527 : scan (.fork 59 deck) 1 7 5 f48527 4 1817 7181 = true := by decide +kernel
theorem part48528 : scan (.fork 59 deck) 1 7 5 f48528 4 2817 7182 = true := by decide +kernel
theorem part48529 : scan (.fork 59 deck) 1 7 5 f48529 4 3817 7183 = true := by decide +kernel
theorem part922071 : scan (.fork 59 deck) 1 7 4 f922071 5 14817 71841 = true := by decide +kernel
theorem part922072 : scan (.fork 59 deck) 1 7 4 f922072 5 24817 71842 = true := by decide +kernel
theorem part922074 : scan (.fork 59 deck) 1 7 4 f922074 5 44817 71844 = true := by decide +kernel
theorem part922075 : scan (.fork 59 deck) 1 7 4 f922075 5 54817 71845 = true := by decide +kernel
theorem part922076 : scan (.fork 59 deck) 1 7 4 f922076 5 64817 71846 = true := by decide +kernel
theorem part922078 : scan (.fork 59 deck) 1 7 4 f922078 5 84817 71848 = true := by decide +kernel
theorem part922080 : scan (.fork 59 deck) 1 7 4 f922080 5 104817 71850 = true := by decide +kernel
theorem part48530 : scan (.fork 59 deck) 1 7 5 f48530 4 4817 7184 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part922071
  · apply takeCell
    · decide +kernel
    · exact part922072
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part922074
  · apply takeCell
    · decide +kernel
    · exact part922075
  · apply takeCell
    · decide +kernel
    · exact part922076
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part922078
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part922080
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part48531 : scan (.fork 59 deck) 1 7 5 f48531 4 5817 7185 = true := by decide +kernel
theorem part48532 : scan (.fork 59 deck) 1 7 5 f48532 4 6817 7186 = true := by decide +kernel
theorem part48533 : scan (.fork 59 deck) 1 7 5 f48533 4 7817 7187 = true := by decide +kernel
theorem part48534 : scan (.fork 59 deck) 1 7 5 f48534 4 8817 7188 = true := by decide +kernel
theorem part48535 : scan (.fork 59 deck) 1 7 5 f48535 4 9817 7189 = true := by decide +kernel
theorem part48536 : scan (.fork 59 deck) 1 7 5 f48536 4 10817 7190 = true := by decide +kernel
theorem part48537 : scan (.fork 59 deck) 1 7 5 f48537 4 11817 7191 = true := by decide +kernel
theorem part48538 : scan (.fork 59 deck) 1 7 5 f48538 4 12817 7192 = true := by decide +kernel
theorem part2554 : scan (.fork 59 deck) 1 7 6 f2554 3 817 718 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part48526
  · apply takeCell
    · decide +kernel
    · exact part48527
  · apply takeCell
    · decide +kernel
    · exact part48528
  · apply takeCell
    · decide +kernel
    · exact part48529
  · apply takeCell
    · decide +kernel
    · exact part48530
  · apply takeCell
    · decide +kernel
    · exact part48531
  · apply takeCell
    · decide +kernel
    · exact part48532
  · apply takeCell
    · decide +kernel
    · exact part48533
  · apply takeCell
    · decide +kernel
    · exact part48534
  · apply takeCell
    · decide +kernel
    · exact part48535
  · apply takeCell
    · decide +kernel
    · exact part48536
  · apply takeCell
    · decide +kernel
    · exact part48537
  · apply takeCell
    · decide +kernel
    · exact part48538
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2555 : scan (.fork 59 deck) 1 7 6 f2555 3 917 719 = true := by decide +kernel
theorem part48564 : scan (.fork 59 deck) 1 7 5 f48564 4 1017 7200 = true := by decide +kernel
theorem part48565 : scan (.fork 59 deck) 1 7 5 f48565 4 2017 7201 = true := by decide +kernel
theorem part48566 : scan (.fork 59 deck) 1 7 5 f48566 4 3017 7202 = true := by decide +kernel
theorem part48569 : scan (.fork 59 deck) 1 7 5 f48569 4 6017 7205 = true := by decide +kernel
theorem part48570 : scan (.fork 59 deck) 1 7 5 f48570 4 7017 7206 = true := by decide +kernel
theorem part48571 : scan (.fork 59 deck) 1 7 5 f48571 4 8017 7207 = true := by decide +kernel
theorem part48573 : scan (.fork 59 deck) 1 7 5 f48573 4 10017 7209 = true := by decide +kernel
theorem part48574 : scan (.fork 59 deck) 1 7 5 f48574 4 11017 7210 = true := by decide +kernel
theorem part48578 : scan (.fork 59 deck) 1 7 5 f48578 4 15017 7214 = true := by decide +kernel
theorem part2556 : scan (.fork 59 deck) 1 7 6 f2556 3 1017 720 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part48564
  · apply takeCell
    · decide +kernel
    · exact part48565
  · apply takeCell
    · decide +kernel
    · exact part48566
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48569
  · apply takeCell
    · decide +kernel
    · exact part48570
  · apply takeCell
    · decide +kernel
    · exact part48571
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48573
  · apply takeCell
    · decide +kernel
    · exact part48574
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48578
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2557 : scan (.fork 59 deck) 1 7 6 f2557 3 1117 721 = true := by decide +kernel
theorem part48603 : scan (.fork 59 deck) 1 7 5 f48603 4 2217 7221 = true := by decide +kernel
theorem part48605 : scan (.fork 59 deck) 1 7 5 f48605 4 4217 7223 = true := by decide +kernel
theorem part48606 : scan (.fork 59 deck) 1 7 5 f48606 4 5217 7224 = true := by decide +kernel
theorem part48607 : scan (.fork 59 deck) 1 7 5 f48607 4 6217 7225 = true := by decide +kernel
theorem part48608 : scan (.fork 59 deck) 1 7 5 f48608 4 7217 7226 = true := by decide +kernel
theorem part48609 : scan (.fork 59 deck) 1 7 5 f48609 4 8217 7227 = true := by decide +kernel
theorem part48610 : scan (.fork 59 deck) 1 7 5 f48610 4 9217 7228 = true := by decide +kernel
theorem part48616 : scan (.fork 59 deck) 1 7 5 f48616 4 15217 7234 = true := by decide +kernel
theorem part48618 : scan (.fork 59 deck) 1 7 5 f48618 4 17217 7236 = true := by decide +kernel
theorem part2558 : scan (.fork 59 deck) 1 7 6 f2558 3 1217 722 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48603
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48605
  · apply takeCell
    · decide +kernel
    · exact part48606
  · apply takeCell
    · decide +kernel
    · exact part48607
  · apply takeCell
    · decide +kernel
    · exact part48608
  · apply takeCell
    · decide +kernel
    · exact part48609
  · apply takeCell
    · decide +kernel
    · exact part48610
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48616
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48618
  · decide +kernel
  · decide +kernel

theorem part48644 : scan (.fork 59 deck) 1 7 5 f48644 4 5417 7244 = true := by decide +kernel
theorem part48653 : scan (.fork 59 deck) 1 7 5 f48653 4 14417 7253 = true := by decide +kernel
theorem part48658 : scan (.fork 59 deck) 1 7 5 f48658 4 19417 7258 = true := by decide +kernel
theorem part2560 : scan (.fork 59 deck) 1 7 6 f2560 3 1417 724 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48644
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
    · exact part48653
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48658

theorem part134 : scan (.fork 59 deck) 1 7 7 f134 2 17 71 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2546
  · apply takeCell
    · decide +kernel
    · exact part2547
  · apply takeCell
    · decide +kernel
    · exact part2548
  · apply takeCell
    · decide +kernel
    · exact part2549
  · apply takeCell
    · decide +kernel
    · exact part2550
  · apply takeCell
    · decide +kernel
    · exact part2551
  · apply takeCell
    · decide +kernel
    · exact part2552
  · apply takeCell
    · decide +kernel
    · exact part2553
  · apply takeCell
    · decide +kernel
    · exact part2554
  · apply takeCell
    · decide +kernel
    · exact part2555
  · apply takeCell
    · decide +kernel
    · exact part2556
  · apply takeCell
    · decide +kernel
    · exact part2557
  · apply takeCell
    · decide +kernel
    · exact part2558
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2560
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2574 : scan (.fork 59 deck) 1 7 6 f2574 3 927 729 = true := by decide +kernel
theorem part2581 : scan (.fork 59 deck) 1 7 6 f2581 3 1627 736 = true := by decide +kernel
theorem part2582 : scan (.fork 59 deck) 1 7 6 f2582 3 1727 737 = true := by decide +kernel
theorem part2583 : scan (.fork 59 deck) 1 7 6 f2583 3 1827 738 = true := by decide +kernel
theorem part135 : scan (.fork 59 deck) 1 7 7 f135 2 27 72 = true := by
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
    · exact part2574
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2581
  · apply takeCell
    · decide +kernel
    · exact part2582
  · apply takeCell
    · decide +kernel
    · exact part2583

theorem part2584 : scan (.fork 59 deck) 1 7 6 f2584 3 37 730 = true := by decide +kernel
theorem part2586 : scan (.fork 59 deck) 1 7 6 f2586 3 237 732 = true := by decide +kernel
theorem part2587 : scan (.fork 59 deck) 1 7 6 f2587 3 337 733 = true := by decide +kernel
theorem part2588 : scan (.fork 59 deck) 1 7 6 f2588 3 437 734 = true := by decide +kernel
theorem part2590 : scan (.fork 59 deck) 1 7 6 f2590 3 637 736 = true := by decide +kernel
theorem part2592 : scan (.fork 59 deck) 1 7 6 f2592 3 837 738 = true := by decide +kernel
theorem part2598 : scan (.fork 59 deck) 1 7 6 f2598 3 1437 744 = true := by decide +kernel
theorem part136 : scan (.fork 59 deck) 1 7 7 f136 2 37 73 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2584
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2586
  · apply takeCell
    · decide +kernel
    · exact part2587
  · apply takeCell
    · decide +kernel
    · exact part2588
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2590
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2592
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2598
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part137 : scan (.fork 59 deck) 1 7 7 f137 2 47 74 = true := by decide +kernel
theorem part2623 : scan (.fork 59 deck) 1 7 6 f2623 3 157 751 = true := by decide +kernel
theorem part2624 : scan (.fork 59 deck) 1 7 6 f2624 3 257 752 = true := by decide +kernel
theorem part2625 : scan (.fork 59 deck) 1 7 6 f2625 3 357 753 = true := by decide +kernel
theorem part49933 : scan (.fork 59 deck) 1 7 5 f49933 4 1657 7561 = true := by decide +kernel
theorem part49934 : scan (.fork 59 deck) 1 7 5 f49934 4 2657 7562 = true := by decide +kernel
theorem part49936 : scan (.fork 59 deck) 1 7 5 f49936 4 4657 7564 = true := by decide +kernel
theorem part49938 : scan (.fork 59 deck) 1 7 5 f49938 4 6657 7566 = true := by decide +kernel
theorem part2628 : scan (.fork 59 deck) 1 7 6 f2628 3 657 756 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part49933
  · apply takeCell
    · decide +kernel
    · exact part49934
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part49936
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part49938
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2629 : scan (.fork 59 deck) 1 7 6 f2629 3 757 757 = true := by decide +kernel
theorem part2630 : scan (.fork 59 deck) 1 7 6 f2630 3 857 758 = true := by decide +kernel
theorem part49998 : scan (.fork 59 deck) 1 7 5 f49998 4 9957 7599 = true := by decide +kernel
theorem part50002 : scan (.fork 59 deck) 1 7 5 f50002 4 13957 7603 = true := by decide +kernel
theorem part50004 : scan (.fork 59 deck) 1 7 5 f50004 4 15957 7605 = true := by decide +kernel
theorem part50006 : scan (.fork 59 deck) 1 7 5 f50006 4 17957 7607 = true := by decide +kernel
theorem part50007 : scan (.fork 59 deck) 1 7 5 f50007 4 18957 7608 = true := by decide +kernel
theorem part2631 : scan (.fork 59 deck) 1 7 6 f2631 3 957 759 = true := by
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
    · exact part49998
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50004
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50006
  · apply takeCell
    · decide +kernel
    · exact part50007

theorem part50010 : scan (.fork 59 deck) 1 7 5 f50010 4 3057 7602 = true := by decide +kernel
theorem part50011 : scan (.fork 59 deck) 1 7 5 f50011 4 4057 7603 = true := by decide +kernel
theorem part50012 : scan (.fork 59 deck) 1 7 5 f50012 4 5057 7604 = true := by decide +kernel
theorem part50013 : scan (.fork 59 deck) 1 7 5 f50013 4 6057 7605 = true := by decide +kernel
theorem part50014 : scan (.fork 59 deck) 1 7 5 f50014 4 7057 7606 = true := by decide +kernel
theorem part50015 : scan (.fork 59 deck) 1 7 5 f50015 4 8057 7607 = true := by decide +kernel
theorem part50016 : scan (.fork 59 deck) 1 7 5 f50016 4 9057 7608 = true := by decide +kernel
theorem part50018 : scan (.fork 59 deck) 1 7 5 f50018 4 11057 7610 = true := by decide +kernel
theorem part2632 : scan (.fork 59 deck) 1 7 6 f2632 3 1057 760 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50010
  · apply takeCell
    · decide +kernel
    · exact part50011
  · apply takeCell
    · decide +kernel
    · exact part50012
  · apply takeCell
    · decide +kernel
    · exact part50013
  · apply takeCell
    · decide +kernel
    · exact part50014
  · apply takeCell
    · decide +kernel
    · exact part50015
  · apply takeCell
    · decide +kernel
    · exact part50016
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50018
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part50036 : scan (.fork 59 deck) 1 7 5 f50036 4 10157 7619 = true := by decide +kernel
theorem part50039 : scan (.fork 59 deck) 1 7 5 f50039 4 13157 7622 = true := by decide +kernel
theorem part50042 : scan (.fork 59 deck) 1 7 5 f50042 4 16157 7625 = true := by decide +kernel
theorem part50043 : scan (.fork 59 deck) 1 7 5 f50043 4 17157 7626 = true := by decide +kernel
theorem part50044 : scan (.fork 59 deck) 1 7 5 f50044 4 18157 7627 = true := by decide +kernel
theorem part50045 : scan (.fork 59 deck) 1 7 5 f50045 4 19157 7628 = true := by decide +kernel
theorem part2633 : scan (.fork 59 deck) 1 7 6 f2633 3 1157 761 = true := by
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
    · exact part50036
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50039
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50042
  · apply takeCell
    · decide +kernel
    · exact part50043
  · apply takeCell
    · decide +kernel
    · exact part50044
  · apply takeCell
    · decide +kernel
    · exact part50045

theorem part50046 : scan (.fork 59 deck) 1 7 5 f50046 4 1257 7620 = true := by decide +kernel
theorem part50047 : scan (.fork 59 deck) 1 7 5 f50047 4 2257 7621 = true := by decide +kernel
theorem part50048 : scan (.fork 59 deck) 1 7 5 f50048 4 3257 7622 = true := by decide +kernel
theorem part50050 : scan (.fork 59 deck) 1 7 5 f50050 4 5257 7624 = true := by decide +kernel
theorem part50051 : scan (.fork 59 deck) 1 7 5 f50051 4 6257 7625 = true := by decide +kernel
theorem part50052 : scan (.fork 59 deck) 1 7 5 f50052 4 7257 7626 = true := by decide +kernel
theorem part50055 : scan (.fork 59 deck) 1 7 5 f50055 4 10257 7629 = true := by decide +kernel
theorem part50056 : scan (.fork 59 deck) 1 7 5 f50056 4 11257 7630 = true := by decide +kernel
theorem part50058 : scan (.fork 59 deck) 1 7 5 f50058 4 13257 7632 = true := by decide +kernel
theorem part2634 : scan (.fork 59 deck) 1 7 6 f2634 3 1257 762 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part50046
  · apply takeCell
    · decide +kernel
    · exact part50047
  · apply takeCell
    · decide +kernel
    · exact part50048
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50050
  · apply takeCell
    · decide +kernel
    · exact part50051
  · apply takeCell
    · decide +kernel
    · exact part50052
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50055
  · apply takeCell
    · decide +kernel
    · exact part50056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50058
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2636 : scan (.fork 59 deck) 1 7 6 f2636 3 1457 764 = true := by decide +kernel
theorem part2637 : scan (.fork 59 deck) 1 7 6 f2637 3 1557 765 = true := by decide +kernel
theorem part2638 : scan (.fork 59 deck) 1 7 6 f2638 3 1657 766 = true := by decide +kernel
theorem part50165 : scan (.fork 59 deck) 1 7 5 f50165 4 6857 7685 = true := by decide +kernel
theorem part50169 : scan (.fork 59 deck) 1 7 5 f50169 4 10857 7689 = true := by decide +kernel
theorem part50170 : scan (.fork 59 deck) 1 7 5 f50170 4 11857 7690 = true := by decide +kernel
theorem part50174 : scan (.fork 59 deck) 1 7 5 f50174 4 15857 7694 = true := by decide +kernel
theorem part50178 : scan (.fork 59 deck) 1 7 5 f50178 4 19857 7698 = true := by decide +kernel
theorem part2640 : scan (.fork 59 deck) 1 7 6 f2640 3 1857 768 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50165
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50169
  · apply takeCell
    · decide +kernel
    · exact part50170
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50174
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part50178

theorem part138 : scan (.fork 59 deck) 1 7 7 f138 2 57 75 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2623
  · apply takeCell
    · decide +kernel
    · exact part2624
  · apply takeCell
    · decide +kernel
    · exact part2625
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2628
  · apply takeCell
    · decide +kernel
    · exact part2629
  · apply takeCell
    · decide +kernel
    · exact part2630
  · apply takeCell
    · decide +kernel
    · exact part2631
  · apply takeCell
    · decide +kernel
    · exact part2632
  · apply takeCell
    · decide +kernel
    · exact part2633
  · apply takeCell
    · decide +kernel
    · exact part2634
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2636
  · apply takeCell
    · decide +kernel
    · exact part2637
  · apply takeCell
    · decide +kernel
    · exact part2638
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2640

theorem part139 : scan (.fork 59 deck) 1 7 7 f139 2 67 76 = true := by decide +kernel
theorem part140 : scan (.fork 59 deck) 1 7 7 f140 2 77 77 = true := by decide +kernel
theorem part141 : scan (.fork 59 deck) 1 7 7 f141 2 87 78 = true := by decide +kernel
theorem part2698 : scan (.fork 59 deck) 1 7 6 f2698 3 97 790 = true := by decide +kernel
theorem part2699 : scan (.fork 59 deck) 1 7 6 f2699 3 197 791 = true := by decide +kernel
theorem part2700 : scan (.fork 59 deck) 1 7 6 f2700 3 297 792 = true := by decide +kernel
theorem part2701 : scan (.fork 59 deck) 1 7 6 f2701 3 397 793 = true := by decide +kernel
theorem part2702 : scan (.fork 59 deck) 1 7 6 f2702 3 497 794 = true := by decide +kernel
theorem part51357 : scan (.fork 59 deck) 1 7 5 f51357 4 597 7950 = true := by decide +kernel
theorem part51359 : scan (.fork 59 deck) 1 7 5 f51359 4 2597 7952 = true := by decide +kernel
theorem part51361 : scan (.fork 59 deck) 1 7 5 f51361 4 4597 7954 = true := by decide +kernel
theorem part51362 : scan (.fork 59 deck) 1 7 5 f51362 4 5597 7955 = true := by decide +kernel
theorem part51363 : scan (.fork 59 deck) 1 7 5 f51363 4 6597 7956 = true := by decide +kernel
theorem part51364 : scan (.fork 59 deck) 1 7 5 f51364 4 7597 7957 = true := by decide +kernel
theorem part51365 : scan (.fork 59 deck) 1 7 5 f51365 4 8597 7958 = true := by decide +kernel
theorem part51366 : scan (.fork 59 deck) 1 7 5 f51366 4 9597 7959 = true := by decide +kernel
theorem part51368 : scan (.fork 59 deck) 1 7 5 f51368 4 11597 7961 = true := by decide +kernel
theorem part2703 : scan (.fork 59 deck) 1 7 6 f2703 3 597 795 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part51357
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51359
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51361
  · apply takeCell
    · decide +kernel
    · exact part51362
  · apply takeCell
    · decide +kernel
    · exact part51363
  · apply takeCell
    · decide +kernel
    · exact part51364
  · apply takeCell
    · decide +kernel
    · exact part51365
  · apply takeCell
    · decide +kernel
    · exact part51366
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51368
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2704 : scan (.fork 59 deck) 1 7 6 f2704 3 697 796 = true := by decide +kernel
theorem part51395 : scan (.fork 59 deck) 1 7 5 f51395 4 797 7970 = true := by decide +kernel
theorem part51396 : scan (.fork 59 deck) 1 7 5 f51396 4 1797 7971 = true := by decide +kernel
theorem part51397 : scan (.fork 59 deck) 1 7 5 f51397 4 2797 7972 = true := by decide +kernel
theorem part51398 : scan (.fork 59 deck) 1 7 5 f51398 4 3797 7973 = true := by decide +kernel
theorem part51399 : scan (.fork 59 deck) 1 7 5 f51399 4 4797 7974 = true := by decide +kernel
theorem part51400 : scan (.fork 59 deck) 1 7 5 f51400 4 5797 7975 = true := by decide +kernel
theorem part51401 : scan (.fork 59 deck) 1 7 5 f51401 4 6797 7976 = true := by decide +kernel
theorem part51403 : scan (.fork 59 deck) 1 7 5 f51403 4 8797 7978 = true := by decide +kernel
theorem part51404 : scan (.fork 59 deck) 1 7 5 f51404 4 9797 7979 = true := by decide +kernel
theorem part51407 : scan (.fork 59 deck) 1 7 5 f51407 4 12797 7982 = true := by decide +kernel
theorem part51408 : scan (.fork 59 deck) 1 7 5 f51408 4 13797 7983 = true := by decide +kernel
theorem part51409 : scan (.fork 59 deck) 1 7 5 f51409 4 14797 7984 = true := by decide +kernel
theorem part2705 : scan (.fork 59 deck) 1 7 6 f2705 3 797 797 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part51395
  · apply takeCell
    · decide +kernel
    · exact part51396
  · apply takeCell
    · decide +kernel
    · exact part51397
  · apply takeCell
    · decide +kernel
    · exact part51398
  · apply takeCell
    · decide +kernel
    · exact part51399
  · apply takeCell
    · decide +kernel
    · exact part51400
  · apply takeCell
    · decide +kernel
    · exact part51401
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51403
  · apply takeCell
    · decide +kernel
    · exact part51404
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51407
  · apply takeCell
    · decide +kernel
    · exact part51408
  · apply takeCell
    · decide +kernel
    · exact part51409
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2706 : scan (.fork 59 deck) 1 7 6 f2706 3 897 798 = true := by decide +kernel
theorem part51433 : scan (.fork 59 deck) 1 7 5 f51433 4 997 7990 = true := by decide +kernel
theorem part51434 : scan (.fork 59 deck) 1 7 5 f51434 4 1997 7991 = true := by decide +kernel
theorem part51435 : scan (.fork 59 deck) 1 7 5 f51435 4 2997 7992 = true := by decide +kernel
theorem part51437 : scan (.fork 59 deck) 1 7 5 f51437 4 4997 7994 = true := by decide +kernel
theorem part51447 : scan (.fork 59 deck) 1 7 5 f51447 4 14997 8004 = true := by decide +kernel
theorem part2707 : scan (.fork 59 deck) 1 7 6 f2707 3 997 799 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part51433
  · apply takeCell
    · decide +kernel
    · exact part51434
  · apply takeCell
    · decide +kernel
    · exact part51435
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51437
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
    · exact part51447
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part51456 : scan (.fork 59 deck) 1 7 5 f51456 4 5097 8004 = true := by decide +kernel
theorem part51459 : scan (.fork 59 deck) 1 7 5 f51459 4 8097 8007 = true := by decide +kernel
theorem part51460 : scan (.fork 59 deck) 1 7 5 f51460 4 9097 8008 = true := by decide +kernel
theorem part51461 : scan (.fork 59 deck) 1 7 5 f51461 4 10097 8009 = true := by decide +kernel
theorem part51463 : scan (.fork 59 deck) 1 7 5 f51463 4 12097 8011 = true := by decide +kernel
theorem part51464 : scan (.fork 59 deck) 1 7 5 f51464 4 13097 8012 = true := by decide +kernel
theorem part51468 : scan (.fork 59 deck) 1 7 5 f51468 4 17097 8016 = true := by decide +kernel
theorem part2708 : scan (.fork 59 deck) 1 7 6 f2708 3 1097 800 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51456
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51459
  · apply takeCell
    · decide +kernel
    · exact part51460
  · apply takeCell
    · decide +kernel
    · exact part51461
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51463
  · apply takeCell
    · decide +kernel
    · exact part51464
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51468
  · decide +kernel
  · decide +kernel

theorem part51472 : scan (.fork 59 deck) 1 7 5 f51472 4 2197 8011 = true := by decide +kernel
theorem part51474 : scan (.fork 59 deck) 1 7 5 f51474 4 4197 8013 = true := by decide +kernel
theorem part51475 : scan (.fork 59 deck) 1 7 5 f51475 4 5197 8014 = true := by decide +kernel
theorem part51476 : scan (.fork 59 deck) 1 7 5 f51476 4 6197 8015 = true := by decide +kernel
theorem part51478 : scan (.fork 59 deck) 1 7 5 f51478 4 8197 8017 = true := by decide +kernel
theorem part51479 : scan (.fork 59 deck) 1 7 5 f51479 4 9197 8018 = true := by decide +kernel
theorem part51480 : scan (.fork 59 deck) 1 7 5 f51480 4 10197 8019 = true := by decide +kernel
theorem part51481 : scan (.fork 59 deck) 1 7 5 f51481 4 11197 8020 = true := by decide +kernel
theorem part51483 : scan (.fork 59 deck) 1 7 5 f51483 4 13197 8022 = true := by decide +kernel
theorem part51488 : scan (.fork 59 deck) 1 7 5 f51488 4 18197 8027 = true := by decide +kernel
theorem part2709 : scan (.fork 59 deck) 1 7 6 f2709 3 1197 801 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51472
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51474
  · apply takeCell
    · decide +kernel
    · exact part51475
  · apply takeCell
    · decide +kernel
    · exact part51476
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51478
  · apply takeCell
    · decide +kernel
    · exact part51479
  · apply takeCell
    · decide +kernel
    · exact part51480
  · apply takeCell
    · decide +kernel
    · exact part51481
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51483
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51488
  · decide +kernel

theorem part142 : scan (.fork 59 deck) 1 7 7 f142 2 97 79 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2698
  · apply takeCell
    · decide +kernel
    · exact part2699
  · apply takeCell
    · decide +kernel
    · exact part2700
  · apply takeCell
    · decide +kernel
    · exact part2701
  · apply takeCell
    · decide +kernel
    · exact part2702
  · apply takeCell
    · decide +kernel
    · exact part2703
  · apply takeCell
    · decide +kernel
    · exact part2704
  · apply takeCell
    · decide +kernel
    · exact part2705
  · apply takeCell
    · decide +kernel
    · exact part2706
  · apply takeCell
    · decide +kernel
    · exact part2707
  · apply takeCell
    · decide +kernel
    · exact part2708
  · apply takeCell
    · decide +kernel
    · exact part2709
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2719 : scan (.fork 59 deck) 1 7 6 f2719 3 307 802 = true := by decide +kernel
theorem part51680 : scan (.fork 59 deck) 1 7 5 f51680 4 407 8030 = true := by decide +kernel
theorem part51683 : scan (.fork 59 deck) 1 7 5 f51683 4 3407 8033 = true := by decide +kernel
theorem part51684 : scan (.fork 59 deck) 1 7 5 f51684 4 4407 8034 = true := by decide +kernel
theorem part51686 : scan (.fork 59 deck) 1 7 5 f51686 4 6407 8036 = true := by decide +kernel
theorem part51688 : scan (.fork 59 deck) 1 7 5 f51688 4 8407 8038 = true := by decide +kernel
theorem part51690 : scan (.fork 59 deck) 1 7 5 f51690 4 10407 8040 = true := by decide +kernel
theorem part2720 : scan (.fork 59 deck) 1 7 6 f2720 3 407 803 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part51680
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51683
  · apply takeCell
    · decide +kernel
    · exact part51684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51686
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51688
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51690
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2721 : scan (.fork 59 deck) 1 7 6 f2721 3 507 804 = true := by decide +kernel
theorem part51720 : scan (.fork 59 deck) 1 7 5 f51720 4 2607 8052 = true := by decide +kernel
theorem part51725 : scan (.fork 59 deck) 1 7 5 f51725 4 7607 8057 = true := by decide +kernel
theorem part51726 : scan (.fork 59 deck) 1 7 5 f51726 4 8607 8058 = true := by decide +kernel
theorem part51727 : scan (.fork 59 deck) 1 7 5 f51727 4 9607 8059 = true := by decide +kernel
theorem part51728 : scan (.fork 59 deck) 1 7 5 f51728 4 10607 8060 = true := by decide +kernel
theorem part51729 : scan (.fork 59 deck) 1 7 5 f51729 4 11607 8061 = true := by decide +kernel
theorem part51730 : scan (.fork 59 deck) 1 7 5 f51730 4 12607 8062 = true := by decide +kernel
theorem part2722 : scan (.fork 59 deck) 1 7 6 f2722 3 607 805 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51720
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part51725
  · apply takeCell
    · decide +kernel
    · exact part51726
  · apply takeCell
    · decide +kernel
    · exact part51727
  · apply takeCell
    · decide +kernel
    · exact part51728
  · apply takeCell
    · decide +kernel
    · exact part51729
  · apply takeCell
    · decide +kernel
    · exact part51730
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2723 : scan (.fork 59 deck) 1 7 6 f2723 3 707 806 = true := by decide +kernel
theorem part2724 : scan (.fork 59 deck) 1 7 6 f2724 3 807 807 = true := by decide +kernel
theorem part2727 : scan (.fork 59 deck) 1 7 6 f2727 3 1107 810 = true := by decide +kernel
theorem part2728 : scan (.fork 59 deck) 1 7 6 f2728 3 1207 811 = true := by decide +kernel
theorem part2729 : scan (.fork 59 deck) 1 7 6 f2729 3 1307 812 = true := by decide +kernel
theorem part143 : scan (.fork 59 deck) 1 7 7 f143 2 107 80 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2719
  · apply takeCell
    · decide +kernel
    · exact part2720
  · apply takeCell
    · decide +kernel
    · exact part2721
  · apply takeCell
    · decide +kernel
    · exact part2722
  · apply takeCell
    · decide +kernel
    · exact part2723
  · apply takeCell
    · decide +kernel
    · exact part2724
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2727
  · apply takeCell
    · decide +kernel
    · exact part2728
  · apply takeCell
    · decide +kernel
    · exact part2729
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2740 : scan (.fork 59 deck) 1 7 6 f2740 3 517 814 = true := by decide +kernel
theorem part2741 : scan (.fork 59 deck) 1 7 6 f2741 3 617 815 = true := by decide +kernel
theorem part52161 : scan (.fork 59 deck) 1 7 5 f52161 4 7017 8196 = true := by decide +kernel
theorem part52165 : scan (.fork 59 deck) 1 7 5 f52165 4 11017 8200 = true := by decide +kernel
theorem part52166 : scan (.fork 59 deck) 1 7 5 f52166 4 12017 8201 = true := by decide +kernel
theorem part52168 : scan (.fork 59 deck) 1 7 5 f52168 4 14017 8203 = true := by decide +kernel
theorem part52169 : scan (.fork 59 deck) 1 7 5 f52169 4 15017 8204 = true := by decide +kernel
theorem part52170 : scan (.fork 59 deck) 1 7 5 f52170 4 16017 8205 = true := by decide +kernel
theorem part2745 : scan (.fork 59 deck) 1 7 6 f2745 3 1017 819 = true := by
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
    · exact part52161
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52165
  · apply takeCell
    · decide +kernel
    · exact part52166
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52168
  · apply takeCell
    · decide +kernel
    · exact part52169
  · apply takeCell
    · decide +kernel
    · exact part52170
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part52186 : scan (.fork 59 deck) 1 7 5 f52186 4 13117 8212 = true := by decide +kernel
theorem part52187 : scan (.fork 59 deck) 1 7 5 f52187 4 14117 8213 = true := by decide +kernel
theorem part52189 : scan (.fork 59 deck) 1 7 5 f52189 4 16117 8215 = true := by decide +kernel
theorem part2746 : scan (.fork 59 deck) 1 7 6 f2746 3 1117 820 = true := by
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
    · exact part52186
  · apply takeCell
    · decide +kernel
    · exact part52187
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52189
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part52199 : scan (.fork 59 deck) 1 7 5 f52199 4 7217 8216 = true := by decide +kernel
theorem part52200 : scan (.fork 59 deck) 1 7 5 f52200 4 8217 8217 = true := by decide +kernel
theorem part52201 : scan (.fork 59 deck) 1 7 5 f52201 4 9217 8218 = true := by decide +kernel
theorem part52202 : scan (.fork 59 deck) 1 7 5 f52202 4 10217 8219 = true := by decide +kernel
theorem part52203 : scan (.fork 59 deck) 1 7 5 f52203 4 11217 8220 = true := by decide +kernel
theorem part52204 : scan (.fork 59 deck) 1 7 5 f52204 4 12217 8221 = true := by decide +kernel
theorem part52205 : scan (.fork 59 deck) 1 7 5 f52205 4 13217 8222 = true := by decide +kernel
theorem part52207 : scan (.fork 59 deck) 1 7 5 f52207 4 15217 8224 = true := by decide +kernel
theorem part52208 : scan (.fork 59 deck) 1 7 5 f52208 4 16217 8225 = true := by decide +kernel
theorem part52209 : scan (.fork 59 deck) 1 7 5 f52209 4 17217 8226 = true := by decide +kernel
theorem part2747 : scan (.fork 59 deck) 1 7 6 f2747 3 1217 821 = true := by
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
    · exact part52199
  · apply takeCell
    · decide +kernel
    · exact part52200
  · apply takeCell
    · decide +kernel
    · exact part52201
  · apply takeCell
    · decide +kernel
    · exact part52202
  · apply takeCell
    · decide +kernel
    · exact part52203
  · apply takeCell
    · decide +kernel
    · exact part52204
  · apply takeCell
    · decide +kernel
    · exact part52205
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52207
  · apply takeCell
    · decide +kernel
    · exact part52208
  · apply takeCell
    · decide +kernel
    · exact part52209
  · decide +kernel
  · decide +kernel

theorem part52219 : scan (.fork 59 deck) 1 7 5 f52219 4 8317 8227 = true := by decide +kernel
theorem part52220 : scan (.fork 59 deck) 1 7 5 f52220 4 9317 8228 = true := by decide +kernel
theorem part52221 : scan (.fork 59 deck) 1 7 5 f52221 4 10317 8229 = true := by decide +kernel
theorem part52222 : scan (.fork 59 deck) 1 7 5 f52222 4 11317 8230 = true := by decide +kernel
theorem part52223 : scan (.fork 59 deck) 1 7 5 f52223 4 12317 8231 = true := by decide +kernel
theorem part52225 : scan (.fork 59 deck) 1 7 5 f52225 4 14317 8233 = true := by decide +kernel
theorem part52226 : scan (.fork 59 deck) 1 7 5 f52226 4 15317 8234 = true := by decide +kernel
theorem part52227 : scan (.fork 59 deck) 1 7 5 f52227 4 16317 8235 = true := by decide +kernel
theorem part52230 : scan (.fork 59 deck) 1 7 5 f52230 4 19317 8238 = true := by decide +kernel
theorem part2748 : scan (.fork 59 deck) 1 7 6 f2748 3 1317 822 = true := by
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
    · exact part52219
  · apply takeCell
    · decide +kernel
    · exact part52220
  · apply takeCell
    · decide +kernel
    · exact part52221
  · apply takeCell
    · decide +kernel
    · exact part52222
  · apply takeCell
    · decide +kernel
    · exact part52223
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52225
  · apply takeCell
    · decide +kernel
    · exact part52226
  · apply takeCell
    · decide +kernel
    · exact part52227
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52230

theorem part144 : scan (.fork 59 deck) 1 7 7 f144 2 117 81 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2740
  · apply takeCell
    · decide +kernel
    · exact part2741
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2745
  · apply takeCell
    · decide +kernel
    · exact part2746
  · apply takeCell
    · decide +kernel
    · exact part2747
  · apply takeCell
    · decide +kernel
    · exact part2748
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2760 : scan (.fork 59 deck) 1 7 6 f2760 3 627 825 = true := by decide +kernel
theorem part2761 : scan (.fork 59 deck) 1 7 6 f2761 3 727 826 = true := by decide +kernel
theorem part2762 : scan (.fork 59 deck) 1 7 6 f2762 3 827 827 = true := by decide +kernel
theorem part2763 : scan (.fork 59 deck) 1 7 6 f2763 3 927 828 = true := by decide +kernel
theorem part2764 : scan (.fork 59 deck) 1 7 6 f2764 3 1027 829 = true := by decide +kernel
theorem part2765 : scan (.fork 59 deck) 1 7 6 f2765 3 1127 830 = true := by decide +kernel
theorem part2766 : scan (.fork 59 deck) 1 7 6 f2766 3 1227 831 = true := by decide +kernel
theorem part2767 : scan (.fork 59 deck) 1 7 6 f2767 3 1327 832 = true := by decide +kernel
theorem part2768 : scan (.fork 59 deck) 1 7 6 f2768 3 1427 833 = true := by decide +kernel
theorem part2769 : scan (.fork 59 deck) 1 7 6 f2769 3 1527 834 = true := by decide +kernel
theorem part145 : scan (.fork 59 deck) 1 7 7 f145 2 127 82 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2760
  · apply takeCell
    · decide +kernel
    · exact part2761
  · apply takeCell
    · decide +kernel
    · exact part2762
  · apply takeCell
    · decide +kernel
    · exact part2763
  · apply takeCell
    · decide +kernel
    · exact part2764
  · apply takeCell
    · decide +kernel
    · exact part2765
  · apply takeCell
    · decide +kernel
    · exact part2766
  · apply takeCell
    · decide +kernel
    · exact part2767
  · apply takeCell
    · decide +kernel
    · exact part2768
  · apply takeCell
    · decide +kernel
    · exact part2769
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2779 : scan (.fork 59 deck) 1 7 6 f2779 3 637 835 = true := by decide +kernel
theorem part2780 : scan (.fork 59 deck) 1 7 6 f2780 3 737 836 = true := by decide +kernel
theorem part52840 : scan (.fork 59 deck) 1 7 5 f52840 4 1837 8371 = true := by decide +kernel
theorem part52841 : scan (.fork 59 deck) 1 7 5 f52841 4 2837 8372 = true := by decide +kernel
theorem part52844 : scan (.fork 59 deck) 1 7 5 f52844 4 5837 8375 = true := by decide +kernel
theorem part52845 : scan (.fork 59 deck) 1 7 5 f52845 4 6837 8376 = true := by decide +kernel
theorem part52848 : scan (.fork 59 deck) 1 7 5 f52848 4 9837 8379 = true := by decide +kernel
theorem part2781 : scan (.fork 59 deck) 1 7 6 f2781 3 837 837 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52840
  · apply takeCell
    · decide +kernel
    · exact part52841
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52844
  · apply takeCell
    · decide +kernel
    · exact part52845
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52848
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2782 : scan (.fork 59 deck) 1 7 6 f2782 3 937 838 = true := by decide +kernel
theorem part2783 : scan (.fork 59 deck) 1 7 6 f2783 3 1037 839 = true := by decide +kernel
theorem part52904 : scan (.fork 59 deck) 1 7 5 f52904 4 9137 8408 = true := by decide +kernel
theorem part52905 : scan (.fork 59 deck) 1 7 5 f52905 4 10137 8409 = true := by decide +kernel
theorem part52907 : scan (.fork 59 deck) 1 7 5 f52907 4 12137 8411 = true := by decide +kernel
theorem part52908 : scan (.fork 59 deck) 1 7 5 f52908 4 13137 8412 = true := by decide +kernel
theorem part52909 : scan (.fork 59 deck) 1 7 5 f52909 4 14137 8413 = true := by decide +kernel
theorem part52910 : scan (.fork 59 deck) 1 7 5 f52910 4 15137 8414 = true := by decide +kernel
theorem part2784 : scan (.fork 59 deck) 1 7 6 f2784 3 1137 840 = true := by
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
    · exact part52904
  · apply takeCell
    · decide +kernel
    · exact part52905
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52907
  · apply takeCell
    · decide +kernel
    · exact part52908
  · apply takeCell
    · decide +kernel
    · exact part52909
  · apply takeCell
    · decide +kernel
    · exact part52910
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2785 : scan (.fork 59 deck) 1 7 6 f2785 3 1237 841 = true := by decide +kernel
theorem part52941 : scan (.fork 59 deck) 1 7 5 f52941 4 8337 8427 = true := by decide +kernel
theorem part52942 : scan (.fork 59 deck) 1 7 5 f52942 4 9337 8428 = true := by decide +kernel
theorem part52943 : scan (.fork 59 deck) 1 7 5 f52943 4 10337 8429 = true := by decide +kernel
theorem part52946 : scan (.fork 59 deck) 1 7 5 f52946 4 13337 8432 = true := by decide +kernel
theorem part52947 : scan (.fork 59 deck) 1 7 5 f52947 4 14337 8433 = true := by decide +kernel
theorem part2786 : scan (.fork 59 deck) 1 7 6 f2786 3 1337 842 = true := by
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
    · exact part52941
  · apply takeCell
    · decide +kernel
    · exact part52942
  · apply takeCell
    · decide +kernel
    · exact part52943
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52946
  · apply takeCell
    · decide +kernel
    · exact part52947
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2787 : scan (.fork 59 deck) 1 7 6 f2787 3 1437 843 = true := by decide +kernel
theorem part52980 : scan (.fork 59 deck) 1 7 5 f52980 4 9537 8448 = true := by decide +kernel
theorem part52981 : scan (.fork 59 deck) 1 7 5 f52981 4 10537 8449 = true := by decide +kernel
theorem part52985 : scan (.fork 59 deck) 1 7 5 f52985 4 14537 8453 = true := by decide +kernel
theorem part52986 : scan (.fork 59 deck) 1 7 5 f52986 4 15537 8454 = true := by decide +kernel
theorem part52988 : scan (.fork 59 deck) 1 7 5 f52988 4 17537 8456 = true := by decide +kernel
theorem part52990 : scan (.fork 59 deck) 1 7 5 f52990 4 19537 8458 = true := by decide +kernel
theorem part2788 : scan (.fork 59 deck) 1 7 6 f2788 3 1537 844 = true := by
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
    · exact part52980
  · apply takeCell
    · decide +kernel
    · exact part52981
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52985
  · apply takeCell
    · decide +kernel
    · exact part52986
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52988
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part52990

theorem part146 : scan (.fork 59 deck) 1 7 7 f146 2 137 83 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2779
  · apply takeCell
    · decide +kernel
    · exact part2780
  · apply takeCell
    · decide +kernel
    · exact part2781
  · apply takeCell
    · decide +kernel
    · exact part2782
  · apply takeCell
    · decide +kernel
    · exact part2783
  · apply takeCell
    · decide +kernel
    · exact part2784
  · apply takeCell
    · decide +kernel
    · exact part2785
  · apply takeCell
    · decide +kernel
    · exact part2786
  · apply takeCell
    · decide +kernel
    · exact part2787
  · apply takeCell
    · decide +kernel
    · exact part2788
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2799 : scan (.fork 59 deck) 1 7 6 f2799 3 747 846 = true := by decide +kernel
theorem part1010800 : scan (.fork 59 deck) 1 7 4 f1010800 5 847 84700 = true := by decide +kernel
theorem part1010801 : scan (.fork 59 deck) 1 7 4 f1010801 5 10847 84701 = true := by decide +kernel
theorem part1010802 : scan (.fork 59 deck) 1 7 4 f1010802 5 20847 84702 = true := by decide +kernel
theorem part1010807 : scan (.fork 59 deck) 1 7 4 f1010807 5 70847 84707 = true := by decide +kernel
theorem part1010808 : scan (.fork 59 deck) 1 7 4 f1010808 5 80847 84708 = true := by decide +kernel
theorem part53200 : scan (.fork 59 deck) 1 7 5 f53200 4 847 8470 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1010800
  · apply takeCell
    · decide +kernel
    · exact part1010801
  · apply takeCell
    · decide +kernel
    · exact part1010802
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1010807
  · apply takeCell
    · decide +kernel
    · exact part1010808
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53201 : scan (.fork 59 deck) 1 7 5 f53201 4 1847 8471 = true := by decide +kernel
theorem part53202 : scan (.fork 59 deck) 1 7 5 f53202 4 2847 8472 = true := by decide +kernel
theorem part53203 : scan (.fork 59 deck) 1 7 5 f53203 4 3847 8473 = true := by decide +kernel
theorem part1010879 : scan (.fork 59 deck) 1 7 4 f1010879 5 34847 84743 = true := by decide +kernel
theorem part1010880 : scan (.fork 59 deck) 1 7 4 f1010880 5 44847 84744 = true := by decide +kernel
theorem part1010881 : scan (.fork 59 deck) 1 7 4 f1010881 5 54847 84745 = true := by decide +kernel
theorem part1010883 : scan (.fork 59 deck) 1 7 4 f1010883 5 74847 84747 = true := by decide +kernel
theorem part1010884 : scan (.fork 59 deck) 1 7 4 f1010884 5 84847 84748 = true := by decide +kernel
theorem part1010885 : scan (.fork 59 deck) 1 7 4 f1010885 5 94847 84749 = true := by decide +kernel
theorem part1010886 : scan (.fork 59 deck) 1 7 4 f1010886 5 104847 84750 = true := by decide +kernel
theorem part1010888 : scan (.fork 59 deck) 1 7 4 f1010888 5 124847 84752 = true := by decide +kernel
theorem part1010889 : scan (.fork 59 deck) 1 7 4 f1010889 5 134847 84753 = true := by decide +kernel
theorem part53204 : scan (.fork 59 deck) 1 7 5 f53204 4 4847 8474 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1010879
  · apply takeCell
    · decide +kernel
    · exact part1010880
  · apply takeCell
    · decide +kernel
    · exact part1010881
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1010883
  · apply takeCell
    · decide +kernel
    · exact part1010884
  · apply takeCell
    · decide +kernel
    · exact part1010885
  · apply takeCell
    · decide +kernel
    · exact part1010886
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1010888
  · apply takeCell
    · decide +kernel
    · exact part1010889
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53205 : scan (.fork 59 deck) 1 7 5 f53205 4 5847 8475 = true := by decide +kernel
theorem part53206 : scan (.fork 59 deck) 1 7 5 f53206 4 6847 8476 = true := by decide +kernel
theorem part53207 : scan (.fork 59 deck) 1 7 5 f53207 4 7847 8477 = true := by decide +kernel
theorem part1010960 : scan (.fork 59 deck) 1 7 4 f1010960 5 88847 84788 = true := by decide +kernel
theorem part1010963 : scan (.fork 59 deck) 1 7 4 f1010963 5 118847 84791 = true := by decide +kernel
theorem part1010964 : scan (.fork 59 deck) 1 7 4 f1010964 5 128847 84792 = true := by decide +kernel
theorem part1010965 : scan (.fork 59 deck) 1 7 4 f1010965 5 138847 84793 = true := by decide +kernel
theorem part1010967 : scan (.fork 59 deck) 1 7 4 f1010967 5 158847 84795 = true := by decide +kernel
theorem part1010968 : scan (.fork 59 deck) 1 7 4 f1010968 5 168847 84796 = true := by decide +kernel
theorem part1010969 : scan (.fork 59 deck) 1 7 4 f1010969 5 178847 84797 = true := by decide +kernel
theorem part53208 : scan (.fork 59 deck) 1 7 5 f53208 4 8847 8478 = true := by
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
    · exact part1010960
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1010963
  · apply takeCell
    · decide +kernel
    · exact part1010964
  · apply takeCell
    · decide +kernel
    · exact part1010965
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1010967
  · apply takeCell
    · decide +kernel
    · exact part1010968
  · apply takeCell
    · decide +kernel
    · exact part1010969
  · decide +kernel

theorem part53209 : scan (.fork 59 deck) 1 7 5 f53209 4 9847 8479 = true := by decide +kernel
theorem part2800 : scan (.fork 59 deck) 1 7 6 f2800 3 847 847 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part53200
  · apply takeCell
    · decide +kernel
    · exact part53201
  · apply takeCell
    · decide +kernel
    · exact part53202
  · apply takeCell
    · decide +kernel
    · exact part53203
  · apply takeCell
    · decide +kernel
    · exact part53204
  · apply takeCell
    · decide +kernel
    · exact part53205
  · apply takeCell
    · decide +kernel
    · exact part53206
  · apply takeCell
    · decide +kernel
    · exact part53207
  · apply takeCell
    · decide +kernel
    · exact part53208
  · apply takeCell
    · decide +kernel
    · exact part53209
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53220 : scan (.fork 59 deck) 1 7 5 f53220 4 1947 8481 = true := by decide +kernel
theorem part53221 : scan (.fork 59 deck) 1 7 5 f53221 4 2947 8482 = true := by decide +kernel
theorem part53222 : scan (.fork 59 deck) 1 7 5 f53222 4 3947 8483 = true := by decide +kernel
theorem part53223 : scan (.fork 59 deck) 1 7 5 f53223 4 4947 8484 = true := by decide +kernel
theorem part53224 : scan (.fork 59 deck) 1 7 5 f53224 4 5947 8485 = true := by decide +kernel
theorem part53225 : scan (.fork 59 deck) 1 7 5 f53225 4 6947 8486 = true := by decide +kernel
theorem part53227 : scan (.fork 59 deck) 1 7 5 f53227 4 8947 8488 = true := by decide +kernel
theorem part53228 : scan (.fork 59 deck) 1 7 5 f53228 4 9947 8489 = true := by decide +kernel
theorem part53229 : scan (.fork 59 deck) 1 7 5 f53229 4 10947 8490 = true := by decide +kernel
theorem part53230 : scan (.fork 59 deck) 1 7 5 f53230 4 11947 8491 = true := by decide +kernel
theorem part2801 : scan (.fork 59 deck) 1 7 6 f2801 3 947 848 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53220
  · apply takeCell
    · decide +kernel
    · exact part53221
  · apply takeCell
    · decide +kernel
    · exact part53222
  · apply takeCell
    · decide +kernel
    · exact part53223
  · apply takeCell
    · decide +kernel
    · exact part53224
  · apply takeCell
    · decide +kernel
    · exact part53225
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53227
  · apply takeCell
    · decide +kernel
    · exact part53228
  · apply takeCell
    · decide +kernel
    · exact part53229
  · apply takeCell
    · decide +kernel
    · exact part53230
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53239 : scan (.fork 59 deck) 1 7 5 f53239 4 2047 8491 = true := by decide +kernel
theorem part53240 : scan (.fork 59 deck) 1 7 5 f53240 4 3047 8492 = true := by decide +kernel
theorem part53241 : scan (.fork 59 deck) 1 7 5 f53241 4 4047 8493 = true := by decide +kernel
theorem part1011601 : scan (.fork 59 deck) 1 7 4 f1011601 5 35047 84943 = true := by decide +kernel
theorem part1011604 : scan (.fork 59 deck) 1 7 4 f1011604 5 65047 84946 = true := by decide +kernel
theorem part1011605 : scan (.fork 59 deck) 1 7 4 f1011605 5 75047 84947 = true := by decide +kernel
theorem part1011606 : scan (.fork 59 deck) 1 7 4 f1011606 5 85047 84948 = true := by decide +kernel
theorem part1011607 : scan (.fork 59 deck) 1 7 4 f1011607 5 95047 84949 = true := by decide +kernel
theorem part1011608 : scan (.fork 59 deck) 1 7 4 f1011608 5 105047 84950 = true := by decide +kernel
theorem part53242 : scan (.fork 59 deck) 1 7 5 f53242 4 5047 8494 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1011601
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1011604
  · apply takeCell
    · decide +kernel
    · exact part1011605
  · apply takeCell
    · decide +kernel
    · exact part1011606
  · apply takeCell
    · decide +kernel
    · exact part1011607
  · apply takeCell
    · decide +kernel
    · exact part1011608
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53243 : scan (.fork 59 deck) 1 7 5 f53243 4 6047 8495 = true := by decide +kernel
theorem part1011641 : scan (.fork 59 deck) 1 7 4 f1011641 5 57047 84965 = true := by decide +kernel
theorem part1011642 : scan (.fork 59 deck) 1 7 4 f1011642 5 67047 84966 = true := by decide +kernel
theorem part1011643 : scan (.fork 59 deck) 1 7 4 f1011643 5 77047 84967 = true := by decide +kernel
theorem part1011645 : scan (.fork 59 deck) 1 7 4 f1011645 5 97047 84969 = true := by decide +kernel
theorem part1011646 : scan (.fork 59 deck) 1 7 4 f1011646 5 107047 84970 = true := by decide +kernel
theorem part1011647 : scan (.fork 59 deck) 1 7 4 f1011647 5 117047 84971 = true := by decide +kernel
theorem part1011648 : scan (.fork 59 deck) 1 7 4 f1011648 5 127047 84972 = true := by decide +kernel
theorem part53244 : scan (.fork 59 deck) 1 7 5 f53244 4 7047 8496 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1011641
  · apply takeCell
    · decide +kernel
    · exact part1011642
  · apply takeCell
    · decide +kernel
    · exact part1011643
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1011645
  · apply takeCell
    · decide +kernel
    · exact part1011646
  · apply takeCell
    · decide +kernel
    · exact part1011647
  · apply takeCell
    · decide +kernel
    · exact part1011648
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53246 : scan (.fork 59 deck) 1 7 5 f53246 4 9047 8498 = true := by decide +kernel
theorem part53247 : scan (.fork 59 deck) 1 7 5 f53247 4 10047 8499 = true := by decide +kernel
theorem part53248 : scan (.fork 59 deck) 1 7 5 f53248 4 11047 8500 = true := by decide +kernel
theorem part53249 : scan (.fork 59 deck) 1 7 5 f53249 4 12047 8501 = true := by decide +kernel
theorem part2802 : scan (.fork 59 deck) 1 7 6 f2802 3 1047 849 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53239
  · apply takeCell
    · decide +kernel
    · exact part53240
  · apply takeCell
    · decide +kernel
    · exact part53241
  · apply takeCell
    · decide +kernel
    · exact part53242
  · apply takeCell
    · decide +kernel
    · exact part53243
  · apply takeCell
    · decide +kernel
    · exact part53244
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53246
  · apply takeCell
    · decide +kernel
    · exact part53247
  · apply takeCell
    · decide +kernel
    · exact part53248
  · apply takeCell
    · decide +kernel
    · exact part53249
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53261 : scan (.fork 59 deck) 1 7 5 f53261 4 5147 8504 = true := by decide +kernel
theorem part53263 : scan (.fork 59 deck) 1 7 5 f53263 4 7147 8506 = true := by decide +kernel
theorem part53264 : scan (.fork 59 deck) 1 7 5 f53264 4 8147 8507 = true := by decide +kernel
theorem part53265 : scan (.fork 59 deck) 1 7 5 f53265 4 9147 8508 = true := by decide +kernel
theorem part53266 : scan (.fork 59 deck) 1 7 5 f53266 4 10147 8509 = true := by decide +kernel
theorem part53267 : scan (.fork 59 deck) 1 7 5 f53267 4 11147 8510 = true := by decide +kernel
theorem part53268 : scan (.fork 59 deck) 1 7 5 f53268 4 12147 8511 = true := by decide +kernel
theorem part53269 : scan (.fork 59 deck) 1 7 5 f53269 4 13147 8512 = true := by decide +kernel
theorem part53270 : scan (.fork 59 deck) 1 7 5 f53270 4 14147 8513 = true := by decide +kernel
theorem part2803 : scan (.fork 59 deck) 1 7 6 f2803 3 1147 850 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53261
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53263
  · apply takeCell
    · decide +kernel
    · exact part53264
  · apply takeCell
    · decide +kernel
    · exact part53265
  · apply takeCell
    · decide +kernel
    · exact part53266
  · apply takeCell
    · decide +kernel
    · exact part53267
  · apply takeCell
    · decide +kernel
    · exact part53268
  · apply takeCell
    · decide +kernel
    · exact part53269
  · apply takeCell
    · decide +kernel
    · exact part53270
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53281 : scan (.fork 59 deck) 1 7 5 f53281 4 6247 8515 = true := by decide +kernel
theorem part53282 : scan (.fork 59 deck) 1 7 5 f53282 4 7247 8516 = true := by decide +kernel
theorem part53283 : scan (.fork 59 deck) 1 7 5 f53283 4 8247 8517 = true := by decide +kernel
theorem part53284 : scan (.fork 59 deck) 1 7 5 f53284 4 9247 8518 = true := by decide +kernel
theorem part53285 : scan (.fork 59 deck) 1 7 5 f53285 4 10247 8519 = true := by decide +kernel
theorem part53286 : scan (.fork 59 deck) 1 7 5 f53286 4 11247 8520 = true := by decide +kernel
theorem part53287 : scan (.fork 59 deck) 1 7 5 f53287 4 12247 8521 = true := by decide +kernel
theorem part1012481 : scan (.fork 59 deck) 1 7 4 f1012481 5 103247 85229 = true := by decide +kernel
theorem part1012483 : scan (.fork 59 deck) 1 7 4 f1012483 5 123247 85231 = true := by decide +kernel
theorem part1012484 : scan (.fork 59 deck) 1 7 4 f1012484 5 133247 85232 = true := by decide +kernel
theorem part1012485 : scan (.fork 59 deck) 1 7 4 f1012485 5 143247 85233 = true := by decide +kernel
theorem part1012488 : scan (.fork 59 deck) 1 7 4 f1012488 5 173247 85236 = true := by decide +kernel
theorem part1012489 : scan (.fork 59 deck) 1 7 4 f1012489 5 183247 85237 = true := by decide +kernel
theorem part53288 : scan (.fork 59 deck) 1 7 5 f53288 4 13247 8522 = true := by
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
    · exact part1012481
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1012483
  · apply takeCell
    · decide +kernel
    · exact part1012484
  · apply takeCell
    · decide +kernel
    · exact part1012485
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1012488
  · apply takeCell
    · decide +kernel
    · exact part1012489
  · decide +kernel

theorem part53289 : scan (.fork 59 deck) 1 7 5 f53289 4 14247 8523 = true := by decide +kernel
theorem part53290 : scan (.fork 59 deck) 1 7 5 f53290 4 15247 8524 = true := by decide +kernel
theorem part2804 : scan (.fork 59 deck) 1 7 6 f2804 3 1247 851 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53281
  · apply takeCell
    · decide +kernel
    · exact part53282
  · apply takeCell
    · decide +kernel
    · exact part53283
  · apply takeCell
    · decide +kernel
    · exact part53284
  · apply takeCell
    · decide +kernel
    · exact part53285
  · apply takeCell
    · decide +kernel
    · exact part53286
  · apply takeCell
    · decide +kernel
    · exact part53287
  · apply takeCell
    · decide +kernel
    · exact part53288
  · apply takeCell
    · decide +kernel
    · exact part53289
  · apply takeCell
    · decide +kernel
    · exact part53290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53300 : scan (.fork 59 deck) 1 7 5 f53300 4 6347 8525 = true := by decide +kernel
theorem part53301 : scan (.fork 59 deck) 1 7 5 f53301 4 7347 8526 = true := by decide +kernel
theorem part53303 : scan (.fork 59 deck) 1 7 5 f53303 4 9347 8528 = true := by decide +kernel
theorem part53304 : scan (.fork 59 deck) 1 7 5 f53304 4 10347 8529 = true := by decide +kernel
theorem part53305 : scan (.fork 59 deck) 1 7 5 f53305 4 11347 8530 = true := by decide +kernel
theorem part53306 : scan (.fork 59 deck) 1 7 5 f53306 4 12347 8531 = true := by decide +kernel
theorem part53307 : scan (.fork 59 deck) 1 7 5 f53307 4 13347 8532 = true := by decide +kernel
theorem part53308 : scan (.fork 59 deck) 1 7 5 f53308 4 14347 8533 = true := by decide +kernel
theorem part53309 : scan (.fork 59 deck) 1 7 5 f53309 4 15347 8534 = true := by decide +kernel
theorem part53310 : scan (.fork 59 deck) 1 7 5 f53310 4 16347 8535 = true := by decide +kernel
theorem part2805 : scan (.fork 59 deck) 1 7 6 f2805 3 1347 852 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53300
  · apply takeCell
    · decide +kernel
    · exact part53301
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53303
  · apply takeCell
    · decide +kernel
    · exact part53304
  · apply takeCell
    · decide +kernel
    · exact part53305
  · apply takeCell
    · decide +kernel
    · exact part53306
  · apply takeCell
    · decide +kernel
    · exact part53307
  · apply takeCell
    · decide +kernel
    · exact part53308
  · apply takeCell
    · decide +kernel
    · exact part53309
  · apply takeCell
    · decide +kernel
    · exact part53310
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53319 : scan (.fork 59 deck) 1 7 5 f53319 4 6447 8535 = true := by decide +kernel
theorem part53320 : scan (.fork 59 deck) 1 7 5 f53320 4 7447 8536 = true := by decide +kernel
theorem part53321 : scan (.fork 59 deck) 1 7 5 f53321 4 8447 8537 = true := by decide +kernel
theorem part53322 : scan (.fork 59 deck) 1 7 5 f53322 4 9447 8538 = true := by decide +kernel
theorem part53323 : scan (.fork 59 deck) 1 7 5 f53323 4 10447 8539 = true := by decide +kernel
theorem part53324 : scan (.fork 59 deck) 1 7 5 f53324 4 11447 8540 = true := by decide +kernel
theorem part53326 : scan (.fork 59 deck) 1 7 5 f53326 4 13447 8542 = true := by decide +kernel
theorem part53327 : scan (.fork 59 deck) 1 7 5 f53327 4 14447 8543 = true := by decide +kernel
theorem part53328 : scan (.fork 59 deck) 1 7 5 f53328 4 15447 8544 = true := by decide +kernel
theorem part53329 : scan (.fork 59 deck) 1 7 5 f53329 4 16447 8545 = true := by decide +kernel
theorem part2806 : scan (.fork 59 deck) 1 7 6 f2806 3 1447 853 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53319
  · apply takeCell
    · decide +kernel
    · exact part53320
  · apply takeCell
    · decide +kernel
    · exact part53321
  · apply takeCell
    · decide +kernel
    · exact part53322
  · apply takeCell
    · decide +kernel
    · exact part53323
  · apply takeCell
    · decide +kernel
    · exact part53324
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53326
  · apply takeCell
    · decide +kernel
    · exact part53327
  · apply takeCell
    · decide +kernel
    · exact part53328
  · apply takeCell
    · decide +kernel
    · exact part53329
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53342 : scan (.fork 59 deck) 1 7 5 f53342 4 10547 8549 = true := by decide +kernel
theorem part53343 : scan (.fork 59 deck) 1 7 5 f53343 4 11547 8550 = true := by decide +kernel
theorem part53345 : scan (.fork 59 deck) 1 7 5 f53345 4 13547 8552 = true := by decide +kernel
theorem part53346 : scan (.fork 59 deck) 1 7 5 f53346 4 14547 8553 = true := by decide +kernel
theorem part53347 : scan (.fork 59 deck) 1 7 5 f53347 4 15547 8554 = true := by decide +kernel
theorem part53348 : scan (.fork 59 deck) 1 7 5 f53348 4 16547 8555 = true := by decide +kernel
theorem part53349 : scan (.fork 59 deck) 1 7 5 f53349 4 17547 8556 = true := by decide +kernel
theorem part53350 : scan (.fork 59 deck) 1 7 5 f53350 4 18547 8557 = true := by decide +kernel
theorem part2807 : scan (.fork 59 deck) 1 7 6 f2807 3 1547 854 = true := by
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
    · exact part53342
  · apply takeCell
    · decide +kernel
    · exact part53343
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53345
  · apply takeCell
    · decide +kernel
    · exact part53346
  · apply takeCell
    · decide +kernel
    · exact part53347
  · apply takeCell
    · decide +kernel
    · exact part53348
  · apply takeCell
    · decide +kernel
    · exact part53349
  · apply takeCell
    · decide +kernel
    · exact part53350
  · decide +kernel

theorem part53360 : scan (.fork 59 deck) 1 7 5 f53360 4 9647 8558 = true := by decide +kernel
theorem part53361 : scan (.fork 59 deck) 1 7 5 f53361 4 10647 8559 = true := by decide +kernel
theorem part53362 : scan (.fork 59 deck) 1 7 5 f53362 4 11647 8560 = true := by decide +kernel
theorem part53363 : scan (.fork 59 deck) 1 7 5 f53363 4 12647 8561 = true := by decide +kernel
theorem part1013921 : scan (.fork 59 deck) 1 7 4 f1013921 5 63647 85625 = true := by decide +kernel
theorem part1013924 : scan (.fork 59 deck) 1 7 4 f1013924 5 93647 85628 = true := by decide +kernel
theorem part1013925 : scan (.fork 59 deck) 1 7 4 f1013925 5 103647 85629 = true := by decide +kernel
theorem part1013928 : scan (.fork 59 deck) 1 7 4 f1013928 5 133647 85632 = true := by decide +kernel
theorem part53364 : scan (.fork 59 deck) 1 7 5 f53364 4 13647 8562 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1013921
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1013924
  · apply takeCell
    · decide +kernel
    · exact part1013925
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1013928
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53365 : scan (.fork 59 deck) 1 7 5 f53365 4 14647 8563 = true := by decide +kernel
theorem part53366 : scan (.fork 59 deck) 1 7 5 f53366 4 15647 8564 = true := by decide +kernel
theorem part1013979 : scan (.fork 59 deck) 1 7 4 f1013979 5 76647 85656 = true := by decide +kernel
theorem part1013982 : scan (.fork 59 deck) 1 7 4 f1013982 5 106647 85659 = true := by decide +kernel
theorem part1013983 : scan (.fork 59 deck) 1 7 4 f1013983 5 116647 85660 = true := by decide +kernel
theorem part1013986 : scan (.fork 59 deck) 1 7 4 f1013986 5 146647 85663 = true := by decide +kernel
theorem part1013987 : scan (.fork 59 deck) 1 7 4 f1013987 5 156647 85664 = true := by decide +kernel
theorem part1013988 : scan (.fork 59 deck) 1 7 4 f1013988 5 166647 85665 = true := by decide +kernel
theorem part53367 : scan (.fork 59 deck) 1 7 5 f53367 4 16647 8565 = true := by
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
    · exact part1013979
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1013982
  · apply takeCell
    · decide +kernel
    · exact part1013983
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1013986
  · apply takeCell
    · decide +kernel
    · exact part1013987
  · apply takeCell
    · decide +kernel
    · exact part1013988
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1014000 : scan (.fork 59 deck) 1 7 4 f1014000 5 97647 85668 = true := by decide +kernel
theorem part1014001 : scan (.fork 59 deck) 1 7 4 f1014001 5 107647 85669 = true := by decide +kernel
theorem part1014002 : scan (.fork 59 deck) 1 7 4 f1014002 5 117647 85670 = true := by decide +kernel
theorem part1014004 : scan (.fork 59 deck) 1 7 4 f1014004 5 137647 85672 = true := by decide +kernel
theorem part1014005 : scan (.fork 59 deck) 1 7 4 f1014005 5 147647 85673 = true := by decide +kernel
theorem part1014006 : scan (.fork 59 deck) 1 7 4 f1014006 5 157647 85674 = true := by decide +kernel
theorem part1014008 : scan (.fork 59 deck) 1 7 4 f1014008 5 177647 85676 = true := by decide +kernel
theorem part53368 : scan (.fork 59 deck) 1 7 5 f53368 4 17647 8566 = true := by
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
    · exact part1014000
  · apply takeCell
    · decide +kernel
    · exact part1014001
  · apply takeCell
    · decide +kernel
    · exact part1014002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1014004
  · apply takeCell
    · decide +kernel
    · exact part1014005
  · apply takeCell
    · decide +kernel
    · exact part1014006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1014008
  · decide +kernel
  · decide +kernel

theorem part53369 : scan (.fork 59 deck) 1 7 5 f53369 4 18647 8567 = true := by decide +kernel
theorem part53370 : scan (.fork 59 deck) 1 7 5 f53370 4 19647 8568 = true := by decide +kernel
theorem part2808 : scan (.fork 59 deck) 1 7 6 f2808 3 1647 855 = true := by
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
    · exact part53360
  · apply takeCell
    · decide +kernel
    · exact part53361
  · apply takeCell
    · decide +kernel
    · exact part53362
  · apply takeCell
    · decide +kernel
    · exact part53363
  · apply takeCell
    · decide +kernel
    · exact part53364
  · apply takeCell
    · decide +kernel
    · exact part53365
  · apply takeCell
    · decide +kernel
    · exact part53366
  · apply takeCell
    · decide +kernel
    · exact part53367
  · apply takeCell
    · decide +kernel
    · exact part53368
  · apply takeCell
    · decide +kernel
    · exact part53369
  · apply takeCell
    · decide +kernel
    · exact part53370

theorem part53380 : scan (.fork 59 deck) 1 7 5 f53380 4 10747 8569 = true := by decide +kernel
theorem part53381 : scan (.fork 59 deck) 1 7 5 f53381 4 11747 8570 = true := by decide +kernel
theorem part53382 : scan (.fork 59 deck) 1 7 5 f53382 4 12747 8571 = true := by decide +kernel
theorem part53383 : scan (.fork 59 deck) 1 7 5 f53383 4 13747 8572 = true := by decide +kernel
theorem part53384 : scan (.fork 59 deck) 1 7 5 f53384 4 14747 8573 = true := by decide +kernel
theorem part53385 : scan (.fork 59 deck) 1 7 5 f53385 4 15747 8574 = true := by decide +kernel
theorem part53386 : scan (.fork 59 deck) 1 7 5 f53386 4 16747 8575 = true := by decide +kernel
theorem part53387 : scan (.fork 59 deck) 1 7 5 f53387 4 17747 8576 = true := by decide +kernel
theorem part53388 : scan (.fork 59 deck) 1 7 5 f53388 4 18747 8577 = true := by decide +kernel
theorem part53389 : scan (.fork 59 deck) 1 7 5 f53389 4 19747 8578 = true := by decide +kernel
theorem part2809 : scan (.fork 59 deck) 1 7 6 f2809 3 1747 856 = true := by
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
    · exact part53380
  · apply takeCell
    · decide +kernel
    · exact part53381
  · apply takeCell
    · decide +kernel
    · exact part53382
  · apply takeCell
    · decide +kernel
    · exact part53383
  · apply takeCell
    · decide +kernel
    · exact part53384
  · apply takeCell
    · decide +kernel
    · exact part53385
  · apply takeCell
    · decide +kernel
    · exact part53386
  · apply takeCell
    · decide +kernel
    · exact part53387
  · apply takeCell
    · decide +kernel
    · exact part53388
  · apply takeCell
    · decide +kernel
    · exact part53389

theorem part147 : scan (.fork 59 deck) 1 7 7 f147 2 147 84 = true := by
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
    · exact part2799
  · apply takeCell
    · decide +kernel
    · exact part2800
  · apply takeCell
    · decide +kernel
    · exact part2801
  · apply takeCell
    · decide +kernel
    · exact part2802
  · apply takeCell
    · decide +kernel
    · exact part2803
  · apply takeCell
    · decide +kernel
    · exact part2804
  · apply takeCell
    · decide +kernel
    · exact part2805
  · apply takeCell
    · decide +kernel
    · exact part2806
  · apply takeCell
    · decide +kernel
    · exact part2807
  · apply takeCell
    · decide +kernel
    · exact part2808
  · apply takeCell
    · decide +kernel
    · exact part2809
  · decide +kernel
  · decide +kernel

theorem part53570 : scan (.fork 59 deck) 1 7 5 f53570 4 9857 8579 = true := by decide +kernel
theorem part53571 : scan (.fork 59 deck) 1 7 5 f53571 4 10857 8580 = true := by decide +kernel
theorem part53573 : scan (.fork 59 deck) 1 7 5 f53573 4 12857 8582 = true := by decide +kernel
theorem part53574 : scan (.fork 59 deck) 1 7 5 f53574 4 13857 8583 = true := by decide +kernel
theorem part53575 : scan (.fork 59 deck) 1 7 5 f53575 4 14857 8584 = true := by decide +kernel
theorem part53577 : scan (.fork 59 deck) 1 7 5 f53577 4 16857 8586 = true := by decide +kernel
theorem part53578 : scan (.fork 59 deck) 1 7 5 f53578 4 17857 8587 = true := by decide +kernel
theorem part53579 : scan (.fork 59 deck) 1 7 5 f53579 4 18857 8588 = true := by decide +kernel
theorem part2819 : scan (.fork 59 deck) 1 7 6 f2819 3 857 857 = true := by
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
    · exact part53570
  · apply takeCell
    · decide +kernel
    · exact part53571
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53573
  · apply takeCell
    · decide +kernel
    · exact part53574
  · apply takeCell
    · decide +kernel
    · exact part53575
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53577
  · apply takeCell
    · decide +kernel
    · exact part53578
  · apply takeCell
    · decide +kernel
    · exact part53579

theorem part53580 : scan (.fork 59 deck) 1 7 5 f53580 4 957 8580 = true := by decide +kernel
theorem part53582 : scan (.fork 59 deck) 1 7 5 f53582 4 2957 8582 = true := by decide +kernel
theorem part53583 : scan (.fork 59 deck) 1 7 5 f53583 4 3957 8583 = true := by decide +kernel
theorem part53584 : scan (.fork 59 deck) 1 7 5 f53584 4 4957 8584 = true := by decide +kernel
theorem part53585 : scan (.fork 59 deck) 1 7 5 f53585 4 5957 8585 = true := by decide +kernel
theorem part53586 : scan (.fork 59 deck) 1 7 5 f53586 4 6957 8586 = true := by decide +kernel
theorem part53587 : scan (.fork 59 deck) 1 7 5 f53587 4 7957 8587 = true := by decide +kernel
theorem part53588 : scan (.fork 59 deck) 1 7 5 f53588 4 8957 8588 = true := by decide +kernel
theorem part53589 : scan (.fork 59 deck) 1 7 5 f53589 4 9957 8589 = true := by decide +kernel
theorem part53590 : scan (.fork 59 deck) 1 7 5 f53590 4 10957 8590 = true := by decide +kernel
theorem part2820 : scan (.fork 59 deck) 1 7 6 f2820 3 957 858 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part53580
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53582
  · apply takeCell
    · decide +kernel
    · exact part53583
  · apply takeCell
    · decide +kernel
    · exact part53584
  · apply takeCell
    · decide +kernel
    · exact part53585
  · apply takeCell
    · decide +kernel
    · exact part53586
  · apply takeCell
    · decide +kernel
    · exact part53587
  · apply takeCell
    · decide +kernel
    · exact part53588
  · apply takeCell
    · decide +kernel
    · exact part53589
  · apply takeCell
    · decide +kernel
    · exact part53590
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53601 : scan (.fork 59 deck) 1 7 5 f53601 4 3057 8592 = true := by decide +kernel
theorem part53602 : scan (.fork 59 deck) 1 7 5 f53602 4 4057 8593 = true := by decide +kernel
theorem part53603 : scan (.fork 59 deck) 1 7 5 f53603 4 5057 8594 = true := by decide +kernel
theorem part53604 : scan (.fork 59 deck) 1 7 5 f53604 4 6057 8595 = true := by decide +kernel
theorem part53605 : scan (.fork 59 deck) 1 7 5 f53605 4 7057 8596 = true := by decide +kernel
theorem part53606 : scan (.fork 59 deck) 1 7 5 f53606 4 8057 8597 = true := by decide +kernel
theorem part53608 : scan (.fork 59 deck) 1 7 5 f53608 4 10057 8599 = true := by decide +kernel
theorem part53609 : scan (.fork 59 deck) 1 7 5 f53609 4 11057 8600 = true := by decide +kernel
theorem part53610 : scan (.fork 59 deck) 1 7 5 f53610 4 12057 8601 = true := by decide +kernel
theorem part2821 : scan (.fork 59 deck) 1 7 6 f2821 3 1057 859 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53601
  · apply takeCell
    · decide +kernel
    · exact part53602
  · apply takeCell
    · decide +kernel
    · exact part53603
  · apply takeCell
    · decide +kernel
    · exact part53604
  · apply takeCell
    · decide +kernel
    · exact part53605
  · apply takeCell
    · decide +kernel
    · exact part53606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53608
  · apply takeCell
    · decide +kernel
    · exact part53609
  · apply takeCell
    · decide +kernel
    · exact part53610
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53620 : scan (.fork 59 deck) 1 7 5 f53620 4 3157 8602 = true := by decide +kernel
theorem part53621 : scan (.fork 59 deck) 1 7 5 f53621 4 4157 8603 = true := by decide +kernel
theorem part53622 : scan (.fork 59 deck) 1 7 5 f53622 4 5157 8604 = true := by decide +kernel
theorem part53623 : scan (.fork 59 deck) 1 7 5 f53623 4 6157 8605 = true := by decide +kernel
theorem part53624 : scan (.fork 59 deck) 1 7 5 f53624 4 7157 8606 = true := by decide +kernel
theorem part53625 : scan (.fork 59 deck) 1 7 5 f53625 4 8157 8607 = true := by decide +kernel
theorem part53626 : scan (.fork 59 deck) 1 7 5 f53626 4 9157 8608 = true := by decide +kernel
theorem part53627 : scan (.fork 59 deck) 1 7 5 f53627 4 10157 8609 = true := by decide +kernel
theorem part53628 : scan (.fork 59 deck) 1 7 5 f53628 4 11157 8610 = true := by decide +kernel
theorem part53629 : scan (.fork 59 deck) 1 7 5 f53629 4 12157 8611 = true := by decide +kernel
theorem part2822 : scan (.fork 59 deck) 1 7 6 f2822 3 1157 860 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53620
  · apply takeCell
    · decide +kernel
    · exact part53621
  · apply takeCell
    · decide +kernel
    · exact part53622
  · apply takeCell
    · decide +kernel
    · exact part53623
  · apply takeCell
    · decide +kernel
    · exact part53624
  · apply takeCell
    · decide +kernel
    · exact part53625
  · apply takeCell
    · decide +kernel
    · exact part53626
  · apply takeCell
    · decide +kernel
    · exact part53627
  · apply takeCell
    · decide +kernel
    · exact part53628
  · apply takeCell
    · decide +kernel
    · exact part53629
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2823 : scan (.fork 59 deck) 1 7 6 f2823 3 1257 861 = true := by decide +kernel
theorem part53661 : scan (.fork 59 deck) 1 7 5 f53661 4 6357 8625 = true := by decide +kernel
theorem part53662 : scan (.fork 59 deck) 1 7 5 f53662 4 7357 8626 = true := by decide +kernel
theorem part53663 : scan (.fork 59 deck) 1 7 5 f53663 4 8357 8627 = true := by decide +kernel
theorem part53664 : scan (.fork 59 deck) 1 7 5 f53664 4 9357 8628 = true := by decide +kernel
theorem part53665 : scan (.fork 59 deck) 1 7 5 f53665 4 10357 8629 = true := by decide +kernel
theorem part53666 : scan (.fork 59 deck) 1 7 5 f53666 4 11357 8630 = true := by decide +kernel
theorem part53667 : scan (.fork 59 deck) 1 7 5 f53667 4 12357 8631 = true := by decide +kernel
theorem part53668 : scan (.fork 59 deck) 1 7 5 f53668 4 13357 8632 = true := by decide +kernel
theorem part53669 : scan (.fork 59 deck) 1 7 5 f53669 4 14357 8633 = true := by decide +kernel
theorem part53670 : scan (.fork 59 deck) 1 7 5 f53670 4 15357 8634 = true := by decide +kernel
theorem part2824 : scan (.fork 59 deck) 1 7 6 f2824 3 1357 862 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53661
  · apply takeCell
    · decide +kernel
    · exact part53662
  · apply takeCell
    · decide +kernel
    · exact part53663
  · apply takeCell
    · decide +kernel
    · exact part53664
  · apply takeCell
    · decide +kernel
    · exact part53665
  · apply takeCell
    · decide +kernel
    · exact part53666
  · apply takeCell
    · decide +kernel
    · exact part53667
  · apply takeCell
    · decide +kernel
    · exact part53668
  · apply takeCell
    · decide +kernel
    · exact part53669
  · apply takeCell
    · decide +kernel
    · exact part53670
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53679 : scan (.fork 59 deck) 1 7 5 f53679 4 5457 8634 = true := by decide +kernel
theorem part53680 : scan (.fork 59 deck) 1 7 5 f53680 4 6457 8635 = true := by decide +kernel
theorem part53681 : scan (.fork 59 deck) 1 7 5 f53681 4 7457 8636 = true := by decide +kernel
theorem part53682 : scan (.fork 59 deck) 1 7 5 f53682 4 8457 8637 = true := by decide +kernel
theorem part53684 : scan (.fork 59 deck) 1 7 5 f53684 4 10457 8639 = true := by decide +kernel
theorem part53685 : scan (.fork 59 deck) 1 7 5 f53685 4 11457 8640 = true := by decide +kernel
theorem part53686 : scan (.fork 59 deck) 1 7 5 f53686 4 12457 8641 = true := by decide +kernel
theorem part53688 : scan (.fork 59 deck) 1 7 5 f53688 4 14457 8643 = true := by decide +kernel
theorem part53689 : scan (.fork 59 deck) 1 7 5 f53689 4 15457 8644 = true := by decide +kernel
theorem part53690 : scan (.fork 59 deck) 1 7 5 f53690 4 16457 8645 = true := by decide +kernel
theorem part2825 : scan (.fork 59 deck) 1 7 6 f2825 3 1457 863 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53679
  · apply takeCell
    · decide +kernel
    · exact part53680
  · apply takeCell
    · decide +kernel
    · exact part53681
  · apply takeCell
    · decide +kernel
    · exact part53682
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53684
  · apply takeCell
    · decide +kernel
    · exact part53685
  · apply takeCell
    · decide +kernel
    · exact part53686
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53688
  · apply takeCell
    · decide +kernel
    · exact part53689
  · apply takeCell
    · decide +kernel
    · exact part53690
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53699 : scan (.fork 59 deck) 1 7 5 f53699 4 6557 8645 = true := by decide +kernel
theorem part53700 : scan (.fork 59 deck) 1 7 5 f53700 4 7557 8646 = true := by decide +kernel
theorem part53701 : scan (.fork 59 deck) 1 7 5 f53701 4 8557 8647 = true := by decide +kernel
theorem part53702 : scan (.fork 59 deck) 1 7 5 f53702 4 9557 8648 = true := by decide +kernel
theorem part53703 : scan (.fork 59 deck) 1 7 5 f53703 4 10557 8649 = true := by decide +kernel
theorem part53704 : scan (.fork 59 deck) 1 7 5 f53704 4 11557 8650 = true := by decide +kernel
theorem part53705 : scan (.fork 59 deck) 1 7 5 f53705 4 12557 8651 = true := by decide +kernel
theorem part1020420 : scan (.fork 59 deck) 1 7 4 f1020420 5 73557 86526 = true := by decide +kernel
theorem part1020423 : scan (.fork 59 deck) 1 7 4 f1020423 5 103557 86529 = true := by decide +kernel
theorem part1020424 : scan (.fork 59 deck) 1 7 4 f1020424 5 113557 86530 = true := by decide +kernel
theorem part1020427 : scan (.fork 59 deck) 1 7 4 f1020427 5 143557 86533 = true := by decide +kernel
theorem part1020428 : scan (.fork 59 deck) 1 7 4 f1020428 5 153557 86534 = true := by decide +kernel
theorem part1020429 : scan (.fork 59 deck) 1 7 4 f1020429 5 163557 86535 = true := by decide +kernel
theorem part53706 : scan (.fork 59 deck) 1 7 5 f53706 4 13557 8652 = true := by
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
    · exact part1020420
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1020423
  · apply takeCell
    · decide +kernel
    · exact part1020424
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1020427
  · apply takeCell
    · decide +kernel
    · exact part1020428
  · apply takeCell
    · decide +kernel
    · exact part1020429
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53707 : scan (.fork 59 deck) 1 7 5 f53707 4 14557 8653 = true := by decide +kernel
theorem part53708 : scan (.fork 59 deck) 1 7 5 f53708 4 15557 8654 = true := by decide +kernel
theorem part53709 : scan (.fork 59 deck) 1 7 5 f53709 4 16557 8655 = true := by decide +kernel
theorem part53710 : scan (.fork 59 deck) 1 7 5 f53710 4 17557 8656 = true := by decide +kernel
theorem part2826 : scan (.fork 59 deck) 1 7 6 f2826 3 1557 864 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53699
  · apply takeCell
    · decide +kernel
    · exact part53700
  · apply takeCell
    · decide +kernel
    · exact part53701
  · apply takeCell
    · decide +kernel
    · exact part53702
  · apply takeCell
    · decide +kernel
    · exact part53703
  · apply takeCell
    · decide +kernel
    · exact part53704
  · apply takeCell
    · decide +kernel
    · exact part53705
  · apply takeCell
    · decide +kernel
    · exact part53706
  · apply takeCell
    · decide +kernel
    · exact part53707
  · apply takeCell
    · decide +kernel
    · exact part53708
  · apply takeCell
    · decide +kernel
    · exact part53709
  · apply takeCell
    · decide +kernel
    · exact part53710
  · decide +kernel
  · decide +kernel

theorem part53720 : scan (.fork 59 deck) 1 7 5 f53720 4 8657 8657 = true := by decide +kernel
theorem part53722 : scan (.fork 59 deck) 1 7 5 f53722 4 10657 8659 = true := by decide +kernel
theorem part53723 : scan (.fork 59 deck) 1 7 5 f53723 4 11657 8660 = true := by decide +kernel
theorem part53724 : scan (.fork 59 deck) 1 7 5 f53724 4 12657 8661 = true := by decide +kernel
theorem part53725 : scan (.fork 59 deck) 1 7 5 f53725 4 13657 8662 = true := by decide +kernel
theorem part53726 : scan (.fork 59 deck) 1 7 5 f53726 4 14657 8663 = true := by decide +kernel
theorem part53727 : scan (.fork 59 deck) 1 7 5 f53727 4 15657 8664 = true := by decide +kernel
theorem part53728 : scan (.fork 59 deck) 1 7 5 f53728 4 16657 8665 = true := by decide +kernel
theorem part2827 : scan (.fork 59 deck) 1 7 6 f2827 3 1657 865 = true := by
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
    · exact part53720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53722
  · apply takeCell
    · decide +kernel
    · exact part53723
  · apply takeCell
    · decide +kernel
    · exact part53724
  · apply takeCell
    · decide +kernel
    · exact part53725
  · apply takeCell
    · decide +kernel
    · exact part53726
  · apply takeCell
    · decide +kernel
    · exact part53727
  · apply takeCell
    · decide +kernel
    · exact part53728
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53741 : scan (.fork 59 deck) 1 7 5 f53741 4 10757 8669 = true := by decide +kernel
theorem part53742 : scan (.fork 59 deck) 1 7 5 f53742 4 11757 8670 = true := by decide +kernel
theorem part53743 : scan (.fork 59 deck) 1 7 5 f53743 4 12757 8671 = true := by decide +kernel
theorem part53744 : scan (.fork 59 deck) 1 7 5 f53744 4 13757 8672 = true := by decide +kernel
theorem part53745 : scan (.fork 59 deck) 1 7 5 f53745 4 14757 8673 = true := by decide +kernel
theorem part53746 : scan (.fork 59 deck) 1 7 5 f53746 4 15757 8674 = true := by decide +kernel
theorem part53747 : scan (.fork 59 deck) 1 7 5 f53747 4 16757 8675 = true := by decide +kernel
theorem part53748 : scan (.fork 59 deck) 1 7 5 f53748 4 17757 8676 = true := by decide +kernel
theorem part53749 : scan (.fork 59 deck) 1 7 5 f53749 4 18757 8677 = true := by decide +kernel
theorem part2828 : scan (.fork 59 deck) 1 7 6 f2828 3 1757 866 = true := by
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
    · exact part53741
  · apply takeCell
    · decide +kernel
    · exact part53742
  · apply takeCell
    · decide +kernel
    · exact part53743
  · apply takeCell
    · decide +kernel
    · exact part53744
  · apply takeCell
    · decide +kernel
    · exact part53745
  · apply takeCell
    · decide +kernel
    · exact part53746
  · apply takeCell
    · decide +kernel
    · exact part53747
  · apply takeCell
    · decide +kernel
    · exact part53748
  · apply takeCell
    · decide +kernel
    · exact part53749
  · decide +kernel

theorem part148 : scan (.fork 59 deck) 1 7 7 f148 2 157 85 = true := by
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
    · exact part2819
  · apply takeCell
    · decide +kernel
    · exact part2820
  · apply takeCell
    · decide +kernel
    · exact part2821
  · apply takeCell
    · decide +kernel
    · exact part2822
  · apply takeCell
    · decide +kernel
    · exact part2823
  · apply takeCell
    · decide +kernel
    · exact part2824
  · apply takeCell
    · decide +kernel
    · exact part2825
  · apply takeCell
    · decide +kernel
    · exact part2826
  · apply takeCell
    · decide +kernel
    · exact part2827
  · apply takeCell
    · decide +kernel
    · exact part2828
  · decide +kernel
  · decide +kernel

theorem part2839 : scan (.fork 59 deck) 1 7 6 f2839 3 967 868 = true := by decide +kernel
theorem part53961 : scan (.fork 59 deck) 1 7 5 f53961 4 2067 8691 = true := by decide +kernel
theorem part53962 : scan (.fork 59 deck) 1 7 5 f53962 4 3067 8692 = true := by decide +kernel
theorem part53963 : scan (.fork 59 deck) 1 7 5 f53963 4 4067 8693 = true := by decide +kernel
theorem part53964 : scan (.fork 59 deck) 1 7 5 f53964 4 5067 8694 = true := by decide +kernel
theorem part53965 : scan (.fork 59 deck) 1 7 5 f53965 4 6067 8695 = true := by decide +kernel
theorem part53966 : scan (.fork 59 deck) 1 7 5 f53966 4 7067 8696 = true := by decide +kernel
theorem part53967 : scan (.fork 59 deck) 1 7 5 f53967 4 8067 8697 = true := by decide +kernel
theorem part53968 : scan (.fork 59 deck) 1 7 5 f53968 4 9067 8698 = true := by decide +kernel
theorem part53969 : scan (.fork 59 deck) 1 7 5 f53969 4 10067 8699 = true := by decide +kernel
theorem part2840 : scan (.fork 59 deck) 1 7 6 f2840 3 1067 869 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53961
  · apply takeCell
    · decide +kernel
    · exact part53962
  · apply takeCell
    · decide +kernel
    · exact part53963
  · apply takeCell
    · decide +kernel
    · exact part53964
  · apply takeCell
    · decide +kernel
    · exact part53965
  · apply takeCell
    · decide +kernel
    · exact part53966
  · apply takeCell
    · decide +kernel
    · exact part53967
  · apply takeCell
    · decide +kernel
    · exact part53968
  · apply takeCell
    · decide +kernel
    · exact part53969
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53981 : scan (.fork 59 deck) 1 7 5 f53981 4 3167 8702 = true := by decide +kernel
theorem part53983 : scan (.fork 59 deck) 1 7 5 f53983 4 5167 8704 = true := by decide +kernel
theorem part53984 : scan (.fork 59 deck) 1 7 5 f53984 4 6167 8705 = true := by decide +kernel
theorem part53985 : scan (.fork 59 deck) 1 7 5 f53985 4 7167 8706 = true := by decide +kernel
theorem part53986 : scan (.fork 59 deck) 1 7 5 f53986 4 8167 8707 = true := by decide +kernel
theorem part53987 : scan (.fork 59 deck) 1 7 5 f53987 4 9167 8708 = true := by decide +kernel
theorem part53988 : scan (.fork 59 deck) 1 7 5 f53988 4 10167 8709 = true := by decide +kernel
theorem part53989 : scan (.fork 59 deck) 1 7 5 f53989 4 11167 8710 = true := by decide +kernel
theorem part53990 : scan (.fork 59 deck) 1 7 5 f53990 4 12167 8711 = true := by decide +kernel
theorem part2841 : scan (.fork 59 deck) 1 7 6 f2841 3 1167 870 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53981
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53983
  · apply takeCell
    · decide +kernel
    · exact part53984
  · apply takeCell
    · decide +kernel
    · exact part53985
  · apply takeCell
    · decide +kernel
    · exact part53986
  · apply takeCell
    · decide +kernel
    · exact part53987
  · apply takeCell
    · decide +kernel
    · exact part53988
  · apply takeCell
    · decide +kernel
    · exact part53989
  · apply takeCell
    · decide +kernel
    · exact part53990
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part54000 : scan (.fork 59 deck) 1 7 5 f54000 4 3267 8712 = true := by decide +kernel
theorem part54001 : scan (.fork 59 deck) 1 7 5 f54001 4 4267 8713 = true := by decide +kernel
theorem part54002 : scan (.fork 59 deck) 1 7 5 f54002 4 5267 8714 = true := by decide +kernel
theorem part54003 : scan (.fork 59 deck) 1 7 5 f54003 4 6267 8715 = true := by decide +kernel
theorem part54004 : scan (.fork 59 deck) 1 7 5 f54004 4 7267 8716 = true := by decide +kernel
theorem part54005 : scan (.fork 59 deck) 1 7 5 f54005 4 8267 8717 = true := by decide +kernel
theorem part54006 : scan (.fork 59 deck) 1 7 5 f54006 4 9267 8718 = true := by decide +kernel
theorem part54007 : scan (.fork 59 deck) 1 7 5 f54007 4 10267 8719 = true := by decide +kernel
theorem part54008 : scan (.fork 59 deck) 1 7 5 f54008 4 11267 8720 = true := by decide +kernel
theorem part54009 : scan (.fork 59 deck) 1 7 5 f54009 4 12267 8721 = true := by decide +kernel
theorem part2842 : scan (.fork 59 deck) 1 7 6 f2842 3 1267 871 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54000
  · apply takeCell
    · decide +kernel
    · exact part54001
  · apply takeCell
    · decide +kernel
    · exact part54002
  · apply takeCell
    · decide +kernel
    · exact part54003
  · apply takeCell
    · decide +kernel
    · exact part54004
  · apply takeCell
    · decide +kernel
    · exact part54005
  · apply takeCell
    · decide +kernel
    · exact part54006
  · apply takeCell
    · decide +kernel
    · exact part54007
  · apply takeCell
    · decide +kernel
    · exact part54008
  · apply takeCell
    · decide +kernel
    · exact part54009
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part54020 : scan (.fork 59 deck) 1 7 5 f54020 4 4367 8723 = true := by decide +kernel
theorem part54021 : scan (.fork 59 deck) 1 7 5 f54021 4 5367 8724 = true := by decide +kernel
theorem part54023 : scan (.fork 59 deck) 1 7 5 f54023 4 7367 8726 = true := by decide +kernel
theorem part54024 : scan (.fork 59 deck) 1 7 5 f54024 4 8367 8727 = true := by decide +kernel
theorem part54025 : scan (.fork 59 deck) 1 7 5 f54025 4 9367 8728 = true := by decide +kernel
theorem part54026 : scan (.fork 59 deck) 1 7 5 f54026 4 10367 8729 = true := by decide +kernel
theorem part54027 : scan (.fork 59 deck) 1 7 5 f54027 4 11367 8730 = true := by decide +kernel
theorem part54028 : scan (.fork 59 deck) 1 7 5 f54028 4 12367 8731 = true := by decide +kernel
theorem part54029 : scan (.fork 59 deck) 1 7 5 f54029 4 13367 8732 = true := by decide +kernel
theorem part2843 : scan (.fork 59 deck) 1 7 6 f2843 3 1367 872 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54020
  · apply takeCell
    · decide +kernel
    · exact part54021
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54023
  · apply takeCell
    · decide +kernel
    · exact part54024
  · apply takeCell
    · decide +kernel
    · exact part54025
  · apply takeCell
    · decide +kernel
    · exact part54026
  · apply takeCell
    · decide +kernel
    · exact part54027
  · apply takeCell
    · decide +kernel
    · exact part54028
  · apply takeCell
    · decide +kernel
    · exact part54029
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part54039 : scan (.fork 59 deck) 1 7 5 f54039 4 4467 8733 = true := by decide +kernel
theorem part54040 : scan (.fork 59 deck) 1 7 5 f54040 4 5467 8734 = true := by decide +kernel
theorem part54041 : scan (.fork 59 deck) 1 7 5 f54041 4 6467 8735 = true := by decide +kernel
theorem part54042 : scan (.fork 59 deck) 1 7 5 f54042 4 7467 8736 = true := by decide +kernel
theorem part54043 : scan (.fork 59 deck) 1 7 5 f54043 4 8467 8737 = true := by decide +kernel
theorem part54044 : scan (.fork 59 deck) 1 7 5 f54044 4 9467 8738 = true := by decide +kernel
theorem part54045 : scan (.fork 59 deck) 1 7 5 f54045 4 10467 8739 = true := by decide +kernel
theorem part54046 : scan (.fork 59 deck) 1 7 5 f54046 4 11467 8740 = true := by decide +kernel
theorem part54048 : scan (.fork 59 deck) 1 7 5 f54048 4 13467 8742 = true := by decide +kernel
theorem part54049 : scan (.fork 59 deck) 1 7 5 f54049 4 14467 8743 = true := by decide +kernel
theorem part2844 : scan (.fork 59 deck) 1 7 6 f2844 3 1467 873 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54039
  · apply takeCell
    · decide +kernel
    · exact part54040
  · apply takeCell
    · decide +kernel
    · exact part54041
  · apply takeCell
    · decide +kernel
    · exact part54042
  · apply takeCell
    · decide +kernel
    · exact part54043
  · apply takeCell
    · decide +kernel
    · exact part54044
  · apply takeCell
    · decide +kernel
    · exact part54045
  · apply takeCell
    · decide +kernel
    · exact part54046
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54048
  · apply takeCell
    · decide +kernel
    · exact part54049
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part54060 : scan (.fork 59 deck) 1 7 5 f54060 4 6567 8745 = true := by decide +kernel
theorem part54061 : scan (.fork 59 deck) 1 7 5 f54061 4 7567 8746 = true := by decide +kernel
theorem part54062 : scan (.fork 59 deck) 1 7 5 f54062 4 8567 8747 = true := by decide +kernel
theorem part54063 : scan (.fork 59 deck) 1 7 5 f54063 4 9567 8748 = true := by decide +kernel
theorem part54064 : scan (.fork 59 deck) 1 7 5 f54064 4 10567 8749 = true := by decide +kernel
theorem part54065 : scan (.fork 59 deck) 1 7 5 f54065 4 11567 8750 = true := by decide +kernel
theorem part54066 : scan (.fork 59 deck) 1 7 5 f54066 4 12567 8751 = true := by decide +kernel
theorem part54067 : scan (.fork 59 deck) 1 7 5 f54067 4 13567 8752 = true := by decide +kernel
theorem part54068 : scan (.fork 59 deck) 1 7 5 f54068 4 14567 8753 = true := by decide +kernel
theorem part54069 : scan (.fork 59 deck) 1 7 5 f54069 4 15567 8754 = true := by decide +kernel
theorem part54070 : scan (.fork 59 deck) 1 7 5 f54070 4 16567 8755 = true := by decide +kernel
theorem part2845 : scan (.fork 59 deck) 1 7 6 f2845 3 1567 874 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54060
  · apply takeCell
    · decide +kernel
    · exact part54061
  · apply takeCell
    · decide +kernel
    · exact part54062
  · apply takeCell
    · decide +kernel
    · exact part54063
  · apply takeCell
    · decide +kernel
    · exact part54064
  · apply takeCell
    · decide +kernel
    · exact part54065
  · apply takeCell
    · decide +kernel
    · exact part54066
  · apply takeCell
    · decide +kernel
    · exact part54067
  · apply takeCell
    · decide +kernel
    · exact part54068
  · apply takeCell
    · decide +kernel
    · exact part54069
  · apply takeCell
    · decide +kernel
    · exact part54070
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part54079 : scan (.fork 59 deck) 1 7 5 f54079 4 6667 8755 = true := by decide +kernel
theorem part54080 : scan (.fork 59 deck) 1 7 5 f54080 4 7667 8756 = true := by decide +kernel
theorem part54081 : scan (.fork 59 deck) 1 7 5 f54081 4 8667 8757 = true := by decide +kernel
theorem part54082 : scan (.fork 59 deck) 1 7 5 f54082 4 9667 8758 = true := by decide +kernel
theorem part54083 : scan (.fork 59 deck) 1 7 5 f54083 4 10667 8759 = true := by decide +kernel
theorem part54084 : scan (.fork 59 deck) 1 7 5 f54084 4 11667 8760 = true := by decide +kernel
theorem part54085 : scan (.fork 59 deck) 1 7 5 f54085 4 12667 8761 = true := by decide +kernel
theorem part54086 : scan (.fork 59 deck) 1 7 5 f54086 4 13667 8762 = true := by decide +kernel
theorem part54087 : scan (.fork 59 deck) 1 7 5 f54087 4 14667 8763 = true := by decide +kernel
theorem part54088 : scan (.fork 59 deck) 1 7 5 f54088 4 15667 8764 = true := by decide +kernel
theorem part54089 : scan (.fork 59 deck) 1 7 5 f54089 4 16667 8765 = true := by decide +kernel
theorem part2846 : scan (.fork 59 deck) 1 7 6 f2846 3 1667 875 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54079
  · apply takeCell
    · decide +kernel
    · exact part54080
  · apply takeCell
    · decide +kernel
    · exact part54081
  · apply takeCell
    · decide +kernel
    · exact part54082
  · apply takeCell
    · decide +kernel
    · exact part54083
  · apply takeCell
    · decide +kernel
    · exact part54084
  · apply takeCell
    · decide +kernel
    · exact part54085
  · apply takeCell
    · decide +kernel
    · exact part54086
  · apply takeCell
    · decide +kernel
    · exact part54087
  · apply takeCell
    · decide +kernel
    · exact part54088
  · apply takeCell
    · decide +kernel
    · exact part54089
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part54102 : scan (.fork 59 deck) 1 7 5 f54102 4 10767 8769 = true := by decide +kernel
theorem part54103 : scan (.fork 59 deck) 1 7 5 f54103 4 11767 8770 = true := by decide +kernel
theorem part54104 : scan (.fork 59 deck) 1 7 5 f54104 4 12767 8771 = true := by decide +kernel
theorem part54105 : scan (.fork 59 deck) 1 7 5 f54105 4 13767 8772 = true := by decide +kernel
theorem part54107 : scan (.fork 59 deck) 1 7 5 f54107 4 15767 8774 = true := by decide +kernel
theorem part54109 : scan (.fork 59 deck) 1 7 5 f54109 4 17767 8776 = true := by decide +kernel
theorem part54110 : scan (.fork 59 deck) 1 7 5 f54110 4 18767 8777 = true := by decide +kernel
theorem part2847 : scan (.fork 59 deck) 1 7 6 f2847 3 1767 876 = true := by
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
    · exact part54102
  · apply takeCell
    · decide +kernel
    · exact part54103
  · apply takeCell
    · decide +kernel
    · exact part54104
  · apply takeCell
    · decide +kernel
    · exact part54105
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54107
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54109
  · apply takeCell
    · decide +kernel
    · exact part54110
  · decide +kernel

theorem part54119 : scan (.fork 59 deck) 1 7 5 f54119 4 8867 8777 = true := by decide +kernel
theorem part54120 : scan (.fork 59 deck) 1 7 5 f54120 4 9867 8778 = true := by decide +kernel
theorem part54121 : scan (.fork 59 deck) 1 7 5 f54121 4 10867 8779 = true := by decide +kernel
theorem part54123 : scan (.fork 59 deck) 1 7 5 f54123 4 12867 8781 = true := by decide +kernel
theorem part54124 : scan (.fork 59 deck) 1 7 5 f54124 4 13867 8782 = true := by decide +kernel
theorem part54125 : scan (.fork 59 deck) 1 7 5 f54125 4 14867 8783 = true := by decide +kernel
theorem part54127 : scan (.fork 59 deck) 1 7 5 f54127 4 16867 8785 = true := by decide +kernel
theorem part54128 : scan (.fork 59 deck) 1 7 5 f54128 4 17867 8786 = true := by decide +kernel
theorem part54129 : scan (.fork 59 deck) 1 7 5 f54129 4 18867 8787 = true := by decide +kernel
theorem part2848 : scan (.fork 59 deck) 1 7 6 f2848 3 1867 877 = true := by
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
    · exact part54119
  · apply takeCell
    · decide +kernel
    · exact part54120
  · apply takeCell
    · decide +kernel
    · exact part54121
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54123
  · apply takeCell
    · decide +kernel
    · exact part54124
  · apply takeCell
    · decide +kernel
    · exact part54125
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54127
  · apply takeCell
    · decide +kernel
    · exact part54128
  · apply takeCell
    · decide +kernel
    · exact part54129
  · decide +kernel

theorem part54140 : scan (.fork 59 deck) 1 7 5 f54140 4 10967 8789 = true := by decide +kernel
theorem part54141 : scan (.fork 59 deck) 1 7 5 f54141 4 11967 8790 = true := by decide +kernel
theorem part54142 : scan (.fork 59 deck) 1 7 5 f54142 4 12967 8791 = true := by decide +kernel
theorem part54144 : scan (.fork 59 deck) 1 7 5 f54144 4 14967 8793 = true := by decide +kernel
theorem part54145 : scan (.fork 59 deck) 1 7 5 f54145 4 15967 8794 = true := by decide +kernel
theorem part54147 : scan (.fork 59 deck) 1 7 5 f54147 4 17967 8796 = true := by decide +kernel
theorem part54148 : scan (.fork 59 deck) 1 7 5 f54148 4 18967 8797 = true := by decide +kernel
theorem part2849 : scan (.fork 59 deck) 1 7 6 f2849 3 1967 878 = true := by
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
    · exact part54140
  · apply takeCell
    · decide +kernel
    · exact part54141
  · apply takeCell
    · decide +kernel
    · exact part54142
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54144
  · apply takeCell
    · decide +kernel
    · exact part54145
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part54147
  · apply takeCell
    · decide +kernel
    · exact part54148
  · decide +kernel

theorem part149 : scan (.fork 59 deck) 1 7 7 f149 2 167 86 = true := by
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
    · exact part2839
  · apply takeCell
    · decide +kernel
    · exact part2840
  · apply takeCell
    · decide +kernel
    · exact part2841
  · apply takeCell
    · decide +kernel
    · exact part2842
  · apply takeCell
    · decide +kernel
    · exact part2843
  · apply takeCell
    · decide +kernel
    · exact part2844
  · apply takeCell
    · decide +kernel
    · exact part2845
  · apply takeCell
    · decide +kernel
    · exact part2846
  · apply takeCell
    · decide +kernel
    · exact part2847
  · apply takeCell
    · decide +kernel
    · exact part2848
  · apply takeCell
    · decide +kernel
    · exact part2849

theorem part7 : scan (.fork 59 deck) 1 7 8 f7 1 7 7 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part133
  · apply takeCell
    · decide +kernel
    · exact part134
  · apply takeCell
    · decide +kernel
    · exact part135
  · apply takeCell
    · decide +kernel
    · exact part136
  · apply takeCell
    · decide +kernel
    · exact part137
  · apply takeCell
    · decide +kernel
    · exact part138
  · apply takeCell
    · decide +kernel
    · exact part139
  · apply takeCell
    · decide +kernel
    · exact part140
  · apply takeCell
    · decide +kernel
    · exact part141
  · apply takeCell
    · decide +kernel
    · exact part142
  · apply takeCell
    · decide +kernel
    · exact part143
  · apply takeCell
    · decide +kernel
    · exact part144
  · apply takeCell
    · decide +kernel
    · exact part145
  · apply takeCell
    · decide +kernel
    · exact part146
  · apply takeCell
    · decide +kernel
    · exact part147
  · apply takeCell
    · decide +kernel
    · exact part148
  · apply takeCell
    · decide +kernel
    · exact part149
  · decide +kernel
  · decide +kernel

end FourPhase.Prefix.Numeric.CardsSeven
