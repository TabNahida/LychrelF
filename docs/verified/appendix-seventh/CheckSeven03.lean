import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part57 : scan (.fork 59 deck) 1 7 7 f57 2 3 30 = true := by decide +kernel
theorem part20962 : scan (.fork 59 deck) 1 7 5 f20962 4 5113 3115 = true := by decide +kernel
theorem part20963 : scan (.fork 59 deck) 1 7 5 f20963 4 6113 3116 = true := by decide +kernel
theorem part20964 : scan (.fork 59 deck) 1 7 5 f20964 4 7113 3117 = true := by decide +kernel
theorem part20965 : scan (.fork 59 deck) 1 7 5 f20965 4 8113 3118 = true := by decide +kernel
theorem part20966 : scan (.fork 59 deck) 1 7 5 f20966 4 9113 3119 = true := by decide +kernel
theorem part20967 : scan (.fork 59 deck) 1 7 5 f20967 4 10113 3120 = true := by decide +kernel
theorem part20968 : scan (.fork 59 deck) 1 7 5 f20968 4 11113 3121 = true := by decide +kernel
theorem part20969 : scan (.fork 59 deck) 1 7 5 f20969 4 12113 3122 = true := by decide +kernel
theorem part1103 : scan (.fork 59 deck) 1 7 6 f1103 3 113 311 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20962
  · apply takeCell
    · decide +kernel
    · exact part20963
  · apply takeCell
    · decide +kernel
    · exact part20964
  · apply takeCell
    · decide +kernel
    · exact part20965
  · apply takeCell
    · decide +kernel
    · exact part20966
  · apply takeCell
    · decide +kernel
    · exact part20967
  · apply takeCell
    · decide +kernel
    · exact part20968
  · apply takeCell
    · decide +kernel
    · exact part20969
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1104 : scan (.fork 59 deck) 1 7 6 f1104 3 213 312 = true := by decide +kernel
theorem part20999 : scan (.fork 59 deck) 1 7 5 f20999 4 4313 3134 = true := by decide +kernel
theorem part399002 : scan (.fork 59 deck) 1 7 4 f399002 5 25313 31352 = true := by decide +kernel
theorem part399004 : scan (.fork 59 deck) 1 7 4 f399004 5 45313 31354 = true := by decide +kernel
theorem part399005 : scan (.fork 59 deck) 1 7 4 f399005 5 55313 31355 = true := by decide +kernel
theorem part399006 : scan (.fork 59 deck) 1 7 4 f399006 5 65313 31356 = true := by decide +kernel
theorem part399007 : scan (.fork 59 deck) 1 7 4 f399007 5 75313 31357 = true := by decide +kernel
theorem part399009 : scan (.fork 59 deck) 1 7 4 f399009 5 95313 31359 = true := by decide +kernel
theorem part21000 : scan (.fork 59 deck) 1 7 5 f21000 4 5313 3135 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part399002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part399004
  · apply takeCell
    · decide +kernel
    · exact part399005
  · apply takeCell
    · decide +kernel
    · exact part399006
  · apply takeCell
    · decide +kernel
    · exact part399007
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part399009
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part21001 : scan (.fork 59 deck) 1 7 5 f21001 4 6313 3136 = true := by decide +kernel
theorem part21002 : scan (.fork 59 deck) 1 7 5 f21002 4 7313 3137 = true := by decide +kernel
theorem part21003 : scan (.fork 59 deck) 1 7 5 f21003 4 8313 3138 = true := by decide +kernel
theorem part1105 : scan (.fork 59 deck) 1 7 6 f1105 3 313 313 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20999
  · apply takeCell
    · decide +kernel
    · exact part21000
  · apply takeCell
    · decide +kernel
    · exact part21001
  · apply takeCell
    · decide +kernel
    · exact part21002
  · apply takeCell
    · decide +kernel
    · exact part21003
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1106 : scan (.fork 59 deck) 1 7 6 f1106 3 413 314 = true := by decide +kernel
theorem part1107 : scan (.fork 59 deck) 1 7 6 f1107 3 513 315 = true := by decide +kernel
theorem part1108 : scan (.fork 59 deck) 1 7 6 f1108 3 613 316 = true := by decide +kernel
theorem part1109 : scan (.fork 59 deck) 1 7 6 f1109 3 713 317 = true := by decide +kernel
theorem part1110 : scan (.fork 59 deck) 1 7 6 f1110 3 813 318 = true := by decide +kernel
theorem part1111 : scan (.fork 59 deck) 1 7 6 f1111 3 913 319 = true := by decide +kernel
theorem part1112 : scan (.fork 59 deck) 1 7 6 f1112 3 1013 320 = true := by decide +kernel
theorem part21156 : scan (.fork 59 deck) 1 7 5 f21156 4 10113 3219 = true := by decide +kernel
theorem part21160 : scan (.fork 59 deck) 1 7 5 f21160 4 14113 3223 = true := by decide +kernel
theorem part21162 : scan (.fork 59 deck) 1 7 5 f21162 4 16113 3225 = true := by decide +kernel
theorem part21164 : scan (.fork 59 deck) 1 7 5 f21164 4 18113 3227 = true := by decide +kernel
theorem part1113 : scan (.fork 59 deck) 1 7 6 f1113 3 1113 321 = true := by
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
    · exact part21156
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21162
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21164
  · decide +kernel

theorem part21166 : scan (.fork 59 deck) 1 7 5 f21166 4 1213 3220 = true := by decide +kernel
theorem part21167 : scan (.fork 59 deck) 1 7 5 f21167 4 2213 3221 = true := by decide +kernel
theorem part21168 : scan (.fork 59 deck) 1 7 5 f21168 4 3213 3222 = true := by decide +kernel
theorem part21178 : scan (.fork 59 deck) 1 7 5 f21178 4 13213 3232 = true := by decide +kernel
theorem part1114 : scan (.fork 59 deck) 1 7 6 f1114 3 1213 322 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part21166
  · apply takeCell
    · decide +kernel
    · exact part21167
  · apply takeCell
    · decide +kernel
    · exact part21168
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
    · exact part21178
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1115 : scan (.fork 59 deck) 1 7 6 f1115 3 1313 323 = true := by decide +kernel
theorem part1116 : scan (.fork 59 deck) 1 7 6 f1116 3 1413 324 = true := by decide +kernel
theorem part1117 : scan (.fork 59 deck) 1 7 6 f1117 3 1513 325 = true := by decide +kernel
theorem part21243 : scan (.fork 59 deck) 1 7 5 f21243 4 2613 3261 = true := by decide +kernel
theorem part21248 : scan (.fork 59 deck) 1 7 5 f21248 4 7613 3266 = true := by decide +kernel
theorem part21250 : scan (.fork 59 deck) 1 7 5 f21250 4 9613 3268 = true := by decide +kernel
theorem part21252 : scan (.fork 59 deck) 1 7 5 f21252 4 11613 3270 = true := by decide +kernel
theorem part21253 : scan (.fork 59 deck) 1 7 5 f21253 4 12613 3271 = true := by decide +kernel
theorem part21254 : scan (.fork 59 deck) 1 7 5 f21254 4 13613 3272 = true := by decide +kernel
theorem part1118 : scan (.fork 59 deck) 1 7 6 f1118 3 1613 326 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21243
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21248
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21250
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21252
  · apply takeCell
    · decide +kernel
    · exact part21253
  · apply takeCell
    · decide +kernel
    · exact part21254
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1119 : scan (.fork 59 deck) 1 7 6 f1119 3 1713 327 = true := by decide +kernel
theorem part21281 : scan (.fork 59 deck) 1 7 5 f21281 4 2813 3281 = true := by decide +kernel
theorem part21282 : scan (.fork 59 deck) 1 7 5 f21282 4 3813 3282 = true := by decide +kernel
theorem part404382 : scan (.fork 59 deck) 1 7 4 f404382 5 54813 32835 = true := by decide +kernel
theorem part404392 : scan (.fork 59 deck) 1 7 4 f404392 5 154813 32845 = true := by decide +kernel
theorem part404393 : scan (.fork 59 deck) 1 7 4 f404393 5 164813 32846 = true := by decide +kernel
theorem part404394 : scan (.fork 59 deck) 1 7 4 f404394 5 174813 32847 = true := by decide +kernel
theorem part404395 : scan (.fork 59 deck) 1 7 4 f404395 5 184813 32848 = true := by decide +kernel
theorem part21283 : scan (.fork 59 deck) 1 7 5 f21283 4 4813 3283 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part404382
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
    · exact part404392
  · apply takeCell
    · decide +kernel
    · exact part404393
  · apply takeCell
    · decide +kernel
    · exact part404394
  · apply takeCell
    · decide +kernel
    · exact part404395

theorem part21284 : scan (.fork 59 deck) 1 7 5 f21284 4 5813 3284 = true := by decide +kernel
theorem part21285 : scan (.fork 59 deck) 1 7 5 f21285 4 6813 3285 = true := by decide +kernel
theorem part21288 : scan (.fork 59 deck) 1 7 5 f21288 4 9813 3288 = true := by decide +kernel
theorem part21291 : scan (.fork 59 deck) 1 7 5 f21291 4 12813 3291 = true := by decide +kernel
theorem part21292 : scan (.fork 59 deck) 1 7 5 f21292 4 13813 3292 = true := by decide +kernel
theorem part21294 : scan (.fork 59 deck) 1 7 5 f21294 4 15813 3294 = true := by decide +kernel
theorem part21297 : scan (.fork 59 deck) 1 7 5 f21297 4 18813 3297 = true := by decide +kernel
theorem part21298 : scan (.fork 59 deck) 1 7 5 f21298 4 19813 3298 = true := by decide +kernel
theorem part1120 : scan (.fork 59 deck) 1 7 6 f1120 3 1813 328 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21281
  · apply takeCell
    · decide +kernel
    · exact part21282
  · apply takeCell
    · decide +kernel
    · exact part21283
  · apply takeCell
    · decide +kernel
    · exact part21284
  · apply takeCell
    · decide +kernel
    · exact part21285
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21288
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21291
  · apply takeCell
    · decide +kernel
    · exact part21292
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21294
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21297
  · apply takeCell
    · decide +kernel
    · exact part21298

theorem part58 : scan (.fork 59 deck) 1 7 7 f58 2 13 31 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1103
  · apply takeCell
    · decide +kernel
    · exact part1104
  · apply takeCell
    · decide +kernel
    · exact part1105
  · apply takeCell
    · decide +kernel
    · exact part1106
  · apply takeCell
    · decide +kernel
    · exact part1107
  · apply takeCell
    · decide +kernel
    · exact part1108
  · apply takeCell
    · decide +kernel
    · exact part1109
  · apply takeCell
    · decide +kernel
    · exact part1110
  · apply takeCell
    · decide +kernel
    · exact part1111
  · apply takeCell
    · decide +kernel
    · exact part1112
  · apply takeCell
    · decide +kernel
    · exact part1113
  · apply takeCell
    · decide +kernel
    · exact part1114
  · apply takeCell
    · decide +kernel
    · exact part1115
  · apply takeCell
    · decide +kernel
    · exact part1116
  · apply takeCell
    · decide +kernel
    · exact part1117
  · apply takeCell
    · decide +kernel
    · exact part1118
  · apply takeCell
    · decide +kernel
    · exact part1119
  · apply takeCell
    · decide +kernel
    · exact part1120

theorem part61 : scan (.fork 59 deck) 1 7 7 f61 2 43 34 = true := by decide +kernel
theorem part22411 : scan (.fork 59 deck) 1 7 5 f22411 4 10153 3520 = true := by decide +kernel
theorem part425850 : scan (.fork 59 deck) 1 7 4 f425850 5 42153 35223 = true := by decide +kernel
theorem part425851 : scan (.fork 59 deck) 1 7 4 f425851 5 52153 35224 = true := by decide +kernel
theorem part425852 : scan (.fork 59 deck) 1 7 4 f425852 5 62153 35225 = true := by decide +kernel
theorem part425853 : scan (.fork 59 deck) 1 7 4 f425853 5 72153 35226 = true := by decide +kernel
theorem part22413 : scan (.fork 59 deck) 1 7 5 f22413 4 12153 3522 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part425850
  · apply takeCell
    · decide +kernel
    · exact part425851
  · apply takeCell
    · decide +kernel
    · exact part425852
  · apply takeCell
    · decide +kernel
    · exact part425853
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22415 : scan (.fork 59 deck) 1 7 5 f22415 4 14153 3524 = true := by decide +kernel
theorem part22417 : scan (.fork 59 deck) 1 7 5 f22417 4 16153 3526 = true := by decide +kernel
theorem part1179 : scan (.fork 59 deck) 1 7 6 f1179 3 153 351 = true := by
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
    · exact part22411
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22413
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22415
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22417
  · decide +kernel
  · decide +kernel

theorem part22420 : scan (.fork 59 deck) 1 7 5 f22420 4 253 3520 = true := by decide +kernel
theorem part22421 : scan (.fork 59 deck) 1 7 5 f22421 4 1253 3521 = true := by decide +kernel
theorem part22422 : scan (.fork 59 deck) 1 7 5 f22422 4 2253 3522 = true := by decide +kernel
theorem part22423 : scan (.fork 59 deck) 1 7 5 f22423 4 3253 3523 = true := by decide +kernel
theorem part22424 : scan (.fork 59 deck) 1 7 5 f22424 4 4253 3524 = true := by decide +kernel
theorem part22425 : scan (.fork 59 deck) 1 7 5 f22425 4 5253 3525 = true := by decide +kernel
theorem part22426 : scan (.fork 59 deck) 1 7 5 f22426 4 6253 3526 = true := by decide +kernel
theorem part22427 : scan (.fork 59 deck) 1 7 5 f22427 4 7253 3527 = true := by decide +kernel
theorem part22429 : scan (.fork 59 deck) 1 7 5 f22429 4 9253 3529 = true := by decide +kernel
theorem part22430 : scan (.fork 59 deck) 1 7 5 f22430 4 10253 3530 = true := by decide +kernel
theorem part1180 : scan (.fork 59 deck) 1 7 6 f1180 3 253 352 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part22420
  · apply takeCell
    · decide +kernel
    · exact part22421
  · apply takeCell
    · decide +kernel
    · exact part22422
  · apply takeCell
    · decide +kernel
    · exact part22423
  · apply takeCell
    · decide +kernel
    · exact part22424
  · apply takeCell
    · decide +kernel
    · exact part22425
  · apply takeCell
    · decide +kernel
    · exact part22426
  · apply takeCell
    · decide +kernel
    · exact part22427
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22429
  · apply takeCell
    · decide +kernel
    · exact part22430
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22440 : scan (.fork 59 deck) 1 7 5 f22440 4 1353 3531 = true := by decide +kernel
theorem part22441 : scan (.fork 59 deck) 1 7 5 f22441 4 2353 3532 = true := by decide +kernel
theorem part22447 : scan (.fork 59 deck) 1 7 5 f22447 4 8353 3538 = true := by decide +kernel
theorem part1181 : scan (.fork 59 deck) 1 7 6 f1181 3 353 353 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22440
  · apply takeCell
    · decide +kernel
    · exact part22441
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22447
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22460 : scan (.fork 59 deck) 1 7 5 f22460 4 2453 3542 = true := by decide +kernel
theorem part22462 : scan (.fork 59 deck) 1 7 5 f22462 4 4453 3544 = true := by decide +kernel
theorem part22463 : scan (.fork 59 deck) 1 7 5 f22463 4 5453 3545 = true := by decide +kernel
theorem part22465 : scan (.fork 59 deck) 1 7 5 f22465 4 7453 3547 = true := by decide +kernel
theorem part22467 : scan (.fork 59 deck) 1 7 5 f22467 4 9453 3549 = true := by decide +kernel
theorem part1182 : scan (.fork 59 deck) 1 7 6 f1182 3 453 354 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22460
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22462
  · apply takeCell
    · decide +kernel
    · exact part22463
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22465
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22467
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22480 : scan (.fork 59 deck) 1 7 5 f22480 4 3553 3553 = true := by decide +kernel
theorem part22481 : scan (.fork 59 deck) 1 7 5 f22481 4 4553 3554 = true := by decide +kernel
theorem part22482 : scan (.fork 59 deck) 1 7 5 f22482 4 5553 3555 = true := by decide +kernel
theorem part22483 : scan (.fork 59 deck) 1 7 5 f22483 4 6553 3556 = true := by decide +kernel
theorem part22484 : scan (.fork 59 deck) 1 7 5 f22484 4 7553 3557 = true := by decide +kernel
theorem part22485 : scan (.fork 59 deck) 1 7 5 f22485 4 8553 3558 = true := by decide +kernel
theorem part22486 : scan (.fork 59 deck) 1 7 5 f22486 4 9553 3559 = true := by decide +kernel
theorem part22487 : scan (.fork 59 deck) 1 7 5 f22487 4 10553 3560 = true := by decide +kernel
theorem part22488 : scan (.fork 59 deck) 1 7 5 f22488 4 11553 3561 = true := by decide +kernel
theorem part22489 : scan (.fork 59 deck) 1 7 5 f22489 4 12553 3562 = true := by decide +kernel
theorem part1183 : scan (.fork 59 deck) 1 7 6 f1183 3 553 355 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22480
  · apply takeCell
    · decide +kernel
    · exact part22481
  · apply takeCell
    · decide +kernel
    · exact part22482
  · apply takeCell
    · decide +kernel
    · exact part22483
  · apply takeCell
    · decide +kernel
    · exact part22484
  · apply takeCell
    · decide +kernel
    · exact part22485
  · apply takeCell
    · decide +kernel
    · exact part22486
  · apply takeCell
    · decide +kernel
    · exact part22487
  · apply takeCell
    · decide +kernel
    · exact part22488
  · apply takeCell
    · decide +kernel
    · exact part22489
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22501 : scan (.fork 59 deck) 1 7 5 f22501 4 5653 3565 = true := by decide +kernel
theorem part22502 : scan (.fork 59 deck) 1 7 5 f22502 4 6653 3566 = true := by decide +kernel
theorem part22503 : scan (.fork 59 deck) 1 7 5 f22503 4 7653 3567 = true := by decide +kernel
theorem part22504 : scan (.fork 59 deck) 1 7 5 f22504 4 8653 3568 = true := by decide +kernel
theorem part22505 : scan (.fork 59 deck) 1 7 5 f22505 4 9653 3569 = true := by decide +kernel
theorem part22506 : scan (.fork 59 deck) 1 7 5 f22506 4 10653 3570 = true := by decide +kernel
theorem part22508 : scan (.fork 59 deck) 1 7 5 f22508 4 12653 3572 = true := by decide +kernel
theorem part22509 : scan (.fork 59 deck) 1 7 5 f22509 4 13653 3573 = true := by decide +kernel
theorem part22510 : scan (.fork 59 deck) 1 7 5 f22510 4 14653 3574 = true := by decide +kernel
theorem part1184 : scan (.fork 59 deck) 1 7 6 f1184 3 653 356 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22501
  · apply takeCell
    · decide +kernel
    · exact part22502
  · apply takeCell
    · decide +kernel
    · exact part22503
  · apply takeCell
    · decide +kernel
    · exact part22504
  · apply takeCell
    · decide +kernel
    · exact part22505
  · apply takeCell
    · decide +kernel
    · exact part22506
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22508
  · apply takeCell
    · decide +kernel
    · exact part22509
  · apply takeCell
    · decide +kernel
    · exact part22510
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22520 : scan (.fork 59 deck) 1 7 5 f22520 4 5753 3575 = true := by decide +kernel
theorem part22524 : scan (.fork 59 deck) 1 7 5 f22524 4 9753 3579 = true := by decide +kernel
theorem part22525 : scan (.fork 59 deck) 1 7 5 f22525 4 10753 3580 = true := by decide +kernel
theorem part1185 : scan (.fork 59 deck) 1 7 6 f1185 3 753 357 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22520
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22524
  · apply takeCell
    · decide +kernel
    · exact part22525
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22540 : scan (.fork 59 deck) 1 7 5 f22540 4 6853 3586 = true := by decide +kernel
theorem part22541 : scan (.fork 59 deck) 1 7 5 f22541 4 7853 3587 = true := by decide +kernel
theorem part22542 : scan (.fork 59 deck) 1 7 5 f22542 4 8853 3588 = true := by decide +kernel
theorem part22543 : scan (.fork 59 deck) 1 7 5 f22543 4 9853 3589 = true := by decide +kernel
theorem part22544 : scan (.fork 59 deck) 1 7 5 f22544 4 10853 3590 = true := by decide +kernel
theorem part22546 : scan (.fork 59 deck) 1 7 5 f22546 4 12853 3592 = true := by decide +kernel
theorem part22547 : scan (.fork 59 deck) 1 7 5 f22547 4 13853 3593 = true := by decide +kernel
theorem part22548 : scan (.fork 59 deck) 1 7 5 f22548 4 14853 3594 = true := by decide +kernel
theorem part22550 : scan (.fork 59 deck) 1 7 5 f22550 4 16853 3596 = true := by decide +kernel
theorem part1186 : scan (.fork 59 deck) 1 7 6 f1186 3 853 358 = true := by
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
    · exact part22540
  · apply takeCell
    · decide +kernel
    · exact part22541
  · apply takeCell
    · decide +kernel
    · exact part22542
  · apply takeCell
    · decide +kernel
    · exact part22543
  · apply takeCell
    · decide +kernel
    · exact part22544
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22546
  · apply takeCell
    · decide +kernel
    · exact part22547
  · apply takeCell
    · decide +kernel
    · exact part22548
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22550
  · decide +kernel
  · decide +kernel

theorem part22560 : scan (.fork 59 deck) 1 7 5 f22560 4 7953 3597 = true := by decide +kernel
theorem part22561 : scan (.fork 59 deck) 1 7 5 f22561 4 8953 3598 = true := by decide +kernel
theorem part22562 : scan (.fork 59 deck) 1 7 5 f22562 4 9953 3599 = true := by decide +kernel
theorem part22564 : scan (.fork 59 deck) 1 7 5 f22564 4 11953 3601 = true := by decide +kernel
theorem part1187 : scan (.fork 59 deck) 1 7 6 f1187 3 953 359 = true := by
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
    · exact part22560
  · apply takeCell
    · decide +kernel
    · exact part22561
  · apply takeCell
    · decide +kernel
    · exact part22562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22564
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22580 : scan (.fork 59 deck) 1 7 5 f22580 4 9053 3608 = true := by decide +kernel
theorem part22582 : scan (.fork 59 deck) 1 7 5 f22582 4 11053 3610 = true := by decide +kernel
theorem part22583 : scan (.fork 59 deck) 1 7 5 f22583 4 12053 3611 = true := by decide +kernel
theorem part22584 : scan (.fork 59 deck) 1 7 5 f22584 4 13053 3612 = true := by decide +kernel
theorem part22585 : scan (.fork 59 deck) 1 7 5 f22585 4 14053 3613 = true := by decide +kernel
theorem part22586 : scan (.fork 59 deck) 1 7 5 f22586 4 15053 3614 = true := by decide +kernel
theorem part22589 : scan (.fork 59 deck) 1 7 5 f22589 4 18053 3617 = true := by decide +kernel
theorem part1188 : scan (.fork 59 deck) 1 7 6 f1188 3 1053 360 = true := by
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
    · exact part22580
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22582
  · apply takeCell
    · decide +kernel
    · exact part22583
  · apply takeCell
    · decide +kernel
    · exact part22584
  · apply takeCell
    · decide +kernel
    · exact part22585
  · apply takeCell
    · decide +kernel
    · exact part22586
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22589
  · decide +kernel

theorem part1189 : scan (.fork 59 deck) 1 7 6 f1189 3 1153 361 = true := by decide +kernel
theorem part62 : scan (.fork 59 deck) 1 7 7 f62 2 53 35 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1179
  · apply takeCell
    · decide +kernel
    · exact part1180
  · apply takeCell
    · decide +kernel
    · exact part1181
  · apply takeCell
    · decide +kernel
    · exact part1182
  · apply takeCell
    · decide +kernel
    · exact part1183
  · apply takeCell
    · decide +kernel
    · exact part1184
  · apply takeCell
    · decide +kernel
    · exact part1185
  · apply takeCell
    · decide +kernel
    · exact part1186
  · apply takeCell
    · decide +kernel
    · exact part1187
  · apply takeCell
    · decide +kernel
    · exact part1188
  · apply takeCell
    · decide +kernel
    · exact part1189
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1199 : scan (.fork 59 deck) 1 7 6 f1199 3 263 362 = true := by decide +kernel
theorem part1200 : scan (.fork 59 deck) 1 7 6 f1200 3 363 363 = true := by decide +kernel
theorem part22821 : scan (.fork 59 deck) 1 7 5 f22821 4 2463 3642 = true := by decide +kernel
theorem part22823 : scan (.fork 59 deck) 1 7 5 f22823 4 4463 3644 = true := by decide +kernel
theorem part22824 : scan (.fork 59 deck) 1 7 5 f22824 4 5463 3645 = true := by decide +kernel
theorem part22825 : scan (.fork 59 deck) 1 7 5 f22825 4 6463 3646 = true := by decide +kernel
theorem part22827 : scan (.fork 59 deck) 1 7 5 f22827 4 8463 3648 = true := by decide +kernel
theorem part22828 : scan (.fork 59 deck) 1 7 5 f22828 4 9463 3649 = true := by decide +kernel
theorem part22829 : scan (.fork 59 deck) 1 7 5 f22829 4 10463 3650 = true := by decide +kernel
theorem part1201 : scan (.fork 59 deck) 1 7 6 f1201 3 463 364 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22821
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22823
  · apply takeCell
    · decide +kernel
    · exact part22824
  · apply takeCell
    · decide +kernel
    · exact part22825
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22827
  · apply takeCell
    · decide +kernel
    · exact part22828
  · apply takeCell
    · decide +kernel
    · exact part22829
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22840 : scan (.fork 59 deck) 1 7 5 f22840 4 2563 3652 = true := by decide +kernel
theorem part22841 : scan (.fork 59 deck) 1 7 5 f22841 4 3563 3653 = true := by decide +kernel
theorem part22842 : scan (.fork 59 deck) 1 7 5 f22842 4 4563 3654 = true := by decide +kernel
theorem part22843 : scan (.fork 59 deck) 1 7 5 f22843 4 5563 3655 = true := by decide +kernel
theorem part434041 : scan (.fork 59 deck) 1 7 4 f434041 5 56563 36565 = true := by decide +kernel
theorem part434043 : scan (.fork 59 deck) 1 7 4 f434043 5 76563 36567 = true := by decide +kernel
theorem part434044 : scan (.fork 59 deck) 1 7 4 f434044 5 86563 36568 = true := by decide +kernel
theorem part434048 : scan (.fork 59 deck) 1 7 4 f434048 5 126563 36572 = true := by decide +kernel
theorem part22844 : scan (.fork 59 deck) 1 7 5 f22844 4 6563 3656 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part434041
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part434043
  · apply takeCell
    · decide +kernel
    · exact part434044
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part434048
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22845 : scan (.fork 59 deck) 1 7 5 f22845 4 7563 3657 = true := by decide +kernel
theorem part22846 : scan (.fork 59 deck) 1 7 5 f22846 4 8563 3658 = true := by decide +kernel
theorem part22848 : scan (.fork 59 deck) 1 7 5 f22848 4 10563 3660 = true := by decide +kernel
theorem part1202 : scan (.fork 59 deck) 1 7 6 f1202 3 563 365 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22840
  · apply takeCell
    · decide +kernel
    · exact part22841
  · apply takeCell
    · decide +kernel
    · exact part22842
  · apply takeCell
    · decide +kernel
    · exact part22843
  · apply takeCell
    · decide +kernel
    · exact part22844
  · apply takeCell
    · decide +kernel
    · exact part22845
  · apply takeCell
    · decide +kernel
    · exact part22846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22848
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22863 : scan (.fork 59 deck) 1 7 5 f22863 4 6663 3666 = true := by decide +kernel
theorem part22865 : scan (.fork 59 deck) 1 7 5 f22865 4 8663 3668 = true := by decide +kernel
theorem part22867 : scan (.fork 59 deck) 1 7 5 f22867 4 10663 3670 = true := by decide +kernel
theorem part22869 : scan (.fork 59 deck) 1 7 5 f22869 4 12663 3672 = true := by decide +kernel
theorem part1203 : scan (.fork 59 deck) 1 7 6 f1203 3 663 366 = true := by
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
    · exact part22863
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22865
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22867
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22869
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22879 : scan (.fork 59 deck) 1 7 5 f22879 4 3763 3673 = true := by decide +kernel
theorem part22880 : scan (.fork 59 deck) 1 7 5 f22880 4 4763 3674 = true := by decide +kernel
theorem part22881 : scan (.fork 59 deck) 1 7 5 f22881 4 5763 3675 = true := by decide +kernel
theorem part22883 : scan (.fork 59 deck) 1 7 5 f22883 4 7763 3677 = true := by decide +kernel
theorem part22884 : scan (.fork 59 deck) 1 7 5 f22884 4 8763 3678 = true := by decide +kernel
theorem part22885 : scan (.fork 59 deck) 1 7 5 f22885 4 9763 3679 = true := by decide +kernel
theorem part1204 : scan (.fork 59 deck) 1 7 6 f1204 3 763 367 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22879
  · apply takeCell
    · decide +kernel
    · exact part22880
  · apply takeCell
    · decide +kernel
    · exact part22881
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22883
  · apply takeCell
    · decide +kernel
    · exact part22884
  · apply takeCell
    · decide +kernel
    · exact part22885
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22900 : scan (.fork 59 deck) 1 7 5 f22900 4 5863 3685 = true := by decide +kernel
theorem part22901 : scan (.fork 59 deck) 1 7 5 f22901 4 6863 3686 = true := by decide +kernel
theorem part22903 : scan (.fork 59 deck) 1 7 5 f22903 4 8863 3688 = true := by decide +kernel
theorem part22905 : scan (.fork 59 deck) 1 7 5 f22905 4 10863 3690 = true := by decide +kernel
theorem part22907 : scan (.fork 59 deck) 1 7 5 f22907 4 12863 3692 = true := by decide +kernel
theorem part22909 : scan (.fork 59 deck) 1 7 5 f22909 4 14863 3694 = true := by decide +kernel
theorem part22910 : scan (.fork 59 deck) 1 7 5 f22910 4 15863 3695 = true := by decide +kernel
theorem part1205 : scan (.fork 59 deck) 1 7 6 f1205 3 863 368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22900
  · apply takeCell
    · decide +kernel
    · exact part22901
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22903
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22905
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22907
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22909
  · apply takeCell
    · decide +kernel
    · exact part22910
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22919 : scan (.fork 59 deck) 1 7 5 f22919 4 5963 3695 = true := by decide +kernel
theorem part22920 : scan (.fork 59 deck) 1 7 5 f22920 4 6963 3696 = true := by decide +kernel
theorem part22921 : scan (.fork 59 deck) 1 7 5 f22921 4 7963 3697 = true := by decide +kernel
theorem part22922 : scan (.fork 59 deck) 1 7 5 f22922 4 8963 3698 = true := by decide +kernel
theorem part435540 : scan (.fork 59 deck) 1 7 4 f435540 5 39963 36993 = true := by decide +kernel
theorem part435541 : scan (.fork 59 deck) 1 7 4 f435541 5 49963 36994 = true := by decide +kernel
theorem part435542 : scan (.fork 59 deck) 1 7 4 f435542 5 59963 36995 = true := by decide +kernel
theorem part435543 : scan (.fork 59 deck) 1 7 4 f435543 5 69963 36996 = true := by decide +kernel
theorem part435545 : scan (.fork 59 deck) 1 7 4 f435545 5 89963 36998 = true := by decide +kernel
theorem part435546 : scan (.fork 59 deck) 1 7 4 f435546 5 99963 36999 = true := by decide +kernel
theorem part435548 : scan (.fork 59 deck) 1 7 4 f435548 5 119963 37001 = true := by decide +kernel
theorem part22923 : scan (.fork 59 deck) 1 7 5 f22923 4 9963 3699 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part435540
  · apply takeCell
    · decide +kernel
    · exact part435541
  · apply takeCell
    · decide +kernel
    · exact part435542
  · apply takeCell
    · decide +kernel
    · exact part435543
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part435545
  · apply takeCell
    · decide +kernel
    · exact part435546
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part435548
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22924 : scan (.fork 59 deck) 1 7 5 f22924 4 10963 3700 = true := by decide +kernel
theorem part22925 : scan (.fork 59 deck) 1 7 5 f22925 4 11963 3701 = true := by decide +kernel
theorem part22926 : scan (.fork 59 deck) 1 7 5 f22926 4 12963 3702 = true := by decide +kernel
theorem part22927 : scan (.fork 59 deck) 1 7 5 f22927 4 13963 3703 = true := by decide +kernel
theorem part435641 : scan (.fork 59 deck) 1 7 4 f435641 5 104963 37049 = true := by decide +kernel
theorem part435643 : scan (.fork 59 deck) 1 7 4 f435643 5 124963 37051 = true := by decide +kernel
theorem part435644 : scan (.fork 59 deck) 1 7 4 f435644 5 134963 37052 = true := by decide +kernel
theorem part435646 : scan (.fork 59 deck) 1 7 4 f435646 5 154963 37054 = true := by decide +kernel
theorem part435647 : scan (.fork 59 deck) 1 7 4 f435647 5 164963 37055 = true := by decide +kernel
theorem part435648 : scan (.fork 59 deck) 1 7 4 f435648 5 174963 37056 = true := by decide +kernel
theorem part22928 : scan (.fork 59 deck) 1 7 5 f22928 4 14963 3704 = true := by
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
    · exact part435641
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part435643
  · apply takeCell
    · decide +kernel
    · exact part435644
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part435646
  · apply takeCell
    · decide +kernel
    · exact part435647
  · apply takeCell
    · decide +kernel
    · exact part435648
  · decide +kernel
  · decide +kernel

theorem part22929 : scan (.fork 59 deck) 1 7 5 f22929 4 15963 3705 = true := by decide +kernel
theorem part1206 : scan (.fork 59 deck) 1 7 6 f1206 3 963 369 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22919
  · apply takeCell
    · decide +kernel
    · exact part22920
  · apply takeCell
    · decide +kernel
    · exact part22921
  · apply takeCell
    · decide +kernel
    · exact part22922
  · apply takeCell
    · decide +kernel
    · exact part22923
  · apply takeCell
    · decide +kernel
    · exact part22924
  · apply takeCell
    · decide +kernel
    · exact part22925
  · apply takeCell
    · decide +kernel
    · exact part22926
  · apply takeCell
    · decide +kernel
    · exact part22927
  · apply takeCell
    · decide +kernel
    · exact part22928
  · apply takeCell
    · decide +kernel
    · exact part22929
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part22940 : scan (.fork 59 deck) 1 7 5 f22940 4 8063 3707 = true := by decide +kernel
theorem part22942 : scan (.fork 59 deck) 1 7 5 f22942 4 10063 3709 = true := by decide +kernel
theorem part22943 : scan (.fork 59 deck) 1 7 5 f22943 4 11063 3710 = true := by decide +kernel
theorem part22947 : scan (.fork 59 deck) 1 7 5 f22947 4 15063 3714 = true := by decide +kernel
theorem part22949 : scan (.fork 59 deck) 1 7 5 f22949 4 17063 3716 = true := by decide +kernel
theorem part1207 : scan (.fork 59 deck) 1 7 6 f1207 3 1063 370 = true := by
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
    · exact part22940
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22942
  · apply takeCell
    · decide +kernel
    · exact part22943
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22947
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part22949
  · decide +kernel
  · decide +kernel

theorem part1208 : scan (.fork 59 deck) 1 7 6 f1208 3 1163 371 = true := by decide +kernel
theorem part1209 : scan (.fork 59 deck) 1 7 6 f1209 3 1263 372 = true := by decide +kernel
theorem part63 : scan (.fork 59 deck) 1 7 7 f63 2 63 36 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1199
  · apply takeCell
    · decide +kernel
    · exact part1200
  · apply takeCell
    · decide +kernel
    · exact part1201
  · apply takeCell
    · decide +kernel
    · exact part1202
  · apply takeCell
    · decide +kernel
    · exact part1203
  · apply takeCell
    · decide +kernel
    · exact part1204
  · apply takeCell
    · decide +kernel
    · exact part1205
  · apply takeCell
    · decide +kernel
    · exact part1206
  · apply takeCell
    · decide +kernel
    · exact part1207
  · apply takeCell
    · decide +kernel
    · exact part1208
  · apply takeCell
    · decide +kernel
    · exact part1209
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1219 : scan (.fork 59 deck) 1 7 6 f1219 3 373 373 = true := by decide +kernel
theorem part1220 : scan (.fork 59 deck) 1 7 6 f1220 3 473 374 = true := by decide +kernel
theorem part1223 : scan (.fork 59 deck) 1 7 6 f1223 3 773 377 = true := by decide +kernel
theorem part23259 : scan (.fork 59 deck) 1 7 5 f23259 4 3873 3783 = true := by decide +kernel
theorem part23260 : scan (.fork 59 deck) 1 7 5 f23260 4 4873 3784 = true := by decide +kernel
theorem part23261 : scan (.fork 59 deck) 1 7 5 f23261 4 5873 3785 = true := by decide +kernel
theorem part23262 : scan (.fork 59 deck) 1 7 5 f23262 4 6873 3786 = true := by decide +kernel
theorem part23263 : scan (.fork 59 deck) 1 7 5 f23263 4 7873 3787 = true := by decide +kernel
theorem part23264 : scan (.fork 59 deck) 1 7 5 f23264 4 8873 3788 = true := by decide +kernel
theorem part1224 : scan (.fork 59 deck) 1 7 6 f1224 3 873 378 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23259
  · apply takeCell
    · decide +kernel
    · exact part23260
  · apply takeCell
    · decide +kernel
    · exact part23261
  · apply takeCell
    · decide +kernel
    · exact part23262
  · apply takeCell
    · decide +kernel
    · exact part23263
  · apply takeCell
    · decide +kernel
    · exact part23264
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23280 : scan (.fork 59 deck) 1 7 5 f23280 4 5973 3795 = true := by decide +kernel
theorem part23282 : scan (.fork 59 deck) 1 7 5 f23282 4 7973 3797 = true := by decide +kernel
theorem part23283 : scan (.fork 59 deck) 1 7 5 f23283 4 8973 3798 = true := by decide +kernel
theorem part23284 : scan (.fork 59 deck) 1 7 5 f23284 4 9973 3799 = true := by decide +kernel
theorem part23288 : scan (.fork 59 deck) 1 7 5 f23288 4 13973 3803 = true := by decide +kernel
theorem part23289 : scan (.fork 59 deck) 1 7 5 f23289 4 14973 3804 = true := by decide +kernel
theorem part23290 : scan (.fork 59 deck) 1 7 5 f23290 4 15973 3805 = true := by decide +kernel
theorem part1225 : scan (.fork 59 deck) 1 7 6 f1225 3 973 379 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23282
  · apply takeCell
    · decide +kernel
    · exact part23283
  · apply takeCell
    · decide +kernel
    · exact part23284
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23288
  · apply takeCell
    · decide +kernel
    · exact part23289
  · apply takeCell
    · decide +kernel
    · exact part23290
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23300 : scan (.fork 59 deck) 1 7 5 f23300 4 7073 3806 = true := by decide +kernel
theorem part23301 : scan (.fork 59 deck) 1 7 5 f23301 4 8073 3807 = true := by decide +kernel
theorem part23302 : scan (.fork 59 deck) 1 7 5 f23302 4 9073 3808 = true := by decide +kernel
theorem part23306 : scan (.fork 59 deck) 1 7 5 f23306 4 13073 3812 = true := by decide +kernel
theorem part23308 : scan (.fork 59 deck) 1 7 5 f23308 4 15073 3814 = true := by decide +kernel
theorem part23309 : scan (.fork 59 deck) 1 7 5 f23309 4 16073 3815 = true := by decide +kernel
theorem part1226 : scan (.fork 59 deck) 1 7 6 f1226 3 1073 380 = true := by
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
    · exact part23300
  · apply takeCell
    · decide +kernel
    · exact part23301
  · apply takeCell
    · decide +kernel
    · exact part23302
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23306
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23308
  · apply takeCell
    · decide +kernel
    · exact part23309
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1227 : scan (.fork 59 deck) 1 7 6 f1227 3 1173 381 = true := by decide +kernel
theorem part1228 : scan (.fork 59 deck) 1 7 6 f1228 3 1273 382 = true := by decide +kernel
theorem part64 : scan (.fork 59 deck) 1 7 7 f64 2 73 37 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1219
  · apply takeCell
    · decide +kernel
    · exact part1220
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1223
  · apply takeCell
    · decide +kernel
    · exact part1224
  · apply takeCell
    · decide +kernel
    · exact part1225
  · apply takeCell
    · decide +kernel
    · exact part1226
  · apply takeCell
    · decide +kernel
    · exact part1227
  · apply takeCell
    · decide +kernel
    · exact part1228
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1241 : scan (.fork 59 deck) 1 7 6 f1241 3 683 386 = true := by decide +kernel
theorem part23600 : scan (.fork 59 deck) 1 7 5 f23600 4 2783 3872 = true := by decide +kernel
theorem part23601 : scan (.fork 59 deck) 1 7 5 f23601 4 3783 3873 = true := by decide +kernel
theorem part23602 : scan (.fork 59 deck) 1 7 5 f23602 4 4783 3874 = true := by decide +kernel
theorem part23604 : scan (.fork 59 deck) 1 7 5 f23604 4 6783 3876 = true := by decide +kernel
theorem part23608 : scan (.fork 59 deck) 1 7 5 f23608 4 10783 3880 = true := by decide +kernel
theorem part1242 : scan (.fork 59 deck) 1 7 6 f1242 3 783 387 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23600
  · apply takeCell
    · decide +kernel
    · exact part23601
  · apply takeCell
    · decide +kernel
    · exact part23602
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23604
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23608
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1243 : scan (.fork 59 deck) 1 7 6 f1243 3 883 388 = true := by decide +kernel
theorem part1244 : scan (.fork 59 deck) 1 7 6 f1244 3 983 389 = true := by decide +kernel
theorem part1245 : scan (.fork 59 deck) 1 7 6 f1245 3 1083 390 = true := by decide +kernel
theorem part1246 : scan (.fork 59 deck) 1 7 6 f1246 3 1183 391 = true := by decide +kernel
theorem part450404 : scan (.fork 59 deck) 1 7 4 f450404 5 103283 39329 = true := by decide +kernel
theorem part450405 : scan (.fork 59 deck) 1 7 4 f450405 5 113283 39330 = true := by decide +kernel
theorem part450406 : scan (.fork 59 deck) 1 7 4 f450406 5 123283 39331 = true := by decide +kernel
theorem part23705 : scan (.fork 59 deck) 1 7 5 f23705 4 13283 3932 = true := by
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
    · exact part450404
  · apply takeCell
    · decide +kernel
    · exact part450405
  · apply takeCell
    · decide +kernel
    · exact part450406
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1247 : scan (.fork 59 deck) 1 7 6 f1247 3 1283 392 = true := by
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
    · exact part23705
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23720 : scan (.fork 59 deck) 1 7 5 f23720 4 9383 3938 = true := by decide +kernel
theorem part23722 : scan (.fork 59 deck) 1 7 5 f23722 4 11383 3940 = true := by decide +kernel
theorem part23724 : scan (.fork 59 deck) 1 7 5 f23724 4 13383 3942 = true := by decide +kernel
theorem part23727 : scan (.fork 59 deck) 1 7 5 f23727 4 16383 3945 = true := by decide +kernel
theorem part1248 : scan (.fork 59 deck) 1 7 6 f1248 3 1383 393 = true := by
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
    · exact part23720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23722
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23724
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23727
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23747 : scan (.fork 59 deck) 1 7 5 f23747 4 17483 3956 = true := by decide +kernel
theorem part23749 : scan (.fork 59 deck) 1 7 5 f23749 4 19483 3958 = true := by decide +kernel
theorem part1249 : scan (.fork 59 deck) 1 7 6 f1249 3 1483 394 = true := by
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
    · exact part23747
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23749

theorem part1250 : scan (.fork 59 deck) 1 7 6 f1250 3 1583 395 = true := by decide +kernel
theorem part65 : scan (.fork 59 deck) 1 7 7 f65 2 83 38 = true := by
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
    · exact part1241
  · apply takeCell
    · decide +kernel
    · exact part1242
  · apply takeCell
    · decide +kernel
    · exact part1243
  · apply takeCell
    · decide +kernel
    · exact part1244
  · apply takeCell
    · decide +kernel
    · exact part1245
  · apply takeCell
    · decide +kernel
    · exact part1246
  · apply takeCell
    · decide +kernel
    · exact part1247
  · apply takeCell
    · decide +kernel
    · exact part1248
  · apply takeCell
    · decide +kernel
    · exact part1249
  · apply takeCell
    · decide +kernel
    · exact part1250
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23830 : scan (.fork 59 deck) 1 7 5 f23830 4 4093 3904 = true := by decide +kernel
theorem part23831 : scan (.fork 59 deck) 1 7 5 f23831 4 5093 3905 = true := by decide +kernel
theorem part23833 : scan (.fork 59 deck) 1 7 5 f23833 4 7093 3907 = true := by decide +kernel
theorem part23834 : scan (.fork 59 deck) 1 7 5 f23834 4 8093 3908 = true := by decide +kernel
theorem part23835 : scan (.fork 59 deck) 1 7 5 f23835 4 9093 3909 = true := by decide +kernel
theorem part23837 : scan (.fork 59 deck) 1 7 5 f23837 4 11093 3911 = true := by decide +kernel
theorem part23838 : scan (.fork 59 deck) 1 7 5 f23838 4 12093 3912 = true := by decide +kernel
theorem part23839 : scan (.fork 59 deck) 1 7 5 f23839 4 13093 3913 = true := by decide +kernel
theorem part23840 : scan (.fork 59 deck) 1 7 5 f23840 4 14093 3914 = true := by decide +kernel
theorem part23842 : scan (.fork 59 deck) 1 7 5 f23842 4 16093 3916 = true := by decide +kernel
theorem part23844 : scan (.fork 59 deck) 1 7 5 f23844 4 18093 3918 = true := by decide +kernel
theorem part1254 : scan (.fork 59 deck) 1 7 6 f1254 3 93 390 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23830
  · apply takeCell
    · decide +kernel
    · exact part23831
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23833
  · apply takeCell
    · decide +kernel
    · exact part23834
  · apply takeCell
    · decide +kernel
    · exact part23835
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23837
  · apply takeCell
    · decide +kernel
    · exact part23838
  · apply takeCell
    · decide +kernel
    · exact part23839
  · apply takeCell
    · decide +kernel
    · exact part23840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23842
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23844

theorem part1255 : scan (.fork 59 deck) 1 7 6 f1255 3 193 391 = true := by decide +kernel
theorem part23871 : scan (.fork 59 deck) 1 7 5 f23871 4 7293 3927 = true := by decide +kernel
theorem part23873 : scan (.fork 59 deck) 1 7 5 f23873 4 9293 3929 = true := by decide +kernel
theorem part23875 : scan (.fork 59 deck) 1 7 5 f23875 4 11293 3931 = true := by decide +kernel
theorem part23876 : scan (.fork 59 deck) 1 7 5 f23876 4 12293 3932 = true := by decide +kernel
theorem part23880 : scan (.fork 59 deck) 1 7 5 f23880 4 16293 3936 = true := by decide +kernel
theorem part1256 : scan (.fork 59 deck) 1 7 6 f1256 3 293 392 = true := by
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
    · exact part23871
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23873
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23875
  · apply takeCell
    · decide +kernel
    · exact part23876
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23880
  · decide +kernel
  · decide +kernel

theorem part23883 : scan (.fork 59 deck) 1 7 5 f23883 4 393 3930 = true := by decide +kernel
theorem part23885 : scan (.fork 59 deck) 1 7 5 f23885 4 2393 3932 = true := by decide +kernel
theorem part23887 : scan (.fork 59 deck) 1 7 5 f23887 4 4393 3934 = true := by decide +kernel
theorem part1257 : scan (.fork 59 deck) 1 7 6 f1257 3 393 393 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part23883
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23885
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23887
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1258 : scan (.fork 59 deck) 1 7 6 f1258 3 493 394 = true := by decide +kernel
theorem part23921 : scan (.fork 59 deck) 1 7 5 f23921 4 593 3950 = true := by decide +kernel
theorem part23922 : scan (.fork 59 deck) 1 7 5 f23922 4 1593 3951 = true := by decide +kernel
theorem part23923 : scan (.fork 59 deck) 1 7 5 f23923 4 2593 3952 = true := by decide +kernel
theorem part23925 : scan (.fork 59 deck) 1 7 5 f23925 4 4593 3954 = true := by decide +kernel
theorem part23927 : scan (.fork 59 deck) 1 7 5 f23927 4 6593 3956 = true := by decide +kernel
theorem part23930 : scan (.fork 59 deck) 1 7 5 f23930 4 9593 3959 = true := by decide +kernel
theorem part23931 : scan (.fork 59 deck) 1 7 5 f23931 4 10593 3960 = true := by decide +kernel
theorem part23935 : scan (.fork 59 deck) 1 7 5 f23935 4 14593 3964 = true := by decide +kernel
theorem part23936 : scan (.fork 59 deck) 1 7 5 f23936 4 15593 3965 = true := by decide +kernel
theorem part23937 : scan (.fork 59 deck) 1 7 5 f23937 4 16593 3966 = true := by decide +kernel
theorem part23939 : scan (.fork 59 deck) 1 7 5 f23939 4 18593 3968 = true := by decide +kernel
theorem part1259 : scan (.fork 59 deck) 1 7 6 f1259 3 593 395 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part23921
  · apply takeCell
    · decide +kernel
    · exact part23922
  · apply takeCell
    · decide +kernel
    · exact part23923
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23925
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23927
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23930
  · apply takeCell
    · decide +kernel
    · exact part23931
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23935
  · apply takeCell
    · decide +kernel
    · exact part23936
  · apply takeCell
    · decide +kernel
    · exact part23937
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23939

theorem part23940 : scan (.fork 59 deck) 1 7 5 f23940 4 693 3960 = true := by decide +kernel
theorem part23941 : scan (.fork 59 deck) 1 7 5 f23941 4 1693 3961 = true := by decide +kernel
theorem part23942 : scan (.fork 59 deck) 1 7 5 f23942 4 2693 3962 = true := by decide +kernel
theorem part23943 : scan (.fork 59 deck) 1 7 5 f23943 4 3693 3963 = true := by decide +kernel
theorem part23944 : scan (.fork 59 deck) 1 7 5 f23944 4 4693 3964 = true := by decide +kernel
theorem part23953 : scan (.fork 59 deck) 1 7 5 f23953 4 13693 3973 = true := by decide +kernel
theorem part23954 : scan (.fork 59 deck) 1 7 5 f23954 4 14693 3974 = true := by decide +kernel
theorem part1260 : scan (.fork 59 deck) 1 7 6 f1260 3 693 396 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part23940
  · apply takeCell
    · decide +kernel
    · exact part23941
  · apply takeCell
    · decide +kernel
    · exact part23942
  · apply takeCell
    · decide +kernel
    · exact part23943
  · apply takeCell
    · decide +kernel
    · exact part23944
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
    · exact part23953
  · apply takeCell
    · decide +kernel
    · exact part23954
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23959 : scan (.fork 59 deck) 1 7 5 f23959 4 793 3970 = true := by decide +kernel
theorem part23960 : scan (.fork 59 deck) 1 7 5 f23960 4 1793 3971 = true := by decide +kernel
theorem part23961 : scan (.fork 59 deck) 1 7 5 f23961 4 2793 3972 = true := by decide +kernel
theorem part23962 : scan (.fork 59 deck) 1 7 5 f23962 4 3793 3973 = true := by decide +kernel
theorem part455303 : scan (.fork 59 deck) 1 7 4 f455303 5 64793 39746 = true := by decide +kernel
theorem part455305 : scan (.fork 59 deck) 1 7 4 f455305 5 84793 39748 = true := by decide +kernel
theorem part455309 : scan (.fork 59 deck) 1 7 4 f455309 5 124793 39752 = true := by decide +kernel
theorem part455310 : scan (.fork 59 deck) 1 7 4 f455310 5 134793 39753 = true := by decide +kernel
theorem part23963 : scan (.fork 59 deck) 1 7 5 f23963 4 4793 3974 = true := by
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
    · exact part455303
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part455305
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part455309
  · apply takeCell
    · decide +kernel
    · exact part455310
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23964 : scan (.fork 59 deck) 1 7 5 f23964 4 5793 3975 = true := by decide +kernel
theorem part23965 : scan (.fork 59 deck) 1 7 5 f23965 4 6793 3976 = true := by decide +kernel
theorem part23966 : scan (.fork 59 deck) 1 7 5 f23966 4 7793 3977 = true := by decide +kernel
theorem part23967 : scan (.fork 59 deck) 1 7 5 f23967 4 8793 3978 = true := by decide +kernel
theorem part1261 : scan (.fork 59 deck) 1 7 6 f1261 3 793 397 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part23959
  · apply takeCell
    · decide +kernel
    · exact part23960
  · apply takeCell
    · decide +kernel
    · exact part23961
  · apply takeCell
    · decide +kernel
    · exact part23962
  · apply takeCell
    · decide +kernel
    · exact part23963
  · apply takeCell
    · decide +kernel
    · exact part23964
  · apply takeCell
    · decide +kernel
    · exact part23965
  · apply takeCell
    · decide +kernel
    · exact part23966
  · apply takeCell
    · decide +kernel
    · exact part23967
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23980 : scan (.fork 59 deck) 1 7 5 f23980 4 2893 3982 = true := by decide +kernel
theorem part23982 : scan (.fork 59 deck) 1 7 5 f23982 4 4893 3984 = true := by decide +kernel
theorem part23987 : scan (.fork 59 deck) 1 7 5 f23987 4 9893 3989 = true := by decide +kernel
theorem part23990 : scan (.fork 59 deck) 1 7 5 f23990 4 12893 3992 = true := by decide +kernel
theorem part23993 : scan (.fork 59 deck) 1 7 5 f23993 4 15893 3995 = true := by decide +kernel
theorem part23995 : scan (.fork 59 deck) 1 7 5 f23995 4 17893 3997 = true := by decide +kernel
theorem part23996 : scan (.fork 59 deck) 1 7 5 f23996 4 18893 3998 = true := by decide +kernel
theorem part1262 : scan (.fork 59 deck) 1 7 6 f1262 3 893 398 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23980
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23982
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23987
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23990
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23993
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23995
  · apply takeCell
    · decide +kernel
    · exact part23996

theorem part23997 : scan (.fork 59 deck) 1 7 5 f23997 4 993 3990 = true := by decide +kernel
theorem part23999 : scan (.fork 59 deck) 1 7 5 f23999 4 2993 3992 = true := by decide +kernel
theorem part24001 : scan (.fork 59 deck) 1 7 5 f24001 4 4993 3994 = true := by decide +kernel
theorem part24003 : scan (.fork 59 deck) 1 7 5 f24003 4 6993 3996 = true := by decide +kernel
theorem part24005 : scan (.fork 59 deck) 1 7 5 f24005 4 8993 3998 = true := by decide +kernel
theorem part24006 : scan (.fork 59 deck) 1 7 5 f24006 4 9993 3999 = true := by decide +kernel
theorem part24007 : scan (.fork 59 deck) 1 7 5 f24007 4 10993 4000 = true := by decide +kernel
theorem part24009 : scan (.fork 59 deck) 1 7 5 f24009 4 12993 4002 = true := by decide +kernel
theorem part1263 : scan (.fork 59 deck) 1 7 6 f1263 3 993 399 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part23997
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part23999
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24001
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24003
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24005
  · apply takeCell
    · decide +kernel
    · exact part24006
  · apply takeCell
    · decide +kernel
    · exact part24007
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24009
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1264 : scan (.fork 59 deck) 1 7 6 f1264 3 1093 400 = true := by decide +kernel
theorem part24036 : scan (.fork 59 deck) 1 7 5 f24036 4 2193 4011 = true := by decide +kernel
theorem part24037 : scan (.fork 59 deck) 1 7 5 f24037 4 3193 4012 = true := by decide +kernel
theorem part24040 : scan (.fork 59 deck) 1 7 5 f24040 4 6193 4015 = true := by decide +kernel
theorem part24041 : scan (.fork 59 deck) 1 7 5 f24041 4 7193 4016 = true := by decide +kernel
theorem part24042 : scan (.fork 59 deck) 1 7 5 f24042 4 8193 4017 = true := by decide +kernel
theorem part24043 : scan (.fork 59 deck) 1 7 5 f24043 4 9193 4018 = true := by decide +kernel
theorem part24047 : scan (.fork 59 deck) 1 7 5 f24047 4 13193 4022 = true := by decide +kernel
theorem part24050 : scan (.fork 59 deck) 1 7 5 f24050 4 16193 4025 = true := by decide +kernel
theorem part1265 : scan (.fork 59 deck) 1 7 6 f1265 3 1193 401 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24036
  · apply takeCell
    · decide +kernel
    · exact part24037
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24040
  · apply takeCell
    · decide +kernel
    · exact part24041
  · apply takeCell
    · decide +kernel
    · exact part24042
  · apply takeCell
    · decide +kernel
    · exact part24043
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24047
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24050
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24060 : scan (.fork 59 deck) 1 7 5 f24060 4 7293 4026 = true := by decide +kernel
theorem part24062 : scan (.fork 59 deck) 1 7 5 f24062 4 9293 4028 = true := by decide +kernel
theorem part24063 : scan (.fork 59 deck) 1 7 5 f24063 4 10293 4029 = true := by decide +kernel
theorem part24064 : scan (.fork 59 deck) 1 7 5 f24064 4 11293 4030 = true := by decide +kernel
theorem part24065 : scan (.fork 59 deck) 1 7 5 f24065 4 12293 4031 = true := by decide +kernel
theorem part24066 : scan (.fork 59 deck) 1 7 5 f24066 4 13293 4032 = true := by decide +kernel
theorem part1266 : scan (.fork 59 deck) 1 7 6 f1266 3 1293 402 = true := by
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
    · exact part24060
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24062
  · apply takeCell
    · decide +kernel
    · exact part24063
  · apply takeCell
    · decide +kernel
    · exact part24064
  · apply takeCell
    · decide +kernel
    · exact part24065
  · apply takeCell
    · decide +kernel
    · exact part24066
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24074 : scan (.fork 59 deck) 1 7 5 f24074 4 2393 4031 = true := by decide +kernel
theorem part24076 : scan (.fork 59 deck) 1 7 5 f24076 4 4393 4033 = true := by decide +kernel
theorem part24082 : scan (.fork 59 deck) 1 7 5 f24082 4 10393 4039 = true := by decide +kernel
theorem part24083 : scan (.fork 59 deck) 1 7 5 f24083 4 11393 4040 = true := by decide +kernel
theorem part24084 : scan (.fork 59 deck) 1 7 5 f24084 4 12393 4041 = true := by decide +kernel
theorem part24085 : scan (.fork 59 deck) 1 7 5 f24085 4 13393 4042 = true := by decide +kernel
theorem part24087 : scan (.fork 59 deck) 1 7 5 f24087 4 15393 4044 = true := by decide +kernel
theorem part24088 : scan (.fork 59 deck) 1 7 5 f24088 4 16393 4045 = true := by decide +kernel
theorem part24089 : scan (.fork 59 deck) 1 7 5 f24089 4 17393 4046 = true := by decide +kernel
theorem part1267 : scan (.fork 59 deck) 1 7 6 f1267 3 1393 403 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24074
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24076
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24082
  · apply takeCell
    · decide +kernel
    · exact part24083
  · apply takeCell
    · decide +kernel
    · exact part24084
  · apply takeCell
    · decide +kernel
    · exact part24085
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24087
  · apply takeCell
    · decide +kernel
    · exact part24088
  · apply takeCell
    · decide +kernel
    · exact part24089
  · decide +kernel
  · decide +kernel

theorem part24101 : scan (.fork 59 deck) 1 7 5 f24101 4 10493 4049 = true := by decide +kernel
theorem part24102 : scan (.fork 59 deck) 1 7 5 f24102 4 11493 4050 = true := by decide +kernel
theorem part24108 : scan (.fork 59 deck) 1 7 5 f24108 4 17493 4056 = true := by decide +kernel
theorem part1268 : scan (.fork 59 deck) 1 7 6 f1268 3 1493 404 = true := by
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
    · exact part24101
  · apply takeCell
    · decide +kernel
    · exact part24102
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24108
  · decide +kernel
  · decide +kernel

theorem part24111 : scan (.fork 59 deck) 1 7 5 f24111 4 1593 4050 = true := by decide +kernel
theorem part24112 : scan (.fork 59 deck) 1 7 5 f24112 4 2593 4051 = true := by decide +kernel
theorem part24114 : scan (.fork 59 deck) 1 7 5 f24114 4 4593 4053 = true := by decide +kernel
theorem part24115 : scan (.fork 59 deck) 1 7 5 f24115 4 5593 4054 = true := by decide +kernel
theorem part24116 : scan (.fork 59 deck) 1 7 5 f24116 4 6593 4055 = true := by decide +kernel
theorem part24118 : scan (.fork 59 deck) 1 7 5 f24118 4 8593 4057 = true := by decide +kernel
theorem part24120 : scan (.fork 59 deck) 1 7 5 f24120 4 10593 4059 = true := by decide +kernel
theorem part24121 : scan (.fork 59 deck) 1 7 5 f24121 4 11593 4060 = true := by decide +kernel
theorem part24122 : scan (.fork 59 deck) 1 7 5 f24122 4 12593 4061 = true := by decide +kernel
theorem part24123 : scan (.fork 59 deck) 1 7 5 f24123 4 13593 4062 = true := by decide +kernel
theorem part24124 : scan (.fork 59 deck) 1 7 5 f24124 4 14593 4063 = true := by decide +kernel
theorem part24125 : scan (.fork 59 deck) 1 7 5 f24125 4 15593 4064 = true := by decide +kernel
theorem part24126 : scan (.fork 59 deck) 1 7 5 f24126 4 16593 4065 = true := by decide +kernel
theorem part24127 : scan (.fork 59 deck) 1 7 5 f24127 4 17593 4066 = true := by decide +kernel
theorem part24129 : scan (.fork 59 deck) 1 7 5 f24129 4 19593 4068 = true := by decide +kernel
theorem part1269 : scan (.fork 59 deck) 1 7 6 f1269 3 1593 405 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part24111
  · apply takeCell
    · decide +kernel
    · exact part24112
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24114
  · apply takeCell
    · decide +kernel
    · exact part24115
  · apply takeCell
    · decide +kernel
    · exact part24116
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24118
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24120
  · apply takeCell
    · decide +kernel
    · exact part24121
  · apply takeCell
    · decide +kernel
    · exact part24122
  · apply takeCell
    · decide +kernel
    · exact part24123
  · apply takeCell
    · decide +kernel
    · exact part24124
  · apply takeCell
    · decide +kernel
    · exact part24125
  · apply takeCell
    · decide +kernel
    · exact part24126
  · apply takeCell
    · decide +kernel
    · exact part24127
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24129

theorem part66 : scan (.fork 59 deck) 1 7 7 f66 2 93 39 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1254
  · apply takeCell
    · decide +kernel
    · exact part1255
  · apply takeCell
    · decide +kernel
    · exact part1256
  · apply takeCell
    · decide +kernel
    · exact part1257
  · apply takeCell
    · decide +kernel
    · exact part1258
  · apply takeCell
    · decide +kernel
    · exact part1259
  · apply takeCell
    · decide +kernel
    · exact part1260
  · apply takeCell
    · decide +kernel
    · exact part1261
  · apply takeCell
    · decide +kernel
    · exact part1262
  · apply takeCell
    · decide +kernel
    · exact part1263
  · apply takeCell
    · decide +kernel
    · exact part1264
  · apply takeCell
    · decide +kernel
    · exact part1265
  · apply takeCell
    · decide +kernel
    · exact part1266
  · apply takeCell
    · decide +kernel
    · exact part1267
  · apply takeCell
    · decide +kernel
    · exact part1268
  · apply takeCell
    · decide +kernel
    · exact part1269
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24341 : scan (.fork 59 deck) 1 7 5 f24341 4 2903 4082 = true := by decide +kernel
theorem part24343 : scan (.fork 59 deck) 1 7 5 f24343 4 4903 4084 = true := by decide +kernel
theorem part24344 : scan (.fork 59 deck) 1 7 5 f24344 4 5903 4085 = true := by decide +kernel
theorem part24346 : scan (.fork 59 deck) 1 7 5 f24346 4 7903 4087 = true := by decide +kernel
theorem part24347 : scan (.fork 59 deck) 1 7 5 f24347 4 8903 4088 = true := by decide +kernel
theorem part24348 : scan (.fork 59 deck) 1 7 5 f24348 4 9903 4089 = true := by decide +kernel
theorem part24349 : scan (.fork 59 deck) 1 7 5 f24349 4 10903 4090 = true := by decide +kernel
theorem part1281 : scan (.fork 59 deck) 1 7 6 f1281 3 903 408 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24341
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24343
  · apply takeCell
    · decide +kernel
    · exact part24344
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24346
  · apply takeCell
    · decide +kernel
    · exact part24347
  · apply takeCell
    · decide +kernel
    · exact part24348
  · apply takeCell
    · decide +kernel
    · exact part24349
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1282 : scan (.fork 59 deck) 1 7 6 f1282 3 1003 409 = true := by decide +kernel
theorem part24379 : scan (.fork 59 deck) 1 7 5 f24379 4 3103 4102 = true := by decide +kernel
theorem part24380 : scan (.fork 59 deck) 1 7 5 f24380 4 4103 4103 = true := by decide +kernel
theorem part24381 : scan (.fork 59 deck) 1 7 5 f24381 4 5103 4104 = true := by decide +kernel
theorem part24382 : scan (.fork 59 deck) 1 7 5 f24382 4 6103 4105 = true := by decide +kernel
theorem part24383 : scan (.fork 59 deck) 1 7 5 f24383 4 7103 4106 = true := by decide +kernel
theorem part24385 : scan (.fork 59 deck) 1 7 5 f24385 4 9103 4108 = true := by decide +kernel
theorem part24386 : scan (.fork 59 deck) 1 7 5 f24386 4 10103 4109 = true := by decide +kernel
theorem part24387 : scan (.fork 59 deck) 1 7 5 f24387 4 11103 4110 = true := by decide +kernel
theorem part24388 : scan (.fork 59 deck) 1 7 5 f24388 4 12103 4111 = true := by decide +kernel
theorem part24389 : scan (.fork 59 deck) 1 7 5 f24389 4 13103 4112 = true := by decide +kernel
theorem part24390 : scan (.fork 59 deck) 1 7 5 f24390 4 14103 4113 = true := by decide +kernel
theorem part1283 : scan (.fork 59 deck) 1 7 6 f1283 3 1103 410 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24379
  · apply takeCell
    · decide +kernel
    · exact part24380
  · apply takeCell
    · decide +kernel
    · exact part24381
  · apply takeCell
    · decide +kernel
    · exact part24382
  · apply takeCell
    · decide +kernel
    · exact part24383
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24385
  · apply takeCell
    · decide +kernel
    · exact part24386
  · apply takeCell
    · decide +kernel
    · exact part24387
  · apply takeCell
    · decide +kernel
    · exact part24388
  · apply takeCell
    · decide +kernel
    · exact part24389
  · apply takeCell
    · decide +kernel
    · exact part24390
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part463600 : scan (.fork 59 deck) 1 7 4 f463600 5 5203 41140 = true := by decide +kernel
theorem part463601 : scan (.fork 59 deck) 1 7 4 f463601 5 15203 41141 = true := by decide +kernel
theorem part463602 : scan (.fork 59 deck) 1 7 4 f463602 5 25203 41142 = true := by decide +kernel
theorem part463603 : scan (.fork 59 deck) 1 7 4 f463603 5 35203 41143 = true := by decide +kernel
theorem part463605 : scan (.fork 59 deck) 1 7 4 f463605 5 55203 41145 = true := by decide +kernel
theorem part463609 : scan (.fork 59 deck) 1 7 4 f463609 5 95203 41149 = true := by decide +kernel
theorem part24400 : scan (.fork 59 deck) 1 7 5 f24400 4 5203 4114 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part463600
  · apply takeCell
    · decide +kernel
    · exact part463601
  · apply takeCell
    · decide +kernel
    · exact part463602
  · apply takeCell
    · decide +kernel
    · exact part463603
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part463605
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part463609
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24401 : scan (.fork 59 deck) 1 7 5 f24401 4 6203 4115 = true := by decide +kernel
theorem part24403 : scan (.fork 59 deck) 1 7 5 f24403 4 8203 4117 = true := by decide +kernel
theorem part24404 : scan (.fork 59 deck) 1 7 5 f24404 4 9203 4118 = true := by decide +kernel
theorem part24405 : scan (.fork 59 deck) 1 7 5 f24405 4 10203 4119 = true := by decide +kernel
theorem part24406 : scan (.fork 59 deck) 1 7 5 f24406 4 11203 4120 = true := by decide +kernel
theorem part463741 : scan (.fork 59 deck) 1 7 4 f463741 5 92203 41218 = true := by decide +kernel
theorem part463743 : scan (.fork 59 deck) 1 7 4 f463743 5 112203 41220 = true := by decide +kernel
theorem part463745 : scan (.fork 59 deck) 1 7 4 f463745 5 132203 41222 = true := by decide +kernel
theorem part463746 : scan (.fork 59 deck) 1 7 4 f463746 5 142203 41223 = true := by decide +kernel
theorem part24407 : scan (.fork 59 deck) 1 7 5 f24407 4 12203 4121 = true := by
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
    · exact part463741
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part463743
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part463745
  · apply takeCell
    · decide +kernel
    · exact part463746
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24408 : scan (.fork 59 deck) 1 7 5 f24408 4 13203 4122 = true := by decide +kernel
theorem part24409 : scan (.fork 59 deck) 1 7 5 f24409 4 14203 4123 = true := by decide +kernel
theorem part1284 : scan (.fork 59 deck) 1 7 6 f1284 3 1203 411 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24400
  · apply takeCell
    · decide +kernel
    · exact part24401
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24403
  · apply takeCell
    · decide +kernel
    · exact part24404
  · apply takeCell
    · decide +kernel
    · exact part24405
  · apply takeCell
    · decide +kernel
    · exact part24406
  · apply takeCell
    · decide +kernel
    · exact part24407
  · apply takeCell
    · decide +kernel
    · exact part24408
  · apply takeCell
    · decide +kernel
    · exact part24409
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24420 : scan (.fork 59 deck) 1 7 5 f24420 4 6303 4125 = true := by decide +kernel
theorem part24421 : scan (.fork 59 deck) 1 7 5 f24421 4 7303 4126 = true := by decide +kernel
theorem part24423 : scan (.fork 59 deck) 1 7 5 f24423 4 9303 4128 = true := by decide +kernel
theorem part24424 : scan (.fork 59 deck) 1 7 5 f24424 4 10303 4129 = true := by decide +kernel
theorem part24425 : scan (.fork 59 deck) 1 7 5 f24425 4 11303 4130 = true := by decide +kernel
theorem part24426 : scan (.fork 59 deck) 1 7 5 f24426 4 12303 4131 = true := by decide +kernel
theorem part24427 : scan (.fork 59 deck) 1 7 5 f24427 4 13303 4132 = true := by decide +kernel
theorem part24428 : scan (.fork 59 deck) 1 7 5 f24428 4 14303 4133 = true := by decide +kernel
theorem part24429 : scan (.fork 59 deck) 1 7 5 f24429 4 15303 4134 = true := by decide +kernel
theorem part1285 : scan (.fork 59 deck) 1 7 6 f1285 3 1303 412 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24420
  · apply takeCell
    · decide +kernel
    · exact part24421
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24423
  · apply takeCell
    · decide +kernel
    · exact part24424
  · apply takeCell
    · decide +kernel
    · exact part24425
  · apply takeCell
    · decide +kernel
    · exact part24426
  · apply takeCell
    · decide +kernel
    · exact part24427
  · apply takeCell
    · decide +kernel
    · exact part24428
  · apply takeCell
    · decide +kernel
    · exact part24429
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24440 : scan (.fork 59 deck) 1 7 5 f24440 4 7403 4136 = true := by decide +kernel
theorem part464380 : scan (.fork 59 deck) 1 7 4 f464380 5 18403 41371 = true := by decide +kernel
theorem part464381 : scan (.fork 59 deck) 1 7 4 f464381 5 28403 41372 = true := by decide +kernel
theorem part464382 : scan (.fork 59 deck) 1 7 4 f464382 5 38403 41373 = true := by decide +kernel
theorem part464383 : scan (.fork 59 deck) 1 7 4 f464383 5 48403 41374 = true := by decide +kernel
theorem part464386 : scan (.fork 59 deck) 1 7 4 f464386 5 78403 41377 = true := by decide +kernel
theorem part464387 : scan (.fork 59 deck) 1 7 4 f464387 5 88403 41378 = true := by decide +kernel
theorem part464388 : scan (.fork 59 deck) 1 7 4 f464388 5 98403 41379 = true := by decide +kernel
theorem part464389 : scan (.fork 59 deck) 1 7 4 f464389 5 108403 41380 = true := by decide +kernel
theorem part24441 : scan (.fork 59 deck) 1 7 5 f24441 4 8403 4137 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part464380
  · apply takeCell
    · decide +kernel
    · exact part464381
  · apply takeCell
    · decide +kernel
    · exact part464382
  · apply takeCell
    · decide +kernel
    · exact part464383
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part464386
  · apply takeCell
    · decide +kernel
    · exact part464387
  · apply takeCell
    · decide +kernel
    · exact part464388
  · apply takeCell
    · decide +kernel
    · exact part464389
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24442 : scan (.fork 59 deck) 1 7 5 f24442 4 9403 4138 = true := by decide +kernel
theorem part464420 : scan (.fork 59 deck) 1 7 4 f464420 5 40403 41393 = true := by decide +kernel
theorem part464421 : scan (.fork 59 deck) 1 7 4 f464421 5 50403 41394 = true := by decide +kernel
theorem part464425 : scan (.fork 59 deck) 1 7 4 f464425 5 90403 41398 = true := by decide +kernel
theorem part464426 : scan (.fork 59 deck) 1 7 4 f464426 5 100403 41399 = true := by decide +kernel
theorem part464427 : scan (.fork 59 deck) 1 7 4 f464427 5 110403 41400 = true := by decide +kernel
theorem part464429 : scan (.fork 59 deck) 1 7 4 f464429 5 130403 41402 = true := by decide +kernel
theorem part24443 : scan (.fork 59 deck) 1 7 5 f24443 4 10403 4139 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part464420
  · apply takeCell
    · decide +kernel
    · exact part464421
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part464425
  · apply takeCell
    · decide +kernel
    · exact part464426
  · apply takeCell
    · decide +kernel
    · exact part464427
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part464429
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24444 : scan (.fork 59 deck) 1 7 5 f24444 4 11403 4140 = true := by decide +kernel
theorem part464462 : scan (.fork 59 deck) 1 7 4 f464462 5 82403 41417 = true := by decide +kernel
theorem part464463 : scan (.fork 59 deck) 1 7 4 f464463 5 92403 41418 = true := by decide +kernel
theorem part464465 : scan (.fork 59 deck) 1 7 4 f464465 5 112403 41420 = true := by decide +kernel
theorem part464466 : scan (.fork 59 deck) 1 7 4 f464466 5 122403 41421 = true := by decide +kernel
theorem part464467 : scan (.fork 59 deck) 1 7 4 f464467 5 132403 41422 = true := by decide +kernel
theorem part464468 : scan (.fork 59 deck) 1 7 4 f464468 5 142403 41423 = true := by decide +kernel
theorem part464469 : scan (.fork 59 deck) 1 7 4 f464469 5 152403 41424 = true := by decide +kernel
theorem part24445 : scan (.fork 59 deck) 1 7 5 f24445 4 12403 4141 = true := by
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
    · exact part464462
  · apply takeCell
    · decide +kernel
    · exact part464463
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part464465
  · apply takeCell
    · decide +kernel
    · exact part464466
  · apply takeCell
    · decide +kernel
    · exact part464467
  · apply takeCell
    · decide +kernel
    · exact part464468
  · apply takeCell
    · decide +kernel
    · exact part464469
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part464479 : scan (.fork 59 deck) 1 7 4 f464479 5 63403 41425 = true := by decide +kernel
theorem part464480 : scan (.fork 59 deck) 1 7 4 f464480 5 73403 41426 = true := by decide +kernel
theorem part464481 : scan (.fork 59 deck) 1 7 4 f464481 5 83403 41427 = true := by decide +kernel
theorem part464482 : scan (.fork 59 deck) 1 7 4 f464482 5 93403 41428 = true := by decide +kernel
theorem part464483 : scan (.fork 59 deck) 1 7 4 f464483 5 103403 41429 = true := by decide +kernel
theorem part464484 : scan (.fork 59 deck) 1 7 4 f464484 5 113403 41430 = true := by decide +kernel
theorem part464485 : scan (.fork 59 deck) 1 7 4 f464485 5 123403 41431 = true := by decide +kernel
theorem part464486 : scan (.fork 59 deck) 1 7 4 f464486 5 133403 41432 = true := by decide +kernel
theorem part464487 : scan (.fork 59 deck) 1 7 4 f464487 5 143403 41433 = true := by decide +kernel
theorem part24446 : scan (.fork 59 deck) 1 7 5 f24446 4 13403 4142 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part464479
  · apply takeCell
    · decide +kernel
    · exact part464480
  · apply takeCell
    · decide +kernel
    · exact part464481
  · apply takeCell
    · decide +kernel
    · exact part464482
  · apply takeCell
    · decide +kernel
    · exact part464483
  · apply takeCell
    · decide +kernel
    · exact part464484
  · apply takeCell
    · decide +kernel
    · exact part464485
  · apply takeCell
    · decide +kernel
    · exact part464486
  · apply takeCell
    · decide +kernel
    · exact part464487
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24447 : scan (.fork 59 deck) 1 7 5 f24447 4 14403 4143 = true := by decide +kernel
theorem part24448 : scan (.fork 59 deck) 1 7 5 f24448 4 15403 4144 = true := by decide +kernel
theorem part24449 : scan (.fork 59 deck) 1 7 5 f24449 4 16403 4145 = true := by decide +kernel
theorem part1286 : scan (.fork 59 deck) 1 7 6 f1286 3 1403 413 = true := by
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
    · exact part24440
  · apply takeCell
    · decide +kernel
    · exact part24441
  · apply takeCell
    · decide +kernel
    · exact part24442
  · apply takeCell
    · decide +kernel
    · exact part24443
  · apply takeCell
    · decide +kernel
    · exact part24444
  · apply takeCell
    · decide +kernel
    · exact part24445
  · apply takeCell
    · decide +kernel
    · exact part24446
  · apply takeCell
    · decide +kernel
    · exact part24447
  · apply takeCell
    · decide +kernel
    · exact part24448
  · apply takeCell
    · decide +kernel
    · exact part24449
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24461 : scan (.fork 59 deck) 1 7 5 f24461 4 9503 4148 = true := by decide +kernel
theorem part24462 : scan (.fork 59 deck) 1 7 5 f24462 4 10503 4149 = true := by decide +kernel
theorem part24463 : scan (.fork 59 deck) 1 7 5 f24463 4 11503 4150 = true := by decide +kernel
theorem part24465 : scan (.fork 59 deck) 1 7 5 f24465 4 13503 4152 = true := by decide +kernel
theorem part24466 : scan (.fork 59 deck) 1 7 5 f24466 4 14503 4153 = true := by decide +kernel
theorem part24467 : scan (.fork 59 deck) 1 7 5 f24467 4 15503 4154 = true := by decide +kernel
theorem part24469 : scan (.fork 59 deck) 1 7 5 f24469 4 17503 4156 = true := by decide +kernel
theorem part24470 : scan (.fork 59 deck) 1 7 5 f24470 4 18503 4157 = true := by decide +kernel
theorem part1287 : scan (.fork 59 deck) 1 7 6 f1287 3 1503 414 = true := by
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
    · exact part24461
  · apply takeCell
    · decide +kernel
    · exact part24462
  · apply takeCell
    · decide +kernel
    · exact part24463
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24465
  · apply takeCell
    · decide +kernel
    · exact part24466
  · apply takeCell
    · decide +kernel
    · exact part24467
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24469
  · apply takeCell
    · decide +kernel
    · exact part24470
  · decide +kernel

theorem part24479 : scan (.fork 59 deck) 1 7 5 f24479 4 8603 4157 = true := by decide +kernel
theorem part24480 : scan (.fork 59 deck) 1 7 5 f24480 4 9603 4158 = true := by decide +kernel
theorem part24481 : scan (.fork 59 deck) 1 7 5 f24481 4 10603 4159 = true := by decide +kernel
theorem part24482 : scan (.fork 59 deck) 1 7 5 f24482 4 11603 4160 = true := by decide +kernel
theorem part24483 : scan (.fork 59 deck) 1 7 5 f24483 4 12603 4161 = true := by decide +kernel
theorem part465200 : scan (.fork 59 deck) 1 7 4 f465200 5 53603 41624 = true := by decide +kernel
theorem part465202 : scan (.fork 59 deck) 1 7 4 f465202 5 73603 41626 = true := by decide +kernel
theorem part465203 : scan (.fork 59 deck) 1 7 4 f465203 5 83603 41627 = true := by decide +kernel
theorem part465204 : scan (.fork 59 deck) 1 7 4 f465204 5 93603 41628 = true := by decide +kernel
theorem part465206 : scan (.fork 59 deck) 1 7 4 f465206 5 113603 41630 = true := by decide +kernel
theorem part465208 : scan (.fork 59 deck) 1 7 4 f465208 5 133603 41632 = true := by decide +kernel
theorem part24484 : scan (.fork 59 deck) 1 7 5 f24484 4 13603 4162 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part465200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part465202
  · apply takeCell
    · decide +kernel
    · exact part465203
  · apply takeCell
    · decide +kernel
    · exact part465204
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part465206
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part465208
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24485 : scan (.fork 59 deck) 1 7 5 f24485 4 14603 4163 = true := by decide +kernel
theorem part24487 : scan (.fork 59 deck) 1 7 5 f24487 4 16603 4165 = true := by decide +kernel
theorem part24488 : scan (.fork 59 deck) 1 7 5 f24488 4 17603 4166 = true := by decide +kernel
theorem part24489 : scan (.fork 59 deck) 1 7 5 f24489 4 18603 4167 = true := by decide +kernel
theorem part1288 : scan (.fork 59 deck) 1 7 6 f1288 3 1603 415 = true := by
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
    · exact part24479
  · apply takeCell
    · decide +kernel
    · exact part24480
  · apply takeCell
    · decide +kernel
    · exact part24481
  · apply takeCell
    · decide +kernel
    · exact part24482
  · apply takeCell
    · decide +kernel
    · exact part24483
  · apply takeCell
    · decide +kernel
    · exact part24484
  · apply takeCell
    · decide +kernel
    · exact part24485
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24487
  · apply takeCell
    · decide +kernel
    · exact part24488
  · apply takeCell
    · decide +kernel
    · exact part24489
  · decide +kernel

theorem part1289 : scan (.fork 59 deck) 1 7 6 f1289 3 1703 416 = true := by decide +kernel
theorem part1290 : scan (.fork 59 deck) 1 7 6 f1290 3 1803 417 = true := by decide +kernel
theorem part67 : scan (.fork 59 deck) 1 7 7 f67 2 103 40 = true := by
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
    · exact part1281
  · apply takeCell
    · decide +kernel
    · exact part1282
  · apply takeCell
    · decide +kernel
    · exact part1283
  · apply takeCell
    · decide +kernel
    · exact part1284
  · apply takeCell
    · decide +kernel
    · exact part1285
  · apply takeCell
    · decide +kernel
    · exact part1286
  · apply takeCell
    · decide +kernel
    · exact part1287
  · apply takeCell
    · decide +kernel
    · exact part1288
  · apply takeCell
    · decide +kernel
    · exact part1289
  · apply takeCell
    · decide +kernel
    · exact part1290
  · decide +kernel

theorem part1299 : scan (.fork 59 deck) 1 7 6 f1299 3 813 417 = true := by decide +kernel
theorem part1300 : scan (.fork 59 deck) 1 7 6 f1300 3 913 418 = true := by decide +kernel
theorem part1301 : scan (.fork 59 deck) 1 7 6 f1301 3 1013 419 = true := by decide +kernel
theorem part1302 : scan (.fork 59 deck) 1 7 6 f1302 3 1113 420 = true := by decide +kernel
theorem part1303 : scan (.fork 59 deck) 1 7 6 f1303 3 1213 421 = true := by decide +kernel
theorem part1304 : scan (.fork 59 deck) 1 7 6 f1304 3 1313 422 = true := by decide +kernel
theorem part1305 : scan (.fork 59 deck) 1 7 6 f1305 3 1413 423 = true := by decide +kernel
theorem part68 : scan (.fork 59 deck) 1 7 7 f68 2 113 41 = true := by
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
    · exact part1299
  · apply takeCell
    · decide +kernel
    · exact part1300
  · apply takeCell
    · decide +kernel
    · exact part1301
  · apply takeCell
    · decide +kernel
    · exact part1302
  · apply takeCell
    · decide +kernel
    · exact part1303
  · apply takeCell
    · decide +kernel
    · exact part1304
  · apply takeCell
    · decide +kernel
    · exact part1305
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1321 : scan (.fork 59 deck) 1 7 6 f1321 3 1123 430 = true := by decide +kernel
theorem part1322 : scan (.fork 59 deck) 1 7 6 f1322 3 1223 431 = true := by decide +kernel
theorem part25147 : scan (.fork 59 deck) 1 7 5 f25147 4 11323 4330 = true := by decide +kernel
theorem part25148 : scan (.fork 59 deck) 1 7 5 f25148 4 12323 4331 = true := by decide +kernel
theorem part25149 : scan (.fork 59 deck) 1 7 5 f25149 4 13323 4332 = true := by decide +kernel
theorem part1323 : scan (.fork 59 deck) 1 7 6 f1323 3 1323 432 = true := by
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
    · exact part25147
  · apply takeCell
    · decide +kernel
    · exact part25148
  · apply takeCell
    · decide +kernel
    · exact part25149
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1324 : scan (.fork 59 deck) 1 7 6 f1324 3 1423 433 = true := by decide +kernel
theorem part25181 : scan (.fork 59 deck) 1 7 5 f25181 4 7523 4346 = true := by decide +kernel
theorem part25182 : scan (.fork 59 deck) 1 7 5 f25182 4 8523 4347 = true := by decide +kernel
theorem part25183 : scan (.fork 59 deck) 1 7 5 f25183 4 9523 4348 = true := by decide +kernel
theorem part25184 : scan (.fork 59 deck) 1 7 5 f25184 4 10523 4349 = true := by decide +kernel
theorem part25185 : scan (.fork 59 deck) 1 7 5 f25185 4 11523 4350 = true := by decide +kernel
theorem part25186 : scan (.fork 59 deck) 1 7 5 f25186 4 12523 4351 = true := by decide +kernel
theorem part25187 : scan (.fork 59 deck) 1 7 5 f25187 4 13523 4352 = true := by decide +kernel
theorem part25188 : scan (.fork 59 deck) 1 7 5 f25188 4 14523 4353 = true := by decide +kernel
theorem part25189 : scan (.fork 59 deck) 1 7 5 f25189 4 15523 4354 = true := by decide +kernel
theorem part1325 : scan (.fork 59 deck) 1 7 6 f1325 3 1523 434 = true := by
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
    · exact part25181
  · apply takeCell
    · decide +kernel
    · exact part25182
  · apply takeCell
    · decide +kernel
    · exact part25183
  · apply takeCell
    · decide +kernel
    · exact part25184
  · apply takeCell
    · decide +kernel
    · exact part25185
  · apply takeCell
    · decide +kernel
    · exact part25186
  · apply takeCell
    · decide +kernel
    · exact part25187
  · apply takeCell
    · decide +kernel
    · exact part25188
  · apply takeCell
    · decide +kernel
    · exact part25189
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part25199 : scan (.fork 59 deck) 1 7 5 f25199 4 6623 4355 = true := by decide +kernel
theorem part25200 : scan (.fork 59 deck) 1 7 5 f25200 4 7623 4356 = true := by decide +kernel
theorem part25201 : scan (.fork 59 deck) 1 7 5 f25201 4 8623 4357 = true := by decide +kernel
theorem part25202 : scan (.fork 59 deck) 1 7 5 f25202 4 9623 4358 = true := by decide +kernel
theorem part25203 : scan (.fork 59 deck) 1 7 5 f25203 4 10623 4359 = true := by decide +kernel
theorem part25204 : scan (.fork 59 deck) 1 7 5 f25204 4 11623 4360 = true := by decide +kernel
theorem part25205 : scan (.fork 59 deck) 1 7 5 f25205 4 12623 4361 = true := by decide +kernel
theorem part478920 : scan (.fork 59 deck) 1 7 4 f478920 5 73623 43626 = true := by decide +kernel
theorem part478921 : scan (.fork 59 deck) 1 7 4 f478921 5 83623 43627 = true := by decide +kernel
theorem part478922 : scan (.fork 59 deck) 1 7 4 f478922 5 93623 43628 = true := by decide +kernel
theorem part478923 : scan (.fork 59 deck) 1 7 4 f478923 5 103623 43629 = true := by decide +kernel
theorem part478924 : scan (.fork 59 deck) 1 7 4 f478924 5 113623 43630 = true := by decide +kernel
theorem part478926 : scan (.fork 59 deck) 1 7 4 f478926 5 133623 43632 = true := by decide +kernel
theorem part478928 : scan (.fork 59 deck) 1 7 4 f478928 5 153623 43634 = true := by decide +kernel
theorem part25206 : scan (.fork 59 deck) 1 7 5 f25206 4 13623 4362 = true := by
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
    · exact part478920
  · apply takeCell
    · decide +kernel
    · exact part478921
  · apply takeCell
    · decide +kernel
    · exact part478922
  · apply takeCell
    · decide +kernel
    · exact part478923
  · apply takeCell
    · decide +kernel
    · exact part478924
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part478926
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part478928
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part25208 : scan (.fork 59 deck) 1 7 5 f25208 4 15623 4364 = true := by decide +kernel
theorem part25209 : scan (.fork 59 deck) 1 7 5 f25209 4 16623 4365 = true := by decide +kernel
theorem part1326 : scan (.fork 59 deck) 1 7 6 f1326 3 1623 435 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part25199
  · apply takeCell
    · decide +kernel
    · exact part25200
  · apply takeCell
    · decide +kernel
    · exact part25201
  · apply takeCell
    · decide +kernel
    · exact part25202
  · apply takeCell
    · decide +kernel
    · exact part25203
  · apply takeCell
    · decide +kernel
    · exact part25204
  · apply takeCell
    · decide +kernel
    · exact part25205
  · apply takeCell
    · decide +kernel
    · exact part25206
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part25208
  · apply takeCell
    · decide +kernel
    · exact part25209
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1327 : scan (.fork 59 deck) 1 7 6 f1327 3 1723 436 = true := by decide +kernel
theorem part25239 : scan (.fork 59 deck) 1 7 5 f25239 4 8823 4377 = true := by decide +kernel
theorem part25240 : scan (.fork 59 deck) 1 7 5 f25240 4 9823 4378 = true := by decide +kernel
theorem part25241 : scan (.fork 59 deck) 1 7 5 f25241 4 10823 4379 = true := by decide +kernel
theorem part25244 : scan (.fork 59 deck) 1 7 5 f25244 4 13823 4382 = true := by decide +kernel
theorem part25245 : scan (.fork 59 deck) 1 7 5 f25245 4 14823 4383 = true := by decide +kernel
theorem part25246 : scan (.fork 59 deck) 1 7 5 f25246 4 15823 4384 = true := by decide +kernel
theorem part25247 : scan (.fork 59 deck) 1 7 5 f25247 4 16823 4385 = true := by decide +kernel
theorem part1328 : scan (.fork 59 deck) 1 7 6 f1328 3 1823 437 = true := by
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
    · exact part25239
  · apply takeCell
    · decide +kernel
    · exact part25240
  · apply takeCell
    · decide +kernel
    · exact part25241
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part25244
  · apply takeCell
    · decide +kernel
    · exact part25245
  · apply takeCell
    · decide +kernel
    · exact part25246
  · apply takeCell
    · decide +kernel
    · exact part25247
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part25260 : scan (.fork 59 deck) 1 7 5 f25260 4 10923 4389 = true := by decide +kernel
theorem part25263 : scan (.fork 59 deck) 1 7 5 f25263 4 13923 4392 = true := by decide +kernel
theorem part25265 : scan (.fork 59 deck) 1 7 5 f25265 4 15923 4394 = true := by decide +kernel
theorem part25267 : scan (.fork 59 deck) 1 7 5 f25267 4 17923 4396 = true := by decide +kernel
theorem part25269 : scan (.fork 59 deck) 1 7 5 f25269 4 19923 4398 = true := by decide +kernel
theorem part1329 : scan (.fork 59 deck) 1 7 6 f1329 3 1923 438 = true := by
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
    · exact part25260
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part25263
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part25265
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part25267
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part25269

theorem part69 : scan (.fork 59 deck) 1 7 7 f69 2 123 42 = true := by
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
    · exact part1321
  · apply takeCell
    · decide +kernel
    · exact part1322
  · apply takeCell
    · decide +kernel
    · exact part1323
  · apply takeCell
    · decide +kernel
    · exact part1324
  · apply takeCell
    · decide +kernel
    · exact part1325
  · apply takeCell
    · decide +kernel
    · exact part1326
  · apply takeCell
    · decide +kernel
    · exact part1327
  · apply takeCell
    · decide +kernel
    · exact part1328
  · apply takeCell
    · decide +kernel
    · exact part1329

theorem part3 : scan (.fork 59 deck) 1 7 8 f3 1 3 3 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part57
  · apply takeCell
    · decide +kernel
    · exact part58
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61
  · apply takeCell
    · decide +kernel
    · exact part62
  · apply takeCell
    · decide +kernel
    · exact part63
  · apply takeCell
    · decide +kernel
    · exact part64
  · apply takeCell
    · decide +kernel
    · exact part65
  · apply takeCell
    · decide +kernel
    · exact part66
  · apply takeCell
    · decide +kernel
    · exact part67
  · apply takeCell
    · decide +kernel
    · exact part68
  · apply takeCell
    · decide +kernel
    · exact part69
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FourPhase.Prefix.Numeric.CardsSeven
