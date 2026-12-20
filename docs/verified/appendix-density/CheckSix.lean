import CardsSix

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSix
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part370 : scan (.fork 48 deck) 1 6 5 f370 3 901 109 = true := by decide +kernel
theorem part371 : scan (.fork 48 deck) 1 6 5 f371 3 1001 110 = true := by decide +kernel
theorem part376 : scan (.fork 48 deck) 1 6 5 f376 3 1501 115 = true := by decide +kernel
theorem part378 : scan (.fork 48 deck) 1 6 5 f378 3 1701 117 = true := by decide +kernel
theorem part379 : scan (.fork 48 deck) 1 6 5 f379 3 1801 118 = true := by decide +kernel
theorem part19 : scan (.fork 48 deck) 1 6 6 f19 2 1 10 = true := by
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
    · exact part370
  · apply takeCell
    · decide +kernel
    · exact part371
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part376
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part378
  · apply takeCell
    · decide +kernel
    · exact part379

theorem part380 : scan (.fork 48 deck) 1 6 5 f380 3 11 110 = true := by decide +kernel
theorem part381 : scan (.fork 48 deck) 1 6 5 f381 3 111 111 = true := by decide +kernel
theorem part7260 : scan (.fork 48 deck) 1 6 4 f7260 4 2211 1122 = true := by decide +kernel
theorem part7261 : scan (.fork 48 deck) 1 6 4 f7261 4 3211 1123 = true := by decide +kernel
theorem part7262 : scan (.fork 48 deck) 1 6 4 f7262 4 4211 1124 = true := by decide +kernel
theorem part7263 : scan (.fork 48 deck) 1 6 4 f7263 4 5211 1125 = true := by decide +kernel
theorem part7264 : scan (.fork 48 deck) 1 6 4 f7264 4 6211 1126 = true := by decide +kernel
theorem part7265 : scan (.fork 48 deck) 1 6 4 f7265 4 7211 1127 = true := by decide +kernel
theorem part7268 : scan (.fork 48 deck) 1 6 4 f7268 4 10211 1130 = true := by decide +kernel
theorem part7270 : scan (.fork 48 deck) 1 6 4 f7270 4 12211 1132 = true := by decide +kernel
theorem part382 : scan (.fork 48 deck) 1 6 5 f382 3 211 112 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7260
  · apply takeCell
    · decide +kernel
    · exact part7261
  · apply takeCell
    · decide +kernel
    · exact part7262
  · apply takeCell
    · decide +kernel
    · exact part7263
  · apply takeCell
    · decide +kernel
    · exact part7264
  · apply takeCell
    · decide +kernel
    · exact part7265
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7268
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7270
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part383 : scan (.fork 48 deck) 1 6 5 f383 3 311 113 = true := by decide +kernel
theorem part384 : scan (.fork 48 deck) 1 6 5 f384 3 411 114 = true := by decide +kernel
theorem part385 : scan (.fork 48 deck) 1 6 5 f385 3 511 115 = true := by decide +kernel
theorem part386 : scan (.fork 48 deck) 1 6 5 f386 3 611 116 = true := by decide +kernel
theorem part387 : scan (.fork 48 deck) 1 6 5 f387 3 711 117 = true := by decide +kernel
theorem part390 : scan (.fork 48 deck) 1 6 5 f390 3 1011 120 = true := by decide +kernel
theorem part20 : scan (.fork 48 deck) 1 6 6 f20 2 11 11 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part380
  · apply takeCell
    · decide +kernel
    · exact part381
  · apply takeCell
    · decide +kernel
    · exact part382
  · apply takeCell
    · decide +kernel
    · exact part383
  · apply takeCell
    · decide +kernel
    · exact part384
  · apply takeCell
    · decide +kernel
    · exact part385
  · apply takeCell
    · decide +kernel
    · exact part386
  · apply takeCell
    · decide +kernel
    · exact part387
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part390
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part401 : scan (.fork 48 deck) 1 6 5 f401 3 221 122 = true := by decide +kernel
theorem part402 : scan (.fork 48 deck) 1 6 5 f402 3 321 123 = true := by decide +kernel
theorem part403 : scan (.fork 48 deck) 1 6 5 f403 3 421 124 = true := by decide +kernel
theorem part404 : scan (.fork 48 deck) 1 6 5 f404 3 521 125 = true := by decide +kernel
theorem part405 : scan (.fork 48 deck) 1 6 5 f405 3 621 126 = true := by decide +kernel
theorem part406 : scan (.fork 48 deck) 1 6 5 f406 3 721 127 = true := by decide +kernel
theorem part407 : scan (.fork 48 deck) 1 6 5 f407 3 821 128 = true := by decide +kernel
theorem part408 : scan (.fork 48 deck) 1 6 5 f408 3 921 129 = true := by decide +kernel
theorem part409 : scan (.fork 48 deck) 1 6 5 f409 3 1021 130 = true := by decide +kernel
theorem part410 : scan (.fork 48 deck) 1 6 5 f410 3 1121 131 = true := by decide +kernel
theorem part21 : scan (.fork 48 deck) 1 6 6 f21 2 21 12 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part401
  · apply takeCell
    · decide +kernel
    · exact part402
  · apply takeCell
    · decide +kernel
    · exact part403
  · apply takeCell
    · decide +kernel
    · exact part404
  · apply takeCell
    · decide +kernel
    · exact part405
  · apply takeCell
    · decide +kernel
    · exact part406
  · apply takeCell
    · decide +kernel
    · exact part407
  · apply takeCell
    · decide +kernel
    · exact part408
  · apply takeCell
    · decide +kernel
    · exact part409
  · apply takeCell
    · decide +kernel
    · exact part410
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part419 : scan (.fork 48 deck) 1 6 5 f419 3 131 131 = true := by decide +kernel
theorem part7980 : scan (.fork 48 deck) 1 6 4 f7980 4 231 1320 = true := by decide +kernel
theorem part7981 : scan (.fork 48 deck) 1 6 4 f7981 4 1231 1321 = true := by decide +kernel
theorem part7982 : scan (.fork 48 deck) 1 6 4 f7982 4 2231 1322 = true := by decide +kernel
theorem part7983 : scan (.fork 48 deck) 1 6 4 f7983 4 3231 1323 = true := by decide +kernel
theorem part7984 : scan (.fork 48 deck) 1 6 4 f7984 4 4231 1324 = true := by decide +kernel
theorem part7988 : scan (.fork 48 deck) 1 6 4 f7988 4 8231 1328 = true := by decide +kernel
theorem part420 : scan (.fork 48 deck) 1 6 5 f420 3 231 132 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part7980
  · apply takeCell
    · decide +kernel
    · exact part7981
  · apply takeCell
    · decide +kernel
    · exact part7982
  · apply takeCell
    · decide +kernel
    · exact part7983
  · apply takeCell
    · decide +kernel
    · exact part7984
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7988
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7999 : scan (.fork 48 deck) 1 6 4 f7999 4 331 1330 = true := by decide +kernel
theorem part8000 : scan (.fork 48 deck) 1 6 4 f8000 4 1331 1331 = true := by decide +kernel
theorem part8001 : scan (.fork 48 deck) 1 6 4 f8001 4 2331 1332 = true := by decide +kernel
theorem part8002 : scan (.fork 48 deck) 1 6 4 f8002 4 3331 1333 = true := by decide +kernel
theorem part8007 : scan (.fork 48 deck) 1 6 4 f8007 4 8331 1338 = true := by decide +kernel
theorem part8008 : scan (.fork 48 deck) 1 6 4 f8008 4 9331 1339 = true := by decide +kernel
theorem part8009 : scan (.fork 48 deck) 1 6 4 f8009 4 10331 1340 = true := by decide +kernel
theorem part421 : scan (.fork 48 deck) 1 6 5 f421 3 331 133 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part7999
  · apply takeCell
    · decide +kernel
    · exact part8000
  · apply takeCell
    · decide +kernel
    · exact part8001
  · apply takeCell
    · decide +kernel
    · exact part8002
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8007
  · apply takeCell
    · decide +kernel
    · exact part8008
  · apply takeCell
    · decide +kernel
    · exact part8009
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part422 : scan (.fork 48 deck) 1 6 5 f422 3 431 134 = true := by decide +kernel
theorem part8040 : scan (.fork 48 deck) 1 6 4 f8040 4 3531 1353 = true := by decide +kernel
theorem part8042 : scan (.fork 48 deck) 1 6 4 f8042 4 5531 1355 = true := by decide +kernel
theorem part8043 : scan (.fork 48 deck) 1 6 4 f8043 4 6531 1356 = true := by decide +kernel
theorem part8044 : scan (.fork 48 deck) 1 6 4 f8044 4 7531 1357 = true := by decide +kernel
theorem part8045 : scan (.fork 48 deck) 1 6 4 f8045 4 8531 1358 = true := by decide +kernel
theorem part8046 : scan (.fork 48 deck) 1 6 4 f8046 4 9531 1359 = true := by decide +kernel
theorem part8047 : scan (.fork 48 deck) 1 6 4 f8047 4 10531 1360 = true := by decide +kernel
theorem part423 : scan (.fork 48 deck) 1 6 5 f423 3 531 135 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8042
  · apply takeCell
    · decide +kernel
    · exact part8043
  · apply takeCell
    · decide +kernel
    · exact part8044
  · apply takeCell
    · decide +kernel
    · exact part8045
  · apply takeCell
    · decide +kernel
    · exact part8046
  · apply takeCell
    · decide +kernel
    · exact part8047
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part424 : scan (.fork 48 deck) 1 6 5 f424 3 631 136 = true := by decide +kernel
theorem part8080 : scan (.fork 48 deck) 1 6 4 f8080 4 5731 1375 = true := by decide +kernel
theorem part8081 : scan (.fork 48 deck) 1 6 4 f8081 4 6731 1376 = true := by decide +kernel
theorem part8082 : scan (.fork 48 deck) 1 6 4 f8082 4 7731 1377 = true := by decide +kernel
theorem part8083 : scan (.fork 48 deck) 1 6 4 f8083 4 8731 1378 = true := by decide +kernel
theorem part8084 : scan (.fork 48 deck) 1 6 4 f8084 4 9731 1379 = true := by decide +kernel
theorem part8085 : scan (.fork 48 deck) 1 6 4 f8085 4 10731 1380 = true := by decide +kernel
theorem part8087 : scan (.fork 48 deck) 1 6 4 f8087 4 12731 1382 = true := by decide +kernel
theorem part8089 : scan (.fork 48 deck) 1 6 4 f8089 4 14731 1384 = true := by decide +kernel
theorem part425 : scan (.fork 48 deck) 1 6 5 f425 3 731 137 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8080
  · apply takeCell
    · decide +kernel
    · exact part8081
  · apply takeCell
    · decide +kernel
    · exact part8082
  · apply takeCell
    · decide +kernel
    · exact part8083
  · apply takeCell
    · decide +kernel
    · exact part8084
  · apply takeCell
    · decide +kernel
    · exact part8085
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8087
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8089
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part426 : scan (.fork 48 deck) 1 6 5 f426 3 831 138 = true := by decide +kernel
theorem part427 : scan (.fork 48 deck) 1 6 5 f427 3 931 139 = true := by decide +kernel
theorem part428 : scan (.fork 48 deck) 1 6 5 f428 3 1031 140 = true := by decide +kernel
theorem part429 : scan (.fork 48 deck) 1 6 5 f429 3 1131 141 = true := by decide +kernel
theorem part430 : scan (.fork 48 deck) 1 6 5 f430 3 1231 142 = true := by decide +kernel
theorem part22 : scan (.fork 48 deck) 1 6 6 f22 2 31 13 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part419
  · apply takeCell
    · decide +kernel
    · exact part420
  · apply takeCell
    · decide +kernel
    · exact part421
  · apply takeCell
    · decide +kernel
    · exact part422
  · apply takeCell
    · decide +kernel
    · exact part423
  · apply takeCell
    · decide +kernel
    · exact part424
  · apply takeCell
    · decide +kernel
    · exact part425
  · apply takeCell
    · decide +kernel
    · exact part426
  · apply takeCell
    · decide +kernel
    · exact part427
  · apply takeCell
    · decide +kernel
    · exact part428
  · apply takeCell
    · decide +kernel
    · exact part429
  · apply takeCell
    · decide +kernel
    · exact part430
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part439 : scan (.fork 48 deck) 1 6 5 f439 3 241 142 = true := by decide +kernel
theorem part440 : scan (.fork 48 deck) 1 6 5 f440 3 341 143 = true := by decide +kernel
theorem part8380 : scan (.fork 48 deck) 1 6 4 f8380 4 1441 1441 = true := by decide +kernel
theorem part8381 : scan (.fork 48 deck) 1 6 4 f8381 4 2441 1442 = true := by decide +kernel
theorem part8382 : scan (.fork 48 deck) 1 6 4 f8382 4 3441 1443 = true := by decide +kernel
theorem part8383 : scan (.fork 48 deck) 1 6 4 f8383 4 4441 1444 = true := by decide +kernel
theorem part8384 : scan (.fork 48 deck) 1 6 4 f8384 4 5441 1445 = true := by decide +kernel
theorem part8385 : scan (.fork 48 deck) 1 6 4 f8385 4 6441 1446 = true := by decide +kernel
theorem part8388 : scan (.fork 48 deck) 1 6 4 f8388 4 9441 1449 = true := by decide +kernel
theorem part8389 : scan (.fork 48 deck) 1 6 4 f8389 4 10441 1450 = true := by decide +kernel
theorem part8390 : scan (.fork 48 deck) 1 6 4 f8390 4 11441 1451 = true := by decide +kernel
theorem part441 : scan (.fork 48 deck) 1 6 5 f441 3 441 144 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8380
  · apply takeCell
    · decide +kernel
    · exact part8381
  · apply takeCell
    · decide +kernel
    · exact part8382
  · apply takeCell
    · decide +kernel
    · exact part8383
  · apply takeCell
    · decide +kernel
    · exact part8384
  · apply takeCell
    · decide +kernel
    · exact part8385
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8388
  · apply takeCell
    · decide +kernel
    · exact part8389
  · apply takeCell
    · decide +kernel
    · exact part8390
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part442 : scan (.fork 48 deck) 1 6 5 f442 3 541 145 = true := by decide +kernel
theorem part8419 : scan (.fork 48 deck) 1 6 4 f8419 4 2641 1462 = true := by decide +kernel
theorem part8421 : scan (.fork 48 deck) 1 6 4 f8421 4 4641 1464 = true := by decide +kernel
theorem part8422 : scan (.fork 48 deck) 1 6 4 f8422 4 5641 1465 = true := by decide +kernel
theorem part8423 : scan (.fork 48 deck) 1 6 4 f8423 4 6641 1466 = true := by decide +kernel
theorem part8424 : scan (.fork 48 deck) 1 6 4 f8424 4 7641 1467 = true := by decide +kernel
theorem part8425 : scan (.fork 48 deck) 1 6 4 f8425 4 8641 1468 = true := by decide +kernel
theorem part8426 : scan (.fork 48 deck) 1 6 4 f8426 4 9641 1469 = true := by decide +kernel
theorem part8427 : scan (.fork 48 deck) 1 6 4 f8427 4 10641 1470 = true := by decide +kernel
theorem part8429 : scan (.fork 48 deck) 1 6 4 f8429 4 12641 1472 = true := by decide +kernel
theorem part8430 : scan (.fork 48 deck) 1 6 4 f8430 4 13641 1473 = true := by decide +kernel
theorem part443 : scan (.fork 48 deck) 1 6 5 f443 3 641 146 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8419
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8421
  · apply takeCell
    · decide +kernel
    · exact part8422
  · apply takeCell
    · decide +kernel
    · exact part8423
  · apply takeCell
    · decide +kernel
    · exact part8424
  · apply takeCell
    · decide +kernel
    · exact part8425
  · apply takeCell
    · decide +kernel
    · exact part8426
  · apply takeCell
    · decide +kernel
    · exact part8427
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8429
  · apply takeCell
    · decide +kernel
    · exact part8430
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8440 : scan (.fork 48 deck) 1 6 4 f8440 4 4741 1474 = true := by decide +kernel
theorem part8441 : scan (.fork 48 deck) 1 6 4 f8441 4 5741 1475 = true := by decide +kernel
theorem part8442 : scan (.fork 48 deck) 1 6 4 f8442 4 6741 1476 = true := by decide +kernel
theorem part8443 : scan (.fork 48 deck) 1 6 4 f8443 4 7741 1477 = true := by decide +kernel
theorem part8444 : scan (.fork 48 deck) 1 6 4 f8444 4 8741 1478 = true := by decide +kernel
theorem part8445 : scan (.fork 48 deck) 1 6 4 f8445 4 9741 1479 = true := by decide +kernel
theorem part8448 : scan (.fork 48 deck) 1 6 4 f8448 4 12741 1482 = true := by decide +kernel
theorem part8449 : scan (.fork 48 deck) 1 6 4 f8449 4 13741 1483 = true := by decide +kernel
theorem part444 : scan (.fork 48 deck) 1 6 5 f444 3 741 147 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8440
  · apply takeCell
    · decide +kernel
    · exact part8441
  · apply takeCell
    · decide +kernel
    · exact part8442
  · apply takeCell
    · decide +kernel
    · exact part8443
  · apply takeCell
    · decide +kernel
    · exact part8444
  · apply takeCell
    · decide +kernel
    · exact part8445
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8448
  · apply takeCell
    · decide +kernel
    · exact part8449
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part445 : scan (.fork 48 deck) 1 6 5 f445 3 841 148 = true := by decide +kernel
theorem part446 : scan (.fork 48 deck) 1 6 5 f446 3 941 149 = true := by decide +kernel
theorem part447 : scan (.fork 48 deck) 1 6 5 f447 3 1041 150 = true := by decide +kernel
theorem part448 : scan (.fork 48 deck) 1 6 5 f448 3 1141 151 = true := by decide +kernel
theorem part449 : scan (.fork 48 deck) 1 6 5 f449 3 1241 152 = true := by decide +kernel
theorem part450 : scan (.fork 48 deck) 1 6 5 f450 3 1341 153 = true := by decide +kernel
theorem part23 : scan (.fork 48 deck) 1 6 6 f23 2 41 14 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part439
  · apply takeCell
    · decide +kernel
    · exact part440
  · apply takeCell
    · decide +kernel
    · exact part441
  · apply takeCell
    · decide +kernel
    · exact part442
  · apply takeCell
    · decide +kernel
    · exact part443
  · apply takeCell
    · decide +kernel
    · exact part444
  · apply takeCell
    · decide +kernel
    · exact part445
  · apply takeCell
    · decide +kernel
    · exact part446
  · apply takeCell
    · decide +kernel
    · exact part447
  · apply takeCell
    · decide +kernel
    · exact part448
  · apply takeCell
    · decide +kernel
    · exact part449
  · apply takeCell
    · decide +kernel
    · exact part450
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part460 : scan (.fork 48 deck) 1 6 5 f460 3 451 154 = true := by decide +kernel
theorem part8759 : scan (.fork 48 deck) 1 6 4 f8759 4 551 1550 = true := by decide +kernel
theorem part8760 : scan (.fork 48 deck) 1 6 4 f8760 4 1551 1551 = true := by decide +kernel
theorem part8761 : scan (.fork 48 deck) 1 6 4 f8761 4 2551 1552 = true := by decide +kernel
theorem part8763 : scan (.fork 48 deck) 1 6 4 f8763 4 4551 1554 = true := by decide +kernel
theorem part8764 : scan (.fork 48 deck) 1 6 4 f8764 4 5551 1555 = true := by decide +kernel
theorem part8765 : scan (.fork 48 deck) 1 6 4 f8765 4 6551 1556 = true := by decide +kernel
theorem part8766 : scan (.fork 48 deck) 1 6 4 f8766 4 7551 1557 = true := by decide +kernel
theorem part8767 : scan (.fork 48 deck) 1 6 4 f8767 4 8551 1558 = true := by decide +kernel
theorem part8768 : scan (.fork 48 deck) 1 6 4 f8768 4 9551 1559 = true := by decide +kernel
theorem part461 : scan (.fork 48 deck) 1 6 5 f461 3 551 155 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part8759
  · apply takeCell
    · decide +kernel
    · exact part8760
  · apply takeCell
    · decide +kernel
    · exact part8761
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8763
  · apply takeCell
    · decide +kernel
    · exact part8764
  · apply takeCell
    · decide +kernel
    · exact part8765
  · apply takeCell
    · decide +kernel
    · exact part8766
  · apply takeCell
    · decide +kernel
    · exact part8767
  · apply takeCell
    · decide +kernel
    · exact part8768
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8780 : scan (.fork 48 deck) 1 6 4 f8780 4 2651 1562 = true := by decide +kernel
theorem part8781 : scan (.fork 48 deck) 1 6 4 f8781 4 3651 1563 = true := by decide +kernel
theorem part8782 : scan (.fork 48 deck) 1 6 4 f8782 4 4651 1564 = true := by decide +kernel
theorem part8783 : scan (.fork 48 deck) 1 6 4 f8783 4 5651 1565 = true := by decide +kernel
theorem part8784 : scan (.fork 48 deck) 1 6 4 f8784 4 6651 1566 = true := by decide +kernel
theorem part8787 : scan (.fork 48 deck) 1 6 4 f8787 4 9651 1569 = true := by decide +kernel
theorem part8788 : scan (.fork 48 deck) 1 6 4 f8788 4 10651 1570 = true := by decide +kernel
theorem part8789 : scan (.fork 48 deck) 1 6 4 f8789 4 11651 1571 = true := by decide +kernel
theorem part8790 : scan (.fork 48 deck) 1 6 4 f8790 4 12651 1572 = true := by decide +kernel
theorem part462 : scan (.fork 48 deck) 1 6 5 f462 3 651 156 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8780
  · apply takeCell
    · decide +kernel
    · exact part8781
  · apply takeCell
    · decide +kernel
    · exact part8782
  · apply takeCell
    · decide +kernel
    · exact part8783
  · apply takeCell
    · decide +kernel
    · exact part8784
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8787
  · apply takeCell
    · decide +kernel
    · exact part8788
  · apply takeCell
    · decide +kernel
    · exact part8789
  · apply takeCell
    · decide +kernel
    · exact part8790
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8800 : scan (.fork 48 deck) 1 6 4 f8800 4 3751 1573 = true := by decide +kernel
theorem part8802 : scan (.fork 48 deck) 1 6 4 f8802 4 5751 1575 = true := by decide +kernel
theorem part8803 : scan (.fork 48 deck) 1 6 4 f8803 4 6751 1576 = true := by decide +kernel
theorem part8804 : scan (.fork 48 deck) 1 6 4 f8804 4 7751 1577 = true := by decide +kernel
theorem part8805 : scan (.fork 48 deck) 1 6 4 f8805 4 8751 1578 = true := by decide +kernel
theorem part8806 : scan (.fork 48 deck) 1 6 4 f8806 4 9751 1579 = true := by decide +kernel
theorem part463 : scan (.fork 48 deck) 1 6 5 f463 3 751 157 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8802
  · apply takeCell
    · decide +kernel
    · exact part8803
  · apply takeCell
    · decide +kernel
    · exact part8804
  · apply takeCell
    · decide +kernel
    · exact part8805
  · apply takeCell
    · decide +kernel
    · exact part8806
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part464 : scan (.fork 48 deck) 1 6 5 f464 3 851 158 = true := by decide +kernel
theorem part8840 : scan (.fork 48 deck) 1 6 4 f8840 4 5951 1595 = true := by decide +kernel
theorem part8841 : scan (.fork 48 deck) 1 6 4 f8841 4 6951 1596 = true := by decide +kernel
theorem part8843 : scan (.fork 48 deck) 1 6 4 f8843 4 8951 1598 = true := by decide +kernel
theorem part8844 : scan (.fork 48 deck) 1 6 4 f8844 4 9951 1599 = true := by decide +kernel
theorem part8845 : scan (.fork 48 deck) 1 6 4 f8845 4 10951 1600 = true := by decide +kernel
theorem part8846 : scan (.fork 48 deck) 1 6 4 f8846 4 11951 1601 = true := by decide +kernel
theorem part8847 : scan (.fork 48 deck) 1 6 4 f8847 4 12951 1602 = true := by decide +kernel
theorem part8848 : scan (.fork 48 deck) 1 6 4 f8848 4 13951 1603 = true := by decide +kernel
theorem part8849 : scan (.fork 48 deck) 1 6 4 f8849 4 14951 1604 = true := by decide +kernel
theorem part465 : scan (.fork 48 deck) 1 6 5 f465 3 951 159 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8840
  · apply takeCell
    · decide +kernel
    · exact part8841
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8843
  · apply takeCell
    · decide +kernel
    · exact part8844
  · apply takeCell
    · decide +kernel
    · exact part8845
  · apply takeCell
    · decide +kernel
    · exact part8846
  · apply takeCell
    · decide +kernel
    · exact part8847
  · apply takeCell
    · decide +kernel
    · exact part8848
  · apply takeCell
    · decide +kernel
    · exact part8849
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8864 : scan (.fork 48 deck) 1 6 4 f8864 4 11051 1610 = true := by decide +kernel
theorem part8865 : scan (.fork 48 deck) 1 6 4 f8865 4 12051 1611 = true := by decide +kernel
theorem part8866 : scan (.fork 48 deck) 1 6 4 f8866 4 13051 1612 = true := by decide +kernel
theorem part8867 : scan (.fork 48 deck) 1 6 4 f8867 4 14051 1613 = true := by decide +kernel
theorem part8868 : scan (.fork 48 deck) 1 6 4 f8868 4 15051 1614 = true := by decide +kernel
theorem part8869 : scan (.fork 48 deck) 1 6 4 f8869 4 16051 1615 = true := by decide +kernel
theorem part8870 : scan (.fork 48 deck) 1 6 4 f8870 4 17051 1616 = true := by decide +kernel
theorem part466 : scan (.fork 48 deck) 1 6 5 f466 3 1051 160 = true := by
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
    · exact part8864
  · apply takeCell
    · decide +kernel
    · exact part8865
  · apply takeCell
    · decide +kernel
    · exact part8866
  · apply takeCell
    · decide +kernel
    · exact part8867
  · apply takeCell
    · decide +kernel
    · exact part8868
  · apply takeCell
    · decide +kernel
    · exact part8869
  · apply takeCell
    · decide +kernel
    · exact part8870
  · decide +kernel
  · decide +kernel

theorem part8881 : scan (.fork 48 deck) 1 6 4 f8881 4 9151 1618 = true := by decide +kernel
theorem part8882 : scan (.fork 48 deck) 1 6 4 f8882 4 10151 1619 = true := by decide +kernel
theorem part8883 : scan (.fork 48 deck) 1 6 4 f8883 4 11151 1620 = true := by decide +kernel
theorem part8884 : scan (.fork 48 deck) 1 6 4 f8884 4 12151 1621 = true := by decide +kernel
theorem part8885 : scan (.fork 48 deck) 1 6 4 f8885 4 13151 1622 = true := by decide +kernel
theorem part8886 : scan (.fork 48 deck) 1 6 4 f8886 4 14151 1623 = true := by decide +kernel
theorem part8887 : scan (.fork 48 deck) 1 6 4 f8887 4 15151 1624 = true := by decide +kernel
theorem part8888 : scan (.fork 48 deck) 1 6 4 f8888 4 16151 1625 = true := by decide +kernel
theorem part8889 : scan (.fork 48 deck) 1 6 4 f8889 4 17151 1626 = true := by decide +kernel
theorem part8890 : scan (.fork 48 deck) 1 6 4 f8890 4 18151 1627 = true := by decide +kernel
theorem part467 : scan (.fork 48 deck) 1 6 5 f467 3 1151 161 = true := by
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
    · exact part8881
  · apply takeCell
    · decide +kernel
    · exact part8882
  · apply takeCell
    · decide +kernel
    · exact part8883
  · apply takeCell
    · decide +kernel
    · exact part8884
  · apply takeCell
    · decide +kernel
    · exact part8885
  · apply takeCell
    · decide +kernel
    · exact part8886
  · apply takeCell
    · decide +kernel
    · exact part8887
  · apply takeCell
    · decide +kernel
    · exact part8888
  · apply takeCell
    · decide +kernel
    · exact part8889
  · apply takeCell
    · decide +kernel
    · exact part8890
  · decide +kernel

theorem part8901 : scan (.fork 48 deck) 1 6 4 f8901 4 10251 1629 = true := by decide +kernel
theorem part8902 : scan (.fork 48 deck) 1 6 4 f8902 4 11251 1630 = true := by decide +kernel
theorem part8903 : scan (.fork 48 deck) 1 6 4 f8903 4 12251 1631 = true := by decide +kernel
theorem part8904 : scan (.fork 48 deck) 1 6 4 f8904 4 13251 1632 = true := by decide +kernel
theorem part8905 : scan (.fork 48 deck) 1 6 4 f8905 4 14251 1633 = true := by decide +kernel
theorem part8906 : scan (.fork 48 deck) 1 6 4 f8906 4 15251 1634 = true := by decide +kernel
theorem part8908 : scan (.fork 48 deck) 1 6 4 f8908 4 17251 1636 = true := by decide +kernel
theorem part468 : scan (.fork 48 deck) 1 6 5 f468 3 1251 162 = true := by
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
    · exact part8901
  · apply takeCell
    · decide +kernel
    · exact part8902
  · apply takeCell
    · decide +kernel
    · exact part8903
  · apply takeCell
    · decide +kernel
    · exact part8904
  · apply takeCell
    · decide +kernel
    · exact part8905
  · apply takeCell
    · decide +kernel
    · exact part8906
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8908
  · decide +kernel
  · decide +kernel

theorem part469 : scan (.fork 48 deck) 1 6 5 f469 3 1351 163 = true := by decide +kernel
theorem part470 : scan (.fork 48 deck) 1 6 5 f470 3 1451 164 = true := by decide +kernel
theorem part24 : scan (.fork 48 deck) 1 6 6 f24 2 51 15 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part460
  · apply takeCell
    · decide +kernel
    · exact part461
  · apply takeCell
    · decide +kernel
    · exact part462
  · apply takeCell
    · decide +kernel
    · exact part463
  · apply takeCell
    · decide +kernel
    · exact part464
  · apply takeCell
    · decide +kernel
    · exact part465
  · apply takeCell
    · decide +kernel
    · exact part466
  · apply takeCell
    · decide +kernel
    · exact part467
  · apply takeCell
    · decide +kernel
    · exact part468
  · apply takeCell
    · decide +kernel
    · exact part469
  · apply takeCell
    · decide +kernel
    · exact part470
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part479 : scan (.fork 48 deck) 1 6 5 f479 3 461 164 = true := by decide +kernel
theorem part480 : scan (.fork 48 deck) 1 6 5 f480 3 561 165 = true := by decide +kernel
theorem part481 : scan (.fork 48 deck) 1 6 5 f481 3 661 166 = true := by decide +kernel
theorem part9159 : scan (.fork 48 deck) 1 6 4 f9159 4 1761 1671 = true := by decide +kernel
theorem part9160 : scan (.fork 48 deck) 1 6 4 f9160 4 2761 1672 = true := by decide +kernel
theorem part9162 : scan (.fork 48 deck) 1 6 4 f9162 4 4761 1674 = true := by decide +kernel
theorem part9164 : scan (.fork 48 deck) 1 6 4 f9164 4 6761 1676 = true := by decide +kernel
theorem part9165 : scan (.fork 48 deck) 1 6 4 f9165 4 7761 1677 = true := by decide +kernel
theorem part9166 : scan (.fork 48 deck) 1 6 4 f9166 4 8761 1678 = true := by decide +kernel
theorem part9167 : scan (.fork 48 deck) 1 6 4 f9167 4 9761 1679 = true := by decide +kernel
theorem part482 : scan (.fork 48 deck) 1 6 5 f482 3 761 167 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9159
  · apply takeCell
    · decide +kernel
    · exact part9160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9162
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9164
  · apply takeCell
    · decide +kernel
    · exact part9165
  · apply takeCell
    · decide +kernel
    · exact part9166
  · apply takeCell
    · decide +kernel
    · exact part9167
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9180 : scan (.fork 48 deck) 1 6 4 f9180 4 3861 1683 = true := by decide +kernel
theorem part9181 : scan (.fork 48 deck) 1 6 4 f9181 4 4861 1684 = true := by decide +kernel
theorem part9182 : scan (.fork 48 deck) 1 6 4 f9182 4 5861 1685 = true := by decide +kernel
theorem part9185 : scan (.fork 48 deck) 1 6 4 f9185 4 8861 1688 = true := by decide +kernel
theorem part9186 : scan (.fork 48 deck) 1 6 4 f9186 4 9861 1689 = true := by decide +kernel
theorem part9187 : scan (.fork 48 deck) 1 6 4 f9187 4 10861 1690 = true := by decide +kernel
theorem part9188 : scan (.fork 48 deck) 1 6 4 f9188 4 11861 1691 = true := by decide +kernel
theorem part9189 : scan (.fork 48 deck) 1 6 4 f9189 4 12861 1692 = true := by decide +kernel
theorem part483 : scan (.fork 48 deck) 1 6 5 f483 3 861 168 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9180
  · apply takeCell
    · decide +kernel
    · exact part9181
  · apply takeCell
    · decide +kernel
    · exact part9182
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9185
  · apply takeCell
    · decide +kernel
    · exact part9186
  · apply takeCell
    · decide +kernel
    · exact part9187
  · apply takeCell
    · decide +kernel
    · exact part9188
  · apply takeCell
    · decide +kernel
    · exact part9189
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9200 : scan (.fork 48 deck) 1 6 4 f9200 4 4961 1694 = true := by decide +kernel
theorem part9201 : scan (.fork 48 deck) 1 6 4 f9201 4 5961 1695 = true := by decide +kernel
theorem part9202 : scan (.fork 48 deck) 1 6 4 f9202 4 6961 1696 = true := by decide +kernel
theorem part9203 : scan (.fork 48 deck) 1 6 4 f9203 4 7961 1697 = true := by decide +kernel
theorem part9204 : scan (.fork 48 deck) 1 6 4 f9204 4 8961 1698 = true := by decide +kernel
theorem part9205 : scan (.fork 48 deck) 1 6 4 f9205 4 9961 1699 = true := by decide +kernel
theorem part9206 : scan (.fork 48 deck) 1 6 4 f9206 4 10961 1700 = true := by decide +kernel
theorem part9207 : scan (.fork 48 deck) 1 6 4 f9207 4 11961 1701 = true := by decide +kernel
theorem part9210 : scan (.fork 48 deck) 1 6 4 f9210 4 14961 1704 = true := by decide +kernel
theorem part484 : scan (.fork 48 deck) 1 6 5 f484 3 961 169 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9200
  · apply takeCell
    · decide +kernel
    · exact part9201
  · apply takeCell
    · decide +kernel
    · exact part9202
  · apply takeCell
    · decide +kernel
    · exact part9203
  · apply takeCell
    · decide +kernel
    · exact part9204
  · apply takeCell
    · decide +kernel
    · exact part9205
  · apply takeCell
    · decide +kernel
    · exact part9206
  · apply takeCell
    · decide +kernel
    · exact part9207
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9210
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part485 : scan (.fork 48 deck) 1 6 5 f485 3 1061 170 = true := by decide +kernel
theorem part9240 : scan (.fork 48 deck) 1 6 4 f9240 4 7161 1716 = true := by decide +kernel
theorem part9241 : scan (.fork 48 deck) 1 6 4 f9241 4 8161 1717 = true := by decide +kernel
theorem part9243 : scan (.fork 48 deck) 1 6 4 f9243 4 10161 1719 = true := by decide +kernel
theorem part9244 : scan (.fork 48 deck) 1 6 4 f9244 4 11161 1720 = true := by decide +kernel
theorem part9248 : scan (.fork 48 deck) 1 6 4 f9248 4 15161 1724 = true := by decide +kernel
theorem part9250 : scan (.fork 48 deck) 1 6 4 f9250 4 17161 1726 = true := by decide +kernel
theorem part486 : scan (.fork 48 deck) 1 6 5 f486 3 1161 171 = true := by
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
    · exact part9240
  · apply takeCell
    · decide +kernel
    · exact part9241
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9243
  · apply takeCell
    · decide +kernel
    · exact part9244
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9248
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9250
  · decide +kernel
  · decide +kernel

theorem part9263 : scan (.fork 48 deck) 1 6 4 f9263 4 11261 1730 = true := by decide +kernel
theorem part9264 : scan (.fork 48 deck) 1 6 4 f9264 4 12261 1731 = true := by decide +kernel
theorem part9265 : scan (.fork 48 deck) 1 6 4 f9265 4 13261 1732 = true := by decide +kernel
theorem part9266 : scan (.fork 48 deck) 1 6 4 f9266 4 14261 1733 = true := by decide +kernel
theorem part9267 : scan (.fork 48 deck) 1 6 4 f9267 4 15261 1734 = true := by decide +kernel
theorem part9269 : scan (.fork 48 deck) 1 6 4 f9269 4 17261 1736 = true := by decide +kernel
theorem part487 : scan (.fork 48 deck) 1 6 5 f487 3 1261 172 = true := by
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
    · exact part9263
  · apply takeCell
    · decide +kernel
    · exact part9264
  · apply takeCell
    · decide +kernel
    · exact part9265
  · apply takeCell
    · decide +kernel
    · exact part9266
  · apply takeCell
    · decide +kernel
    · exact part9267
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9269
  · decide +kernel
  · decide +kernel

theorem part488 : scan (.fork 48 deck) 1 6 5 f488 3 1361 173 = true := by decide +kernel
theorem part489 : scan (.fork 48 deck) 1 6 5 f489 3 1461 174 = true := by decide +kernel
theorem part490 : scan (.fork 48 deck) 1 6 5 f490 3 1561 175 = true := by decide +kernel
theorem part25 : scan (.fork 48 deck) 1 6 6 f25 2 61 16 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part479
  · apply takeCell
    · decide +kernel
    · exact part480
  · apply takeCell
    · decide +kernel
    · exact part481
  · apply takeCell
    · decide +kernel
    · exact part482
  · apply takeCell
    · decide +kernel
    · exact part483
  · apply takeCell
    · decide +kernel
    · exact part484
  · apply takeCell
    · decide +kernel
    · exact part485
  · apply takeCell
    · decide +kernel
    · exact part486
  · apply takeCell
    · decide +kernel
    · exact part487
  · apply takeCell
    · decide +kernel
    · exact part488
  · apply takeCell
    · decide +kernel
    · exact part489
  · apply takeCell
    · decide +kernel
    · exact part490
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part499 : scan (.fork 48 deck) 1 6 5 f499 3 571 175 = true := by decide +kernel
theorem part9500 : scan (.fork 48 deck) 1 6 4 f9500 4 671 1760 = true := by decide +kernel
theorem part9501 : scan (.fork 48 deck) 1 6 4 f9501 4 1671 1761 = true := by decide +kernel
theorem part9502 : scan (.fork 48 deck) 1 6 4 f9502 4 2671 1762 = true := by decide +kernel
theorem part9504 : scan (.fork 48 deck) 1 6 4 f9504 4 4671 1764 = true := by decide +kernel
theorem part9508 : scan (.fork 48 deck) 1 6 4 f9508 4 8671 1768 = true := by decide +kernel
theorem part9509 : scan (.fork 48 deck) 1 6 4 f9509 4 9671 1769 = true := by decide +kernel
theorem part9510 : scan (.fork 48 deck) 1 6 4 f9510 4 10671 1770 = true := by decide +kernel
theorem part500 : scan (.fork 48 deck) 1 6 5 f500 3 671 176 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part9500
  · apply takeCell
    · decide +kernel
    · exact part9501
  · apply takeCell
    · decide +kernel
    · exact part9502
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9504
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9508
  · apply takeCell
    · decide +kernel
    · exact part9509
  · apply takeCell
    · decide +kernel
    · exact part9510
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9520 : scan (.fork 48 deck) 1 6 4 f9520 4 1771 1771 = true := by decide +kernel
theorem part9521 : scan (.fork 48 deck) 1 6 4 f9521 4 2771 1772 = true := by decide +kernel
theorem part9522 : scan (.fork 48 deck) 1 6 4 f9522 4 3771 1773 = true := by decide +kernel
theorem part9523 : scan (.fork 48 deck) 1 6 4 f9523 4 4771 1774 = true := by decide +kernel
theorem part9524 : scan (.fork 48 deck) 1 6 4 f9524 4 5771 1775 = true := by decide +kernel
theorem part9525 : scan (.fork 48 deck) 1 6 4 f9525 4 6771 1776 = true := by decide +kernel
theorem part501 : scan (.fork 48 deck) 1 6 5 f501 3 771 177 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9520
  · apply takeCell
    · decide +kernel
    · exact part9521
  · apply takeCell
    · decide +kernel
    · exact part9522
  · apply takeCell
    · decide +kernel
    · exact part9523
  · apply takeCell
    · decide +kernel
    · exact part9524
  · apply takeCell
    · decide +kernel
    · exact part9525
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part502 : scan (.fork 48 deck) 1 6 5 f502 3 871 178 = true := by decide +kernel
theorem part503 : scan (.fork 48 deck) 1 6 5 f503 3 971 179 = true := by decide +kernel
theorem part504 : scan (.fork 48 deck) 1 6 5 f504 3 1071 180 = true := by decide +kernel
theorem part505 : scan (.fork 48 deck) 1 6 5 f505 3 1171 181 = true := by decide +kernel
theorem part506 : scan (.fork 48 deck) 1 6 5 f506 3 1271 182 = true := by decide +kernel
theorem part508 : scan (.fork 48 deck) 1 6 5 f508 3 1471 184 = true := by decide +kernel
theorem part26 : scan (.fork 48 deck) 1 6 6 f26 2 71 17 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part499
  · apply takeCell
    · decide +kernel
    · exact part500
  · apply takeCell
    · decide +kernel
    · exact part501
  · apply takeCell
    · decide +kernel
    · exact part502
  · apply takeCell
    · decide +kernel
    · exact part503
  · apply takeCell
    · decide +kernel
    · exact part504
  · apply takeCell
    · decide +kernel
    · exact part505
  · apply takeCell
    · decide +kernel
    · exact part506
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part508
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part521 : scan (.fork 48 deck) 1 6 5 f521 3 881 188 = true := by decide +kernel
theorem part522 : scan (.fork 48 deck) 1 6 5 f522 3 981 189 = true := by decide +kernel
theorem part523 : scan (.fork 48 deck) 1 6 5 f523 3 1081 190 = true := by decide +kernel
theorem part524 : scan (.fork 48 deck) 1 6 5 f524 3 1181 191 = true := by decide +kernel
theorem part525 : scan (.fork 48 deck) 1 6 5 f525 3 1281 192 = true := by decide +kernel
theorem part526 : scan (.fork 48 deck) 1 6 5 f526 3 1381 193 = true := by decide +kernel
theorem part527 : scan (.fork 48 deck) 1 6 5 f527 3 1481 194 = true := by decide +kernel
theorem part528 : scan (.fork 48 deck) 1 6 5 f528 3 1581 195 = true := by decide +kernel
theorem part529 : scan (.fork 48 deck) 1 6 5 f529 3 1681 196 = true := by decide +kernel
theorem part530 : scan (.fork 48 deck) 1 6 5 f530 3 1781 197 = true := by decide +kernel
theorem part27 : scan (.fork 48 deck) 1 6 6 f27 2 81 18 = true := by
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
    · exact part521
  · apply takeCell
    · decide +kernel
    · exact part522
  · apply takeCell
    · decide +kernel
    · exact part523
  · apply takeCell
    · decide +kernel
    · exact part524
  · apply takeCell
    · decide +kernel
    · exact part525
  · apply takeCell
    · decide +kernel
    · exact part526
  · apply takeCell
    · decide +kernel
    · exact part527
  · apply takeCell
    · decide +kernel
    · exact part528
  · apply takeCell
    · decide +kernel
    · exact part529
  · apply takeCell
    · decide +kernel
    · exact part530
  · decide +kernel

theorem part541 : scan (.fork 48 deck) 1 6 5 f541 3 991 199 = true := by decide +kernel
theorem part542 : scan (.fork 48 deck) 1 6 5 f542 3 1091 200 = true := by decide +kernel
theorem part543 : scan (.fork 48 deck) 1 6 5 f543 3 1191 201 = true := by decide +kernel
theorem part544 : scan (.fork 48 deck) 1 6 5 f544 3 1291 202 = true := by decide +kernel
theorem part545 : scan (.fork 48 deck) 1 6 5 f545 3 1391 203 = true := by decide +kernel
theorem part546 : scan (.fork 48 deck) 1 6 5 f546 3 1491 204 = true := by decide +kernel
theorem part547 : scan (.fork 48 deck) 1 6 5 f547 3 1591 205 = true := by decide +kernel
theorem part548 : scan (.fork 48 deck) 1 6 5 f548 3 1691 206 = true := by decide +kernel
theorem part549 : scan (.fork 48 deck) 1 6 5 f549 3 1791 207 = true := by decide +kernel
theorem part28 : scan (.fork 48 deck) 1 6 6 f28 2 91 19 = true := by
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
    · exact part541
  · apply takeCell
    · decide +kernel
    · exact part542
  · apply takeCell
    · decide +kernel
    · exact part543
  · apply takeCell
    · decide +kernel
    · exact part544
  · apply takeCell
    · decide +kernel
    · exact part545
  · apply takeCell
    · decide +kernel
    · exact part546
  · apply takeCell
    · decide +kernel
    · exact part547
  · apply takeCell
    · decide +kernel
    · exact part548
  · apply takeCell
    · decide +kernel
    · exact part549
  · decide +kernel

theorem part560 : scan (.fork 48 deck) 1 6 5 f560 3 1001 209 = true := by decide +kernel
theorem part561 : scan (.fork 48 deck) 1 6 5 f561 3 1101 210 = true := by decide +kernel
theorem part562 : scan (.fork 48 deck) 1 6 5 f562 3 1201 211 = true := by decide +kernel
theorem part563 : scan (.fork 48 deck) 1 6 5 f563 3 1301 212 = true := by decide +kernel
theorem part564 : scan (.fork 48 deck) 1 6 5 f564 3 1401 213 = true := by decide +kernel
theorem part565 : scan (.fork 48 deck) 1 6 5 f565 3 1501 214 = true := by decide +kernel
theorem part566 : scan (.fork 48 deck) 1 6 5 f566 3 1601 215 = true := by decide +kernel
theorem part567 : scan (.fork 48 deck) 1 6 5 f567 3 1701 216 = true := by decide +kernel
theorem part568 : scan (.fork 48 deck) 1 6 5 f568 3 1801 217 = true := by decide +kernel
theorem part569 : scan (.fork 48 deck) 1 6 5 f569 3 1901 218 = true := by decide +kernel
theorem part29 : scan (.fork 48 deck) 1 6 6 f29 2 101 20 = true := by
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
    · exact part560
  · apply takeCell
    · decide +kernel
    · exact part561
  · apply takeCell
    · decide +kernel
    · exact part562
  · apply takeCell
    · decide +kernel
    · exact part563
  · apply takeCell
    · decide +kernel
    · exact part564
  · apply takeCell
    · decide +kernel
    · exact part565
  · apply takeCell
    · decide +kernel
    · exact part566
  · apply takeCell
    · decide +kernel
    · exact part567
  · apply takeCell
    · decide +kernel
    · exact part568
  · apply takeCell
    · decide +kernel
    · exact part569

theorem part1 : scan (.fork 48 deck) 1 6 7 f1 1 1 1 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part19
  · apply takeCell
    · decide +kernel
    · exact part20
  · apply takeCell
    · decide +kernel
    · exact part21
  · apply takeCell
    · decide +kernel
    · exact part22
  · apply takeCell
    · decide +kernel
    · exact part23
  · apply takeCell
    · decide +kernel
    · exact part24
  · apply takeCell
    · decide +kernel
    · exact part25
  · apply takeCell
    · decide +kernel
    · exact part26
  · apply takeCell
    · decide +kernel
    · exact part27
  · apply takeCell
    · decide +kernel
    · exact part28
  · apply takeCell
    · decide +kernel
    · exact part29
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part741 : scan (.fork 48 deck) 1 6 5 f741 3 12 210 = true := by decide +kernel
theorem part742 : scan (.fork 48 deck) 1 6 5 f742 3 112 211 = true := by decide +kernel
theorem part14250 : scan (.fork 48 deck) 1 6 4 f14250 4 912 2190 = true := by decide +kernel
theorem part14251 : scan (.fork 48 deck) 1 6 4 f14251 4 1912 2191 = true := by decide +kernel
theorem part14255 : scan (.fork 48 deck) 1 6 4 f14255 4 5912 2195 = true := by decide +kernel
theorem part14261 : scan (.fork 48 deck) 1 6 4 f14261 4 11912 2201 = true := by decide +kernel
theorem part14262 : scan (.fork 48 deck) 1 6 4 f14262 4 12912 2202 = true := by decide +kernel
theorem part14263 : scan (.fork 48 deck) 1 6 4 f14263 4 13912 2203 = true := by decide +kernel
theorem part14267 : scan (.fork 48 deck) 1 6 4 f14267 4 17912 2207 = true := by decide +kernel
theorem part750 : scan (.fork 48 deck) 1 6 5 f750 3 912 219 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part14250
  · apply takeCell
    · decide +kernel
    · exact part14251
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14255
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14261
  · apply takeCell
    · decide +kernel
    · exact part14262
  · apply takeCell
    · decide +kernel
    · exact part14263
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14267
  · decide +kernel

theorem part751 : scan (.fork 48 deck) 1 6 5 f751 3 1012 220 = true := by decide +kernel
theorem part752 : scan (.fork 48 deck) 1 6 5 f752 3 1112 221 = true := by decide +kernel
theorem part753 : scan (.fork 48 deck) 1 6 5 f753 3 1212 222 = true := by decide +kernel
theorem part754 : scan (.fork 48 deck) 1 6 5 f754 3 1312 223 = true := by decide +kernel
theorem part755 : scan (.fork 48 deck) 1 6 5 f755 3 1412 224 = true := by decide +kernel
theorem part756 : scan (.fork 48 deck) 1 6 5 f756 3 1512 225 = true := by decide +kernel
theorem part757 : scan (.fork 48 deck) 1 6 5 f757 3 1612 226 = true := by decide +kernel
theorem part758 : scan (.fork 48 deck) 1 6 5 f758 3 1712 227 = true := by decide +kernel
theorem part759 : scan (.fork 48 deck) 1 6 5 f759 3 1812 228 = true := by decide +kernel
theorem part39 : scan (.fork 48 deck) 1 6 6 f39 2 12 21 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part741
  · apply takeCell
    · decide +kernel
    · exact part742
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part750
  · apply takeCell
    · decide +kernel
    · exact part751
  · apply takeCell
    · decide +kernel
    · exact part752
  · apply takeCell
    · decide +kernel
    · exact part753
  · apply takeCell
    · decide +kernel
    · exact part754
  · apply takeCell
    · decide +kernel
    · exact part755
  · apply takeCell
    · decide +kernel
    · exact part756
  · apply takeCell
    · decide +kernel
    · exact part757
  · apply takeCell
    · decide +kernel
    · exact part758
  · apply takeCell
    · decide +kernel
    · exact part759

theorem part14440 : scan (.fork 48 deck) 1 6 4 f14440 4 22 2200 = true := by decide +kernel
theorem part14441 : scan (.fork 48 deck) 1 6 4 f14441 4 1022 2201 = true := by decide +kernel
theorem part14442 : scan (.fork 48 deck) 1 6 4 f14442 4 2022 2202 = true := by decide +kernel
theorem part14454 : scan (.fork 48 deck) 1 6 4 f14454 4 14022 2214 = true := by decide +kernel
theorem part760 : scan (.fork 48 deck) 1 6 5 f760 3 22 220 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part14440
  · apply takeCell
    · decide +kernel
    · exact part14441
  · apply takeCell
    · decide +kernel
    · exact part14442
  · decide +kernel
  · decide +kernel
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
    · exact part14454
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part761 : scan (.fork 48 deck) 1 6 5 f761 3 122 221 = true := by decide +kernel
theorem part14480 : scan (.fork 48 deck) 1 6 4 f14480 4 2222 2222 = true := by decide +kernel
theorem part14482 : scan (.fork 48 deck) 1 6 4 f14482 4 4222 2224 = true := by decide +kernel
theorem part14484 : scan (.fork 48 deck) 1 6 4 f14484 4 6222 2226 = true := by decide +kernel
theorem part14485 : scan (.fork 48 deck) 1 6 4 f14485 4 7222 2227 = true := by decide +kernel
theorem part14487 : scan (.fork 48 deck) 1 6 4 f14487 4 9222 2229 = true := by decide +kernel
theorem part14488 : scan (.fork 48 deck) 1 6 4 f14488 4 10222 2230 = true := by decide +kernel
theorem part762 : scan (.fork 48 deck) 1 6 5 f762 3 222 222 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14480
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14482
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14484
  · apply takeCell
    · decide +kernel
    · exact part14485
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14487
  · apply takeCell
    · decide +kernel
    · exact part14488
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part763 : scan (.fork 48 deck) 1 6 5 f763 3 322 223 = true := by decide +kernel
theorem part14520 : scan (.fork 48 deck) 1 6 4 f14520 4 4422 2244 = true := by decide +kernel
theorem part14522 : scan (.fork 48 deck) 1 6 4 f14522 4 6422 2246 = true := by decide +kernel
theorem part14523 : scan (.fork 48 deck) 1 6 4 f14523 4 7422 2247 = true := by decide +kernel
theorem part14524 : scan (.fork 48 deck) 1 6 4 f14524 4 8422 2248 = true := by decide +kernel
theorem part14525 : scan (.fork 48 deck) 1 6 4 f14525 4 9422 2249 = true := by decide +kernel
theorem part14526 : scan (.fork 48 deck) 1 6 4 f14526 4 10422 2250 = true := by decide +kernel
theorem part14528 : scan (.fork 48 deck) 1 6 4 f14528 4 12422 2252 = true := by decide +kernel
theorem part14529 : scan (.fork 48 deck) 1 6 4 f14529 4 13422 2253 = true := by decide +kernel
theorem part14530 : scan (.fork 48 deck) 1 6 4 f14530 4 14422 2254 = true := by decide +kernel
theorem part764 : scan (.fork 48 deck) 1 6 5 f764 3 422 224 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14522
  · apply takeCell
    · decide +kernel
    · exact part14523
  · apply takeCell
    · decide +kernel
    · exact part14524
  · apply takeCell
    · decide +kernel
    · exact part14525
  · apply takeCell
    · decide +kernel
    · exact part14526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14528
  · apply takeCell
    · decide +kernel
    · exact part14529
  · apply takeCell
    · decide +kernel
    · exact part14530
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part765 : scan (.fork 48 deck) 1 6 5 f765 3 522 225 = true := by decide +kernel
theorem part766 : scan (.fork 48 deck) 1 6 5 f766 3 622 226 = true := by decide +kernel
theorem part767 : scan (.fork 48 deck) 1 6 5 f767 3 722 227 = true := by decide +kernel
theorem part768 : scan (.fork 48 deck) 1 6 5 f768 3 822 228 = true := by decide +kernel
theorem part769 : scan (.fork 48 deck) 1 6 5 f769 3 922 229 = true := by decide +kernel
theorem part770 : scan (.fork 48 deck) 1 6 5 f770 3 1022 230 = true := by decide +kernel
theorem part771 : scan (.fork 48 deck) 1 6 5 f771 3 1122 231 = true := by decide +kernel
theorem part773 : scan (.fork 48 deck) 1 6 5 f773 3 1322 233 = true := by decide +kernel
theorem part774 : scan (.fork 48 deck) 1 6 5 f774 3 1422 234 = true := by decide +kernel
theorem part777 : scan (.fork 48 deck) 1 6 5 f777 3 1722 237 = true := by decide +kernel
theorem part40 : scan (.fork 48 deck) 1 6 6 f40 2 22 22 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part760
  · apply takeCell
    · decide +kernel
    · exact part761
  · apply takeCell
    · decide +kernel
    · exact part762
  · apply takeCell
    · decide +kernel
    · exact part763
  · apply takeCell
    · decide +kernel
    · exact part764
  · apply takeCell
    · decide +kernel
    · exact part765
  · apply takeCell
    · decide +kernel
    · exact part766
  · apply takeCell
    · decide +kernel
    · exact part767
  · apply takeCell
    · decide +kernel
    · exact part768
  · apply takeCell
    · decide +kernel
    · exact part769
  · apply takeCell
    · decide +kernel
    · exact part770
  · apply takeCell
    · decide +kernel
    · exact part771
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part773
  · apply takeCell
    · decide +kernel
    · exact part774
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part777
  · decide +kernel

theorem part41 : scan (.fork 48 deck) 1 6 6 f41 2 32 23 = true := by decide +kernel
theorem part800 : scan (.fork 48 deck) 1 6 5 f800 3 242 242 = true := by decide +kernel
theorem part802 : scan (.fork 48 deck) 1 6 5 f802 3 442 244 = true := by decide +kernel
theorem part803 : scan (.fork 48 deck) 1 6 5 f803 3 542 245 = true := by decide +kernel
theorem part804 : scan (.fork 48 deck) 1 6 5 f804 3 642 246 = true := by decide +kernel
theorem part805 : scan (.fork 48 deck) 1 6 5 f805 3 742 247 = true := by decide +kernel
theorem part806 : scan (.fork 48 deck) 1 6 5 f806 3 842 248 = true := by decide +kernel
theorem part807 : scan (.fork 48 deck) 1 6 5 f807 3 942 249 = true := by decide +kernel
theorem part808 : scan (.fork 48 deck) 1 6 5 f808 3 1042 250 = true := by decide +kernel
theorem part809 : scan (.fork 48 deck) 1 6 5 f809 3 1142 251 = true := by decide +kernel
theorem part810 : scan (.fork 48 deck) 1 6 5 f810 3 1242 252 = true := by decide +kernel
theorem part812 : scan (.fork 48 deck) 1 6 5 f812 3 1442 254 = true := by decide +kernel
theorem part813 : scan (.fork 48 deck) 1 6 5 f813 3 1542 255 = true := by decide +kernel
theorem part814 : scan (.fork 48 deck) 1 6 5 f814 3 1642 256 = true := by decide +kernel
theorem part815 : scan (.fork 48 deck) 1 6 5 f815 3 1742 257 = true := by decide +kernel
theorem part816 : scan (.fork 48 deck) 1 6 5 f816 3 1842 258 = true := by decide +kernel
theorem part42 : scan (.fork 48 deck) 1 6 6 f42 2 42 24 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part802
  · apply takeCell
    · decide +kernel
    · exact part803
  · apply takeCell
    · decide +kernel
    · exact part804
  · apply takeCell
    · decide +kernel
    · exact part805
  · apply takeCell
    · decide +kernel
    · exact part806
  · apply takeCell
    · decide +kernel
    · exact part807
  · apply takeCell
    · decide +kernel
    · exact part808
  · apply takeCell
    · decide +kernel
    · exact part809
  · apply takeCell
    · decide +kernel
    · exact part810
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part812
  · apply takeCell
    · decide +kernel
    · exact part813
  · apply takeCell
    · decide +kernel
    · exact part814
  · apply takeCell
    · decide +kernel
    · exact part815
  · apply takeCell
    · decide +kernel
    · exact part816

theorem part818 : scan (.fork 48 deck) 1 6 5 f818 3 152 251 = true := by decide +kernel
theorem part819 : scan (.fork 48 deck) 1 6 5 f819 3 252 252 = true := by decide +kernel
theorem part821 : scan (.fork 48 deck) 1 6 5 f821 3 452 254 = true := by decide +kernel
theorem part826 : scan (.fork 48 deck) 1 6 5 f826 3 952 259 = true := by decide +kernel
theorem part43 : scan (.fork 48 deck) 1 6 6 f43 2 52 25 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part818
  · apply takeCell
    · decide +kernel
    · exact part819
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part821
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part826
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part839 : scan (.fork 48 deck) 1 6 5 f839 3 362 263 = true := by decide +kernel
theorem part15960 : scan (.fork 48 deck) 1 6 4 f15960 4 462 2640 = true := by decide +kernel
theorem part15962 : scan (.fork 48 deck) 1 6 4 f15962 4 2462 2642 = true := by decide +kernel
theorem part15964 : scan (.fork 48 deck) 1 6 4 f15964 4 4462 2644 = true := by decide +kernel
theorem part15966 : scan (.fork 48 deck) 1 6 4 f15966 4 6462 2646 = true := by decide +kernel
theorem part15968 : scan (.fork 48 deck) 1 6 4 f15968 4 8462 2648 = true := by decide +kernel
theorem part15976 : scan (.fork 48 deck) 1 6 4 f15976 4 16462 2656 = true := by decide +kernel
theorem part15977 : scan (.fork 48 deck) 1 6 4 f15977 4 17462 2657 = true := by decide +kernel
theorem part840 : scan (.fork 48 deck) 1 6 5 f840 3 462 264 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part15960
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15962
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15964
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15968
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15976
  · apply takeCell
    · decide +kernel
    · exact part15977
  · decide +kernel

theorem part15999 : scan (.fork 48 deck) 1 6 4 f15999 4 1662 2661 = true := by decide +kernel
theorem part16000 : scan (.fork 48 deck) 1 6 4 f16000 4 2662 2662 = true := by decide +kernel
theorem part16002 : scan (.fork 48 deck) 1 6 4 f16002 4 4662 2664 = true := by decide +kernel
theorem part16003 : scan (.fork 48 deck) 1 6 4 f16003 4 5662 2665 = true := by decide +kernel
theorem part16004 : scan (.fork 48 deck) 1 6 4 f16004 4 6662 2666 = true := by decide +kernel
theorem part16015 : scan (.fork 48 deck) 1 6 4 f16015 4 17662 2677 = true := by decide +kernel
theorem part16016 : scan (.fork 48 deck) 1 6 4 f16016 4 18662 2678 = true := by decide +kernel
theorem part842 : scan (.fork 48 deck) 1 6 5 f842 3 662 266 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15999
  · apply takeCell
    · decide +kernel
    · exact part16000
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16002
  · apply takeCell
    · decide +kernel
    · exact part16003
  · apply takeCell
    · decide +kernel
    · exact part16004
  · decide +kernel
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
    · exact part16015
  · apply takeCell
    · decide +kernel
    · exact part16016

theorem part843 : scan (.fork 48 deck) 1 6 5 f843 3 762 267 = true := by decide +kernel
theorem part844 : scan (.fork 48 deck) 1 6 5 f844 3 862 268 = true := by decide +kernel
theorem part845 : scan (.fork 48 deck) 1 6 5 f845 3 962 269 = true := by decide +kernel
theorem part16080 : scan (.fork 48 deck) 1 6 4 f16080 4 7062 2706 = true := by decide +kernel
theorem part16084 : scan (.fork 48 deck) 1 6 4 f16084 4 11062 2710 = true := by decide +kernel
theorem part16086 : scan (.fork 48 deck) 1 6 4 f16086 4 13062 2712 = true := by decide +kernel
theorem part16088 : scan (.fork 48 deck) 1 6 4 f16088 4 15062 2714 = true := by decide +kernel
theorem part846 : scan (.fork 48 deck) 1 6 5 f846 3 1062 270 = true := by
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
    · exact part16080
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16084
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16086
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16088
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part847 : scan (.fork 48 deck) 1 6 5 f847 3 1162 271 = true := by decide +kernel
theorem part848 : scan (.fork 48 deck) 1 6 5 f848 3 1262 272 = true := by decide +kernel
theorem part849 : scan (.fork 48 deck) 1 6 5 f849 3 1362 273 = true := by decide +kernel
theorem part16160 : scan (.fork 48 deck) 1 6 4 f16160 4 11462 2750 = true := by decide +kernel
theorem part16162 : scan (.fork 48 deck) 1 6 4 f16162 4 13462 2752 = true := by decide +kernel
theorem part16164 : scan (.fork 48 deck) 1 6 4 f16164 4 15462 2754 = true := by decide +kernel
theorem part16166 : scan (.fork 48 deck) 1 6 4 f16166 4 17462 2756 = true := by decide +kernel
theorem part16167 : scan (.fork 48 deck) 1 6 4 f16167 4 18462 2757 = true := by decide +kernel
theorem part16168 : scan (.fork 48 deck) 1 6 4 f16168 4 19462 2758 = true := by decide +kernel
theorem part850 : scan (.fork 48 deck) 1 6 5 f850 3 1462 274 = true := by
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
    · exact part16160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16162
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16164
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16166
  · apply takeCell
    · decide +kernel
    · exact part16167
  · apply takeCell
    · decide +kernel
    · exact part16168

theorem part851 : scan (.fork 48 deck) 1 6 5 f851 3 1562 275 = true := by decide +kernel
theorem part852 : scan (.fork 48 deck) 1 6 5 f852 3 1662 276 = true := by decide +kernel
theorem part853 : scan (.fork 48 deck) 1 6 5 f853 3 1762 277 = true := by decide +kernel
theorem part854 : scan (.fork 48 deck) 1 6 5 f854 3 1862 278 = true := by decide +kernel
theorem part44 : scan (.fork 48 deck) 1 6 6 f44 2 62 26 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part839
  · apply takeCell
    · decide +kernel
    · exact part840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part842
  · apply takeCell
    · decide +kernel
    · exact part843
  · apply takeCell
    · decide +kernel
    · exact part844
  · apply takeCell
    · decide +kernel
    · exact part845
  · apply takeCell
    · decide +kernel
    · exact part846
  · apply takeCell
    · decide +kernel
    · exact part847
  · apply takeCell
    · decide +kernel
    · exact part848
  · apply takeCell
    · decide +kernel
    · exact part849
  · apply takeCell
    · decide +kernel
    · exact part850
  · apply takeCell
    · decide +kernel
    · exact part851
  · apply takeCell
    · decide +kernel
    · exact part852
  · apply takeCell
    · decide +kernel
    · exact part853
  · apply takeCell
    · decide +kernel
    · exact part854

theorem part855 : scan (.fork 48 deck) 1 6 5 f855 3 72 270 = true := by decide +kernel
theorem part856 : scan (.fork 48 deck) 1 6 5 f856 3 172 271 = true := by decide +kernel
theorem part858 : scan (.fork 48 deck) 1 6 5 f858 3 372 273 = true := by decide +kernel
theorem part859 : scan (.fork 48 deck) 1 6 5 f859 3 472 274 = true := by decide +kernel
theorem part864 : scan (.fork 48 deck) 1 6 5 f864 3 972 279 = true := by decide +kernel
theorem part45 : scan (.fork 48 deck) 1 6 6 f45 2 72 27 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part855
  · apply takeCell
    · decide +kernel
    · exact part856
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part858
  · apply takeCell
    · decide +kernel
    · exact part859
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part864
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part879 : scan (.fork 48 deck) 1 6 5 f879 3 582 285 = true := by decide +kernel
theorem part880 : scan (.fork 48 deck) 1 6 5 f880 3 682 286 = true := by decide +kernel
theorem part881 : scan (.fork 48 deck) 1 6 5 f881 3 782 287 = true := by decide +kernel
theorem part16760 : scan (.fork 48 deck) 1 6 4 f16760 4 2882 2882 = true := by decide +kernel
theorem part16762 : scan (.fork 48 deck) 1 6 4 f16762 4 4882 2884 = true := by decide +kernel
theorem part16764 : scan (.fork 48 deck) 1 6 4 f16764 4 6882 2886 = true := by decide +kernel
theorem part16765 : scan (.fork 48 deck) 1 6 4 f16765 4 7882 2887 = true := by decide +kernel
theorem part16766 : scan (.fork 48 deck) 1 6 4 f16766 4 8882 2888 = true := by decide +kernel
theorem part16770 : scan (.fork 48 deck) 1 6 4 f16770 4 12882 2892 = true := by decide +kernel
theorem part16771 : scan (.fork 48 deck) 1 6 4 f16771 4 13882 2893 = true := by decide +kernel
theorem part882 : scan (.fork 48 deck) 1 6 5 f882 3 882 288 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16760
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16762
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16764
  · apply takeCell
    · decide +kernel
    · exact part16765
  · apply takeCell
    · decide +kernel
    · exact part16766
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16770
  · apply takeCell
    · decide +kernel
    · exact part16771
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part883 : scan (.fork 48 deck) 1 6 5 f883 3 982 289 = true := by decide +kernel
theorem part884 : scan (.fork 48 deck) 1 6 5 f884 3 1082 290 = true := by decide +kernel
theorem part885 : scan (.fork 48 deck) 1 6 5 f885 3 1182 291 = true := by decide +kernel
theorem part16842 : scan (.fork 48 deck) 1 6 4 f16842 4 9282 2928 = true := by decide +kernel
theorem part16844 : scan (.fork 48 deck) 1 6 4 f16844 4 11282 2930 = true := by decide +kernel
theorem part16846 : scan (.fork 48 deck) 1 6 4 f16846 4 13282 2932 = true := by decide +kernel
theorem part16848 : scan (.fork 48 deck) 1 6 4 f16848 4 15282 2934 = true := by decide +kernel
theorem part16850 : scan (.fork 48 deck) 1 6 4 f16850 4 17282 2936 = true := by decide +kernel
theorem part16852 : scan (.fork 48 deck) 1 6 4 f16852 4 19282 2938 = true := by decide +kernel
theorem part886 : scan (.fork 48 deck) 1 6 5 f886 3 1282 292 = true := by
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
    · exact part16842
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16844
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16848
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16850
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16852

theorem part16854 : scan (.fork 48 deck) 1 6 4 f16854 4 2382 2931 = true := by decide +kernel
theorem part16858 : scan (.fork 48 deck) 1 6 4 f16858 4 6382 2935 = true := by decide +kernel
theorem part16859 : scan (.fork 48 deck) 1 6 4 f16859 4 7382 2936 = true := by decide +kernel
theorem part16860 : scan (.fork 48 deck) 1 6 4 f16860 4 8382 2937 = true := by decide +kernel
theorem part16861 : scan (.fork 48 deck) 1 6 4 f16861 4 9382 2938 = true := by decide +kernel
theorem part16862 : scan (.fork 48 deck) 1 6 4 f16862 4 10382 2939 = true := by decide +kernel
theorem part16868 : scan (.fork 48 deck) 1 6 4 f16868 4 16382 2945 = true := by decide +kernel
theorem part16869 : scan (.fork 48 deck) 1 6 4 f16869 4 17382 2946 = true := by decide +kernel
theorem part887 : scan (.fork 48 deck) 1 6 5 f887 3 1382 293 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16854
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16858
  · apply takeCell
    · decide +kernel
    · exact part16859
  · apply takeCell
    · decide +kernel
    · exact part16860
  · apply takeCell
    · decide +kernel
    · exact part16861
  · apply takeCell
    · decide +kernel
    · exact part16862
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16868
  · apply takeCell
    · decide +kernel
    · exact part16869
  · decide +kernel
  · decide +kernel

theorem part16880 : scan (.fork 48 deck) 1 6 4 f16880 4 9482 2948 = true := by decide +kernel
theorem part16882 : scan (.fork 48 deck) 1 6 4 f16882 4 11482 2950 = true := by decide +kernel
theorem part16884 : scan (.fork 48 deck) 1 6 4 f16884 4 13482 2952 = true := by decide +kernel
theorem part16885 : scan (.fork 48 deck) 1 6 4 f16885 4 14482 2953 = true := by decide +kernel
theorem part16886 : scan (.fork 48 deck) 1 6 4 f16886 4 15482 2954 = true := by decide +kernel
theorem part16887 : scan (.fork 48 deck) 1 6 4 f16887 4 16482 2955 = true := by decide +kernel
theorem part16888 : scan (.fork 48 deck) 1 6 4 f16888 4 17482 2956 = true := by decide +kernel
theorem part16890 : scan (.fork 48 deck) 1 6 4 f16890 4 19482 2958 = true := by decide +kernel
theorem part888 : scan (.fork 48 deck) 1 6 5 f888 3 1482 294 = true := by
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
    · exact part16880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16884
  · apply takeCell
    · decide +kernel
    · exact part16885
  · apply takeCell
    · decide +kernel
    · exact part16886
  · apply takeCell
    · decide +kernel
    · exact part16887
  · apply takeCell
    · decide +kernel
    · exact part16888
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16890

theorem part889 : scan (.fork 48 deck) 1 6 5 f889 3 1582 295 = true := by decide +kernel
theorem part890 : scan (.fork 48 deck) 1 6 5 f890 3 1682 296 = true := by decide +kernel
theorem part891 : scan (.fork 48 deck) 1 6 5 f891 3 1782 297 = true := by decide +kernel
theorem part892 : scan (.fork 48 deck) 1 6 5 f892 3 1882 298 = true := by decide +kernel
theorem part46 : scan (.fork 48 deck) 1 6 6 f46 2 82 28 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part879
  · apply takeCell
    · decide +kernel
    · exact part880
  · apply takeCell
    · decide +kernel
    · exact part881
  · apply takeCell
    · decide +kernel
    · exact part882
  · apply takeCell
    · decide +kernel
    · exact part883
  · apply takeCell
    · decide +kernel
    · exact part884
  · apply takeCell
    · decide +kernel
    · exact part885
  · apply takeCell
    · decide +kernel
    · exact part886
  · apply takeCell
    · decide +kernel
    · exact part887
  · apply takeCell
    · decide +kernel
    · exact part888
  · apply takeCell
    · decide +kernel
    · exact part889
  · apply takeCell
    · decide +kernel
    · exact part890
  · apply takeCell
    · decide +kernel
    · exact part891
  · apply takeCell
    · decide +kernel
    · exact part892

theorem part893 : scan (.fork 48 deck) 1 6 5 f893 3 92 290 = true := by decide +kernel
theorem part894 : scan (.fork 48 deck) 1 6 5 f894 3 192 291 = true := by decide +kernel
theorem part895 : scan (.fork 48 deck) 1 6 5 f895 3 292 292 = true := by decide +kernel
theorem part896 : scan (.fork 48 deck) 1 6 5 f896 3 392 293 = true := by decide +kernel
theorem part898 : scan (.fork 48 deck) 1 6 5 f898 3 592 295 = true := by decide +kernel
theorem part899 : scan (.fork 48 deck) 1 6 5 f899 3 692 296 = true := by decide +kernel
theorem part901 : scan (.fork 48 deck) 1 6 5 f901 3 892 298 = true := by decide +kernel
theorem part902 : scan (.fork 48 deck) 1 6 5 f902 3 992 299 = true := by decide +kernel
theorem part907 : scan (.fork 48 deck) 1 6 5 f907 3 1492 304 = true := by decide +kernel
theorem part908 : scan (.fork 48 deck) 1 6 5 f908 3 1592 305 = true := by decide +kernel
theorem part47 : scan (.fork 48 deck) 1 6 6 f47 2 92 29 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part893
  · apply takeCell
    · decide +kernel
    · exact part894
  · apply takeCell
    · decide +kernel
    · exact part895
  · apply takeCell
    · decide +kernel
    · exact part896
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part898
  · apply takeCell
    · decide +kernel
    · exact part899
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part901
  · apply takeCell
    · decide +kernel
    · exact part902
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part907
  · apply takeCell
    · decide +kernel
    · exact part908
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part920 : scan (.fork 48 deck) 1 6 5 f920 3 902 308 = true := by decide +kernel
theorem part921 : scan (.fork 48 deck) 1 6 5 f921 3 1002 309 = true := by decide +kernel
theorem part17520 : scan (.fork 48 deck) 1 6 4 f17520 4 3102 3102 = true := by decide +kernel
theorem part17522 : scan (.fork 48 deck) 1 6 4 f17522 4 5102 3104 = true := by decide +kernel
theorem part17526 : scan (.fork 48 deck) 1 6 4 f17526 4 9102 3108 = true := by decide +kernel
theorem part17528 : scan (.fork 48 deck) 1 6 4 f17528 4 11102 3110 = true := by decide +kernel
theorem part17530 : scan (.fork 48 deck) 1 6 4 f17530 4 13102 3112 = true := by decide +kernel
theorem part17532 : scan (.fork 48 deck) 1 6 4 f17532 4 15102 3114 = true := by decide +kernel
theorem part17533 : scan (.fork 48 deck) 1 6 4 f17533 4 16102 3115 = true := by decide +kernel
theorem part17535 : scan (.fork 48 deck) 1 6 4 f17535 4 18102 3117 = true := by decide +kernel
theorem part922 : scan (.fork 48 deck) 1 6 5 f922 3 1102 310 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17522
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17528
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17530
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17532
  · apply takeCell
    · decide +kernel
    · exact part17533
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17535
  · decide +kernel

theorem part923 : scan (.fork 48 deck) 1 6 5 f923 3 1202 311 = true := by decide +kernel
theorem part17560 : scan (.fork 48 deck) 1 6 4 f17560 4 5302 3124 = true := by decide +kernel
theorem part17562 : scan (.fork 48 deck) 1 6 4 f17562 4 7302 3126 = true := by decide +kernel
theorem part17564 : scan (.fork 48 deck) 1 6 4 f17564 4 9302 3128 = true := by decide +kernel
theorem part17565 : scan (.fork 48 deck) 1 6 4 f17565 4 10302 3129 = true := by decide +kernel
theorem part17566 : scan (.fork 48 deck) 1 6 4 f17566 4 11302 3130 = true := by decide +kernel
theorem part17567 : scan (.fork 48 deck) 1 6 4 f17567 4 12302 3131 = true := by decide +kernel
theorem part17568 : scan (.fork 48 deck) 1 6 4 f17568 4 13302 3132 = true := by decide +kernel
theorem part924 : scan (.fork 48 deck) 1 6 5 f924 3 1302 312 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17564
  · apply takeCell
    · decide +kernel
    · exact part17565
  · apply takeCell
    · decide +kernel
    · exact part17566
  · apply takeCell
    · decide +kernel
    · exact part17567
  · apply takeCell
    · decide +kernel
    · exact part17568
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part925 : scan (.fork 48 deck) 1 6 5 f925 3 1402 313 = true := by decide +kernel
theorem part17600 : scan (.fork 48 deck) 1 6 4 f17600 4 7502 3146 = true := by decide +kernel
theorem part17604 : scan (.fork 48 deck) 1 6 4 f17604 4 11502 3150 = true := by decide +kernel
theorem part17606 : scan (.fork 48 deck) 1 6 4 f17606 4 13502 3152 = true := by decide +kernel
theorem part17608 : scan (.fork 48 deck) 1 6 4 f17608 4 15502 3154 = true := by decide +kernel
theorem part17610 : scan (.fork 48 deck) 1 6 4 f17610 4 17502 3156 = true := by decide +kernel
theorem part926 : scan (.fork 48 deck) 1 6 5 f926 3 1502 314 = true := by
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
    · exact part17600
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17604
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17606
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17608
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17610
  · decide +kernel
  · decide +kernel

theorem part927 : scan (.fork 48 deck) 1 6 5 f927 3 1602 315 = true := by decide +kernel
theorem part928 : scan (.fork 48 deck) 1 6 5 f928 3 1702 316 = true := by decide +kernel
theorem part929 : scan (.fork 48 deck) 1 6 5 f929 3 1802 317 = true := by decide +kernel
theorem part930 : scan (.fork 48 deck) 1 6 5 f930 3 1902 318 = true := by decide +kernel
theorem part48 : scan (.fork 48 deck) 1 6 6 f48 2 102 30 = true := by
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
    · exact part920
  · apply takeCell
    · decide +kernel
    · exact part921
  · apply takeCell
    · decide +kernel
    · exact part922
  · apply takeCell
    · decide +kernel
    · exact part923
  · apply takeCell
    · decide +kernel
    · exact part924
  · apply takeCell
    · decide +kernel
    · exact part925
  · apply takeCell
    · decide +kernel
    · exact part926
  · apply takeCell
    · decide +kernel
    · exact part927
  · apply takeCell
    · decide +kernel
    · exact part928
  · apply takeCell
    · decide +kernel
    · exact part929
  · apply takeCell
    · decide +kernel
    · exact part930

theorem part931 : scan (.fork 48 deck) 1 6 5 f931 3 112 310 = true := by decide +kernel
theorem part17711 : scan (.fork 48 deck) 1 6 4 f17711 4 3212 3113 = true := by decide +kernel
theorem part17712 : scan (.fork 48 deck) 1 6 4 f17712 4 4212 3114 = true := by decide +kernel
theorem part17714 : scan (.fork 48 deck) 1 6 4 f17714 4 6212 3116 = true := by decide +kernel
theorem part17716 : scan (.fork 48 deck) 1 6 4 f17716 4 8212 3118 = true := by decide +kernel
theorem part17718 : scan (.fork 48 deck) 1 6 4 f17718 4 10212 3120 = true := by decide +kernel
theorem part17720 : scan (.fork 48 deck) 1 6 4 f17720 4 12212 3122 = true := by decide +kernel
theorem part17721 : scan (.fork 48 deck) 1 6 4 f17721 4 13212 3123 = true := by decide +kernel
theorem part932 : scan (.fork 48 deck) 1 6 5 f932 3 212 311 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17711
  · apply takeCell
    · decide +kernel
    · exact part17712
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17714
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17716
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17718
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17720
  · apply takeCell
    · decide +kernel
    · exact part17721
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part933 : scan (.fork 48 deck) 1 6 5 f933 3 312 312 = true := by decide +kernel
theorem part17746 : scan (.fork 48 deck) 1 6 4 f17746 4 412 3130 = true := by decide +kernel
theorem part17747 : scan (.fork 48 deck) 1 6 4 f17747 4 1412 3131 = true := by decide +kernel
theorem part17748 : scan (.fork 48 deck) 1 6 4 f17748 4 2412 3132 = true := by decide +kernel
theorem part17749 : scan (.fork 48 deck) 1 6 4 f17749 4 3412 3133 = true := by decide +kernel
theorem part17750 : scan (.fork 48 deck) 1 6 4 f17750 4 4412 3134 = true := by decide +kernel
theorem part17752 : scan (.fork 48 deck) 1 6 4 f17752 4 6412 3136 = true := by decide +kernel
theorem part17754 : scan (.fork 48 deck) 1 6 4 f17754 4 8412 3138 = true := by decide +kernel
theorem part17756 : scan (.fork 48 deck) 1 6 4 f17756 4 10412 3140 = true := by decide +kernel
theorem part17758 : scan (.fork 48 deck) 1 6 4 f17758 4 12412 3142 = true := by decide +kernel
theorem part17760 : scan (.fork 48 deck) 1 6 4 f17760 4 14412 3144 = true := by decide +kernel
theorem part17761 : scan (.fork 48 deck) 1 6 4 f17761 4 15412 3145 = true := by decide +kernel
theorem part934 : scan (.fork 48 deck) 1 6 5 f934 3 412 313 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part17746
  · apply takeCell
    · decide +kernel
    · exact part17747
  · apply takeCell
    · decide +kernel
    · exact part17748
  · apply takeCell
    · decide +kernel
    · exact part17749
  · apply takeCell
    · decide +kernel
    · exact part17750
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17752
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17754
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17756
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17758
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17760
  · apply takeCell
    · decide +kernel
    · exact part17761
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part935 : scan (.fork 48 deck) 1 6 5 f935 3 512 314 = true := by decide +kernel
theorem part936 : scan (.fork 48 deck) 1 6 5 f936 3 612 315 = true := by decide +kernel
theorem part938 : scan (.fork 48 deck) 1 6 5 f938 3 812 317 = true := by decide +kernel
theorem part939 : scan (.fork 48 deck) 1 6 5 f939 3 912 318 = true := by decide +kernel
theorem part17860 : scan (.fork 48 deck) 1 6 4 f17860 4 1012 3190 = true := by decide +kernel
theorem part17861 : scan (.fork 48 deck) 1 6 4 f17861 4 2012 3191 = true := by decide +kernel
theorem part17862 : scan (.fork 48 deck) 1 6 4 f17862 4 3012 3192 = true := by decide +kernel
theorem part17863 : scan (.fork 48 deck) 1 6 4 f17863 4 4012 3193 = true := by decide +kernel
theorem part17865 : scan (.fork 48 deck) 1 6 4 f17865 4 6012 3195 = true := by decide +kernel
theorem part17867 : scan (.fork 48 deck) 1 6 4 f17867 4 8012 3197 = true := by decide +kernel
theorem part17869 : scan (.fork 48 deck) 1 6 4 f17869 4 10012 3199 = true := by decide +kernel
theorem part17870 : scan (.fork 48 deck) 1 6 4 f17870 4 11012 3200 = true := by decide +kernel
theorem part940 : scan (.fork 48 deck) 1 6 5 f940 3 1012 319 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part17860
  · apply takeCell
    · decide +kernel
    · exact part17861
  · apply takeCell
    · decide +kernel
    · exact part17862
  · apply takeCell
    · decide +kernel
    · exact part17863
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17865
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17867
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17869
  · apply takeCell
    · decide +kernel
    · exact part17870
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part49 : scan (.fork 48 deck) 1 6 6 f49 2 112 31 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part931
  · apply takeCell
    · decide +kernel
    · exact part932
  · apply takeCell
    · decide +kernel
    · exact part933
  · apply takeCell
    · decide +kernel
    · exact part934
  · apply takeCell
    · decide +kernel
    · exact part935
  · apply takeCell
    · decide +kernel
    · exact part936
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part938
  · apply takeCell
    · decide +kernel
    · exact part939
  · apply takeCell
    · decide +kernel
    · exact part940
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part959 : scan (.fork 48 deck) 1 6 5 f959 3 1022 329 = true := by decide +kernel
theorem part960 : scan (.fork 48 deck) 1 6 5 f960 3 1122 330 = true := by decide +kernel
theorem part961 : scan (.fork 48 deck) 1 6 5 f961 3 1222 331 = true := by decide +kernel
theorem part962 : scan (.fork 48 deck) 1 6 5 f962 3 1322 332 = true := by decide +kernel
theorem part963 : scan (.fork 48 deck) 1 6 5 f963 3 1422 333 = true := by decide +kernel
theorem part18320 : scan (.fork 48 deck) 1 6 4 f18320 4 5522 3344 = true := by decide +kernel
theorem part18324 : scan (.fork 48 deck) 1 6 4 f18324 4 9522 3348 = true := by decide +kernel
theorem part18328 : scan (.fork 48 deck) 1 6 4 f18328 4 13522 3352 = true := by decide +kernel
theorem part18330 : scan (.fork 48 deck) 1 6 4 f18330 4 15522 3354 = true := by decide +kernel
theorem part18332 : scan (.fork 48 deck) 1 6 4 f18332 4 17522 3356 = true := by decide +kernel
theorem part18334 : scan (.fork 48 deck) 1 6 4 f18334 4 19522 3358 = true := by decide +kernel
theorem part964 : scan (.fork 48 deck) 1 6 5 f964 3 1522 334 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18320
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18324
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18328
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18330
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18332
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18334

theorem part965 : scan (.fork 48 deck) 1 6 5 f965 3 1622 335 = true := by decide +kernel
theorem part18360 : scan (.fork 48 deck) 1 6 4 f18360 4 7722 3366 = true := by decide +kernel
theorem part18362 : scan (.fork 48 deck) 1 6 4 f18362 4 9722 3368 = true := by decide +kernel
theorem part18363 : scan (.fork 48 deck) 1 6 4 f18363 4 10722 3369 = true := by decide +kernel
theorem part18364 : scan (.fork 48 deck) 1 6 4 f18364 4 11722 3370 = true := by decide +kernel
theorem part18370 : scan (.fork 48 deck) 1 6 4 f18370 4 17722 3376 = true := by decide +kernel
theorem part18371 : scan (.fork 48 deck) 1 6 4 f18371 4 18722 3377 = true := by decide +kernel
theorem part18372 : scan (.fork 48 deck) 1 6 4 f18372 4 19722 3378 = true := by decide +kernel
theorem part966 : scan (.fork 48 deck) 1 6 5 f966 3 1722 336 = true := by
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
    · exact part18360
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18362
  · apply takeCell
    · decide +kernel
    · exact part18363
  · apply takeCell
    · decide +kernel
    · exact part18364
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18370
  · apply takeCell
    · decide +kernel
    · exact part18371
  · apply takeCell
    · decide +kernel
    · exact part18372

theorem part967 : scan (.fork 48 deck) 1 6 5 f967 3 1822 337 = true := by decide +kernel
theorem part968 : scan (.fork 48 deck) 1 6 5 f968 3 1922 338 = true := by decide +kernel
theorem part50 : scan (.fork 48 deck) 1 6 6 f50 2 122 32 = true := by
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
    · exact part959
  · apply takeCell
    · decide +kernel
    · exact part960
  · apply takeCell
    · decide +kernel
    · exact part961
  · apply takeCell
    · decide +kernel
    · exact part962
  · apply takeCell
    · decide +kernel
    · exact part963
  · apply takeCell
    · decide +kernel
    · exact part964
  · apply takeCell
    · decide +kernel
    · exact part965
  · apply takeCell
    · decide +kernel
    · exact part966
  · apply takeCell
    · decide +kernel
    · exact part967
  · apply takeCell
    · decide +kernel
    · exact part968

theorem part969 : scan (.fork 48 deck) 1 6 5 f969 3 132 330 = true := by decide +kernel
theorem part970 : scan (.fork 48 deck) 1 6 5 f970 3 232 331 = true := by decide +kernel
theorem part971 : scan (.fork 48 deck) 1 6 5 f971 3 332 332 = true := by decide +kernel
theorem part972 : scan (.fork 48 deck) 1 6 5 f972 3 432 333 = true := by decide +kernel
theorem part973 : scan (.fork 48 deck) 1 6 5 f973 3 532 334 = true := by decide +kernel
theorem part18508 : scan (.fork 48 deck) 1 6 4 f18508 4 2632 3352 = true := by decide +kernel
theorem part18509 : scan (.fork 48 deck) 1 6 4 f18509 4 3632 3353 = true := by decide +kernel
theorem part18510 : scan (.fork 48 deck) 1 6 4 f18510 4 4632 3354 = true := by decide +kernel
theorem part18511 : scan (.fork 48 deck) 1 6 4 f18511 4 5632 3355 = true := by decide +kernel
theorem part18512 : scan (.fork 48 deck) 1 6 4 f18512 4 6632 3356 = true := by decide +kernel
theorem part18514 : scan (.fork 48 deck) 1 6 4 f18514 4 8632 3358 = true := by decide +kernel
theorem part18516 : scan (.fork 48 deck) 1 6 4 f18516 4 10632 3360 = true := by decide +kernel
theorem part18520 : scan (.fork 48 deck) 1 6 4 f18520 4 14632 3364 = true := by decide +kernel
theorem part974 : scan (.fork 48 deck) 1 6 5 f974 3 632 335 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18508
  · apply takeCell
    · decide +kernel
    · exact part18509
  · apply takeCell
    · decide +kernel
    · exact part18510
  · apply takeCell
    · decide +kernel
    · exact part18511
  · apply takeCell
    · decide +kernel
    · exact part18512
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18514
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18516
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18520
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part975 : scan (.fork 48 deck) 1 6 5 f975 3 732 336 = true := by decide +kernel
theorem part976 : scan (.fork 48 deck) 1 6 5 f976 3 832 337 = true := by decide +kernel
theorem part18582 : scan (.fork 48 deck) 1 6 4 f18582 4 1032 3390 = true := by decide +kernel
theorem part18585 : scan (.fork 48 deck) 1 6 4 f18585 4 4032 3393 = true := by decide +kernel
theorem part18590 : scan (.fork 48 deck) 1 6 4 f18590 4 9032 3398 = true := by decide +kernel
theorem part18591 : scan (.fork 48 deck) 1 6 4 f18591 4 10032 3399 = true := by decide +kernel
theorem part18592 : scan (.fork 48 deck) 1 6 4 f18592 4 11032 3400 = true := by decide +kernel
theorem part18594 : scan (.fork 48 deck) 1 6 4 f18594 4 13032 3402 = true := by decide +kernel
theorem part18596 : scan (.fork 48 deck) 1 6 4 f18596 4 15032 3404 = true := by decide +kernel
theorem part18600 : scan (.fork 48 deck) 1 6 4 f18600 4 19032 3408 = true := by decide +kernel
theorem part978 : scan (.fork 48 deck) 1 6 5 f978 3 1032 339 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18582
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18585
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18590
  · apply takeCell
    · decide +kernel
    · exact part18591
  · apply takeCell
    · decide +kernel
    · exact part18592
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18594
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18596
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18600

theorem part979 : scan (.fork 48 deck) 1 6 5 f979 3 1132 340 = true := by decide +kernel
theorem part51 : scan (.fork 48 deck) 1 6 6 f51 2 132 33 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part969
  · apply takeCell
    · decide +kernel
    · exact part970
  · apply takeCell
    · decide +kernel
    · exact part971
  · apply takeCell
    · decide +kernel
    · exact part972
  · apply takeCell
    · decide +kernel
    · exact part973
  · apply takeCell
    · decide +kernel
    · exact part974
  · apply takeCell
    · decide +kernel
    · exact part975
  · apply takeCell
    · decide +kernel
    · exact part976
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part978
  · apply takeCell
    · decide +kernel
    · exact part979
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part999 : scan (.fork 48 deck) 1 6 5 f999 3 1242 351 = true := by decide +kernel
theorem part19000 : scan (.fork 48 deck) 1 6 4 f19000 4 1342 3520 = true := by decide +kernel
theorem part19002 : scan (.fork 48 deck) 1 6 4 f19002 4 3342 3522 = true := by decide +kernel
theorem part19004 : scan (.fork 48 deck) 1 6 4 f19004 4 5342 3524 = true := by decide +kernel
theorem part19008 : scan (.fork 48 deck) 1 6 4 f19008 4 9342 3528 = true := by decide +kernel
theorem part19009 : scan (.fork 48 deck) 1 6 4 f19009 4 10342 3529 = true := by decide +kernel
theorem part19016 : scan (.fork 48 deck) 1 6 4 f19016 4 17342 3536 = true := by decide +kernel
theorem part1000 : scan (.fork 48 deck) 1 6 5 f1000 3 1342 352 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part19000
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19004
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19008
  · apply takeCell
    · decide +kernel
    · exact part19009
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19016
  · decide +kernel
  · decide +kernel

theorem part1001 : scan (.fork 48 deck) 1 6 5 f1001 3 1442 353 = true := by decide +kernel
theorem part19040 : scan (.fork 48 deck) 1 6 4 f19040 4 3542 3542 = true := by decide +kernel
theorem part19042 : scan (.fork 48 deck) 1 6 4 f19042 4 5542 3544 = true := by decide +kernel
theorem part19045 : scan (.fork 48 deck) 1 6 4 f19045 4 8542 3547 = true := by decide +kernel
theorem part19047 : scan (.fork 48 deck) 1 6 4 f19047 4 10542 3549 = true := by decide +kernel
theorem part19048 : scan (.fork 48 deck) 1 6 4 f19048 4 11542 3550 = true := by decide +kernel
theorem part19050 : scan (.fork 48 deck) 1 6 4 f19050 4 13542 3552 = true := by decide +kernel
theorem part19051 : scan (.fork 48 deck) 1 6 4 f19051 4 14542 3553 = true := by decide +kernel
theorem part1002 : scan (.fork 48 deck) 1 6 5 f1002 3 1542 354 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19042
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19045
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19047
  · apply takeCell
    · decide +kernel
    · exact part19048
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19050
  · apply takeCell
    · decide +kernel
    · exact part19051
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1003 : scan (.fork 48 deck) 1 6 5 f1003 3 1642 355 = true := by decide +kernel
theorem part1004 : scan (.fork 48 deck) 1 6 5 f1004 3 1742 356 = true := by decide +kernel
theorem part1005 : scan (.fork 48 deck) 1 6 5 f1005 3 1842 357 = true := by decide +kernel
theorem part1006 : scan (.fork 48 deck) 1 6 5 f1006 3 1942 358 = true := by decide +kernel
theorem part52 : scan (.fork 48 deck) 1 6 6 f52 2 142 34 = true := by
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
    · exact part999
  · apply takeCell
    · decide +kernel
    · exact part1000
  · apply takeCell
    · decide +kernel
    · exact part1001
  · apply takeCell
    · decide +kernel
    · exact part1002
  · apply takeCell
    · decide +kernel
    · exact part1003
  · apply takeCell
    · decide +kernel
    · exact part1004
  · apply takeCell
    · decide +kernel
    · exact part1005
  · apply takeCell
    · decide +kernel
    · exact part1006

theorem part1007 : scan (.fork 48 deck) 1 6 5 f1007 3 152 350 = true := by decide +kernel
theorem part1009 : scan (.fork 48 deck) 1 6 5 f1009 3 352 352 = true := by decide +kernel
theorem part1010 : scan (.fork 48 deck) 1 6 5 f1010 3 452 353 = true := by decide +kernel
theorem part1011 : scan (.fork 48 deck) 1 6 5 f1011 3 552 354 = true := by decide +kernel
theorem part1014 : scan (.fork 48 deck) 1 6 5 f1014 3 852 357 = true := by decide +kernel
theorem part1016 : scan (.fork 48 deck) 1 6 5 f1016 3 1052 359 = true := by decide +kernel
theorem part53 : scan (.fork 48 deck) 1 6 6 f53 2 152 35 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1007
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1009
  · apply takeCell
    · decide +kernel
    · exact part1010
  · apply takeCell
    · decide +kernel
    · exact part1011
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1014
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1016
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part54 : scan (.fork 48 deck) 1 6 6 f54 2 162 36 = true := by decide +kernel
theorem part1045 : scan (.fork 48 deck) 1 6 5 f1045 3 172 370 = true := by decide +kernel
theorem part1046 : scan (.fork 48 deck) 1 6 5 f1046 3 272 371 = true := by decide +kernel
theorem part1047 : scan (.fork 48 deck) 1 6 5 f1047 3 372 372 = true := by decide +kernel
theorem part1048 : scan (.fork 48 deck) 1 6 5 f1048 3 472 373 = true := by decide +kernel
theorem part1050 : scan (.fork 48 deck) 1 6 5 f1050 3 672 375 = true := by decide +kernel
theorem part1051 : scan (.fork 48 deck) 1 6 5 f1051 3 772 376 = true := by decide +kernel
theorem part1052 : scan (.fork 48 deck) 1 6 5 f1052 3 872 377 = true := by decide +kernel
theorem part1054 : scan (.fork 48 deck) 1 6 5 f1054 3 1072 379 = true := by decide +kernel
theorem part1055 : scan (.fork 48 deck) 1 6 5 f1055 3 1172 380 = true := by decide +kernel
theorem part1056 : scan (.fork 48 deck) 1 6 5 f1056 3 1272 381 = true := by decide +kernel
theorem part1058 : scan (.fork 48 deck) 1 6 5 f1058 3 1472 383 = true := by decide +kernel
theorem part1059 : scan (.fork 48 deck) 1 6 5 f1059 3 1572 384 = true := by decide +kernel
theorem part55 : scan (.fork 48 deck) 1 6 6 f55 2 172 37 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1045
  · apply takeCell
    · decide +kernel
    · exact part1046
  · apply takeCell
    · decide +kernel
    · exact part1047
  · apply takeCell
    · decide +kernel
    · exact part1048
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1050
  · apply takeCell
    · decide +kernel
    · exact part1051
  · apply takeCell
    · decide +kernel
    · exact part1052
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1054
  · apply takeCell
    · decide +kernel
    · exact part1055
  · apply takeCell
    · decide +kernel
    · exact part1056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1058
  · apply takeCell
    · decide +kernel
    · exact part1059
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part20560 : scan (.fork 48 deck) 1 6 4 f20560 4 3982 3982 = true := by decide +kernel
theorem part20562 : scan (.fork 48 deck) 1 6 4 f20562 4 5982 3984 = true := by decide +kernel
theorem part20564 : scan (.fork 48 deck) 1 6 4 f20564 4 7982 3986 = true := by decide +kernel
theorem part20566 : scan (.fork 48 deck) 1 6 4 f20566 4 9982 3988 = true := by decide +kernel
theorem part20571 : scan (.fork 48 deck) 1 6 4 f20571 4 14982 3993 = true := by decide +kernel
theorem part1082 : scan (.fork 48 deck) 1 6 5 f1082 3 1982 398 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20564
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20566
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20571
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part56 : scan (.fork 48 deck) 1 6 6 f56 2 182 38 = true := by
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1082

theorem part2 : scan (.fork 48 deck) 1 6 7 f2 1 2 2 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part39
  · apply takeCell
    · decide +kernel
    · exact part40
  · apply takeCell
    · decide +kernel
    · exact part41
  · apply takeCell
    · decide +kernel
    · exact part42
  · apply takeCell
    · decide +kernel
    · exact part43
  · apply takeCell
    · decide +kernel
    · exact part44
  · apply takeCell
    · decide +kernel
    · exact part45
  · apply takeCell
    · decide +kernel
    · exact part46
  · apply takeCell
    · decide +kernel
    · exact part47
  · apply takeCell
    · decide +kernel
    · exact part48
  · apply takeCell
    · decide +kernel
    · exact part49
  · apply takeCell
    · decide +kernel
    · exact part50
  · apply takeCell
    · decide +kernel
    · exact part51
  · apply takeCell
    · decide +kernel
    · exact part52
  · apply takeCell
    · decide +kernel
    · exact part53
  · apply takeCell
    · decide +kernel
    · exact part54
  · apply takeCell
    · decide +kernel
    · exact part55
  · apply takeCell
    · decide +kernel
    · exact part56

theorem part57 : scan (.fork 48 deck) 1 6 6 f57 2 3 30 = true := by decide +kernel
theorem part1103 : scan (.fork 48 deck) 1 6 5 f1103 3 113 311 = true := by decide +kernel
theorem part1104 : scan (.fork 48 deck) 1 6 5 f1104 3 213 312 = true := by decide +kernel
theorem part1105 : scan (.fork 48 deck) 1 6 5 f1105 3 313 313 = true := by decide +kernel
theorem part1106 : scan (.fork 48 deck) 1 6 5 f1106 3 413 314 = true := by decide +kernel
theorem part1108 : scan (.fork 48 deck) 1 6 5 f1108 3 613 316 = true := by decide +kernel
theorem part1109 : scan (.fork 48 deck) 1 6 5 f1109 3 713 317 = true := by decide +kernel
theorem part1110 : scan (.fork 48 deck) 1 6 5 f1110 3 813 318 = true := by decide +kernel
theorem part1112 : scan (.fork 48 deck) 1 6 5 f1112 3 1013 320 = true := by decide +kernel
theorem part1113 : scan (.fork 48 deck) 1 6 5 f1113 3 1113 321 = true := by decide +kernel
theorem part1114 : scan (.fork 48 deck) 1 6 5 f1114 3 1213 322 = true := by decide +kernel
theorem part1115 : scan (.fork 48 deck) 1 6 5 f1115 3 1313 323 = true := by decide +kernel
theorem part1116 : scan (.fork 48 deck) 1 6 5 f1116 3 1413 324 = true := by decide +kernel
theorem part1117 : scan (.fork 48 deck) 1 6 5 f1117 3 1513 325 = true := by decide +kernel
theorem part1118 : scan (.fork 48 deck) 1 6 5 f1118 3 1613 326 = true := by decide +kernel
theorem part21281 : scan (.fork 48 deck) 1 6 4 f21281 4 2813 3281 = true := by decide +kernel
theorem part21282 : scan (.fork 48 deck) 1 6 4 f21282 4 3813 3282 = true := by decide +kernel
theorem part21283 : scan (.fork 48 deck) 1 6 4 f21283 4 4813 3283 = true := by decide +kernel
theorem part21284 : scan (.fork 48 deck) 1 6 4 f21284 4 5813 3284 = true := by decide +kernel
theorem part21292 : scan (.fork 48 deck) 1 6 4 f21292 4 13813 3292 = true := by decide +kernel
theorem part21297 : scan (.fork 48 deck) 1 6 4 f21297 4 18813 3297 = true := by decide +kernel
theorem part21298 : scan (.fork 48 deck) 1 6 4 f21298 4 19813 3298 = true := by decide +kernel
theorem part1120 : scan (.fork 48 deck) 1 6 5 f1120 3 1813 328 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21292
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part21297
  · apply takeCell
    · decide +kernel
    · exact part21298

theorem part58 : scan (.fork 48 deck) 1 6 6 f58 2 13 31 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1108
  · apply takeCell
    · decide +kernel
    · exact part1109
  · apply takeCell
    · decide +kernel
    · exact part1110
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1120

theorem part61 : scan (.fork 48 deck) 1 6 6 f61 2 43 34 = true := by decide +kernel
theorem part1179 : scan (.fork 48 deck) 1 6 5 f1179 3 153 351 = true := by decide +kernel
theorem part1180 : scan (.fork 48 deck) 1 6 5 f1180 3 253 352 = true := by decide +kernel
theorem part1181 : scan (.fork 48 deck) 1 6 5 f1181 3 353 353 = true := by decide +kernel
theorem part1182 : scan (.fork 48 deck) 1 6 5 f1182 3 453 354 = true := by decide +kernel
theorem part1183 : scan (.fork 48 deck) 1 6 5 f1183 3 553 355 = true := by decide +kernel
theorem part1184 : scan (.fork 48 deck) 1 6 5 f1184 3 653 356 = true := by decide +kernel
theorem part1185 : scan (.fork 48 deck) 1 6 5 f1185 3 753 357 = true := by decide +kernel
theorem part1186 : scan (.fork 48 deck) 1 6 5 f1186 3 853 358 = true := by decide +kernel
theorem part1187 : scan (.fork 48 deck) 1 6 5 f1187 3 953 359 = true := by decide +kernel
theorem part1188 : scan (.fork 48 deck) 1 6 5 f1188 3 1053 360 = true := by decide +kernel
theorem part62 : scan (.fork 48 deck) 1 6 6 f62 2 53 35 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1200 : scan (.fork 48 deck) 1 6 5 f1200 3 363 363 = true := by decide +kernel
theorem part1201 : scan (.fork 48 deck) 1 6 5 f1201 3 463 364 = true := by decide +kernel
theorem part1202 : scan (.fork 48 deck) 1 6 5 f1202 3 563 365 = true := by decide +kernel
theorem part1203 : scan (.fork 48 deck) 1 6 5 f1203 3 663 366 = true := by decide +kernel
theorem part1204 : scan (.fork 48 deck) 1 6 5 f1204 3 763 367 = true := by decide +kernel
theorem part1205 : scan (.fork 48 deck) 1 6 5 f1205 3 863 368 = true := by decide +kernel
theorem part22920 : scan (.fork 48 deck) 1 6 4 f22920 4 6963 3696 = true := by decide +kernel
theorem part22921 : scan (.fork 48 deck) 1 6 4 f22921 4 7963 3697 = true := by decide +kernel
theorem part22922 : scan (.fork 48 deck) 1 6 4 f22922 4 8963 3698 = true := by decide +kernel
theorem part22923 : scan (.fork 48 deck) 1 6 4 f22923 4 9963 3699 = true := by decide +kernel
theorem part22925 : scan (.fork 48 deck) 1 6 4 f22925 4 11963 3701 = true := by decide +kernel
theorem part22926 : scan (.fork 48 deck) 1 6 4 f22926 4 12963 3702 = true := by decide +kernel
theorem part22927 : scan (.fork 48 deck) 1 6 4 f22927 4 13963 3703 = true := by decide +kernel
theorem part22928 : scan (.fork 48 deck) 1 6 4 f22928 4 14963 3704 = true := by decide +kernel
theorem part22929 : scan (.fork 48 deck) 1 6 4 f22929 4 15963 3705 = true := by decide +kernel
theorem part1206 : scan (.fork 48 deck) 1 6 5 f1206 3 963 369 = true := by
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
  · decide +kernel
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

theorem part1207 : scan (.fork 48 deck) 1 6 5 f1207 3 1063 370 = true := by decide +kernel
theorem part1208 : scan (.fork 48 deck) 1 6 5 f1208 3 1163 371 = true := by decide +kernel
theorem part63 : scan (.fork 48 deck) 1 6 6 f63 2 63 36 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1220 : scan (.fork 48 deck) 1 6 5 f1220 3 473 374 = true := by decide +kernel
theorem part1223 : scan (.fork 48 deck) 1 6 5 f1223 3 773 377 = true := by decide +kernel
theorem part1224 : scan (.fork 48 deck) 1 6 5 f1224 3 873 378 = true := by decide +kernel
theorem part1225 : scan (.fork 48 deck) 1 6 5 f1225 3 973 379 = true := by decide +kernel
theorem part1226 : scan (.fork 48 deck) 1 6 5 f1226 3 1073 380 = true := by decide +kernel
theorem part1227 : scan (.fork 48 deck) 1 6 5 f1227 3 1173 381 = true := by decide +kernel
theorem part1228 : scan (.fork 48 deck) 1 6 5 f1228 3 1273 382 = true := by decide +kernel
theorem part64 : scan (.fork 48 deck) 1 6 6 f64 2 73 37 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part1241 : scan (.fork 48 deck) 1 6 5 f1241 3 683 386 = true := by decide +kernel
theorem part1242 : scan (.fork 48 deck) 1 6 5 f1242 3 783 387 = true := by decide +kernel
theorem part1243 : scan (.fork 48 deck) 1 6 5 f1243 3 883 388 = true := by decide +kernel
theorem part1244 : scan (.fork 48 deck) 1 6 5 f1244 3 983 389 = true := by decide +kernel
theorem part1247 : scan (.fork 48 deck) 1 6 5 f1247 3 1283 392 = true := by decide +kernel
theorem part1248 : scan (.fork 48 deck) 1 6 5 f1248 3 1383 393 = true := by decide +kernel
theorem part1249 : scan (.fork 48 deck) 1 6 5 f1249 3 1483 394 = true := by decide +kernel
theorem part1250 : scan (.fork 48 deck) 1 6 5 f1250 3 1583 395 = true := by decide +kernel
theorem part65 : scan (.fork 48 deck) 1 6 6 f65 2 83 38 = true := by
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
  · decide +kernel
  · decide +kernel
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

theorem part1254 : scan (.fork 48 deck) 1 6 5 f1254 3 93 390 = true := by decide +kernel
theorem part1255 : scan (.fork 48 deck) 1 6 5 f1255 3 193 391 = true := by decide +kernel
theorem part1256 : scan (.fork 48 deck) 1 6 5 f1256 3 293 392 = true := by decide +kernel
theorem part1257 : scan (.fork 48 deck) 1 6 5 f1257 3 393 393 = true := by decide +kernel
theorem part1259 : scan (.fork 48 deck) 1 6 5 f1259 3 593 395 = true := by decide +kernel
theorem part1260 : scan (.fork 48 deck) 1 6 5 f1260 3 693 396 = true := by decide +kernel
theorem part1261 : scan (.fork 48 deck) 1 6 5 f1261 3 793 397 = true := by decide +kernel
theorem part1262 : scan (.fork 48 deck) 1 6 5 f1262 3 893 398 = true := by decide +kernel
theorem part1263 : scan (.fork 48 deck) 1 6 5 f1263 3 993 399 = true := by decide +kernel
theorem part1264 : scan (.fork 48 deck) 1 6 5 f1264 3 1093 400 = true := by decide +kernel
theorem part1265 : scan (.fork 48 deck) 1 6 5 f1265 3 1193 401 = true := by decide +kernel
theorem part1266 : scan (.fork 48 deck) 1 6 5 f1266 3 1293 402 = true := by decide +kernel
theorem part1267 : scan (.fork 48 deck) 1 6 5 f1267 3 1393 403 = true := by decide +kernel
theorem part1268 : scan (.fork 48 deck) 1 6 5 f1268 3 1493 404 = true := by decide +kernel
theorem part1269 : scan (.fork 48 deck) 1 6 5 f1269 3 1593 405 = true := by decide +kernel
theorem part66 : scan (.fork 48 deck) 1 6 6 f66 2 93 39 = true := by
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
  · decide +kernel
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

theorem part1281 : scan (.fork 48 deck) 1 6 5 f1281 3 903 408 = true := by decide +kernel
theorem part1282 : scan (.fork 48 deck) 1 6 5 f1282 3 1003 409 = true := by decide +kernel
theorem part1283 : scan (.fork 48 deck) 1 6 5 f1283 3 1103 410 = true := by decide +kernel
theorem part24400 : scan (.fork 48 deck) 1 6 4 f24400 4 5203 4114 = true := by decide +kernel
theorem part24403 : scan (.fork 48 deck) 1 6 4 f24403 4 8203 4117 = true := by decide +kernel
theorem part24404 : scan (.fork 48 deck) 1 6 4 f24404 4 9203 4118 = true := by decide +kernel
theorem part24406 : scan (.fork 48 deck) 1 6 4 f24406 4 11203 4120 = true := by decide +kernel
theorem part24407 : scan (.fork 48 deck) 1 6 4 f24407 4 12203 4121 = true := by decide +kernel
theorem part24408 : scan (.fork 48 deck) 1 6 4 f24408 4 13203 4122 = true := by decide +kernel
theorem part1284 : scan (.fork 48 deck) 1 6 5 f1284 3 1203 411 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24400
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24403
  · apply takeCell
    · decide +kernel
    · exact part24404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part24406
  · apply takeCell
    · decide +kernel
    · exact part24407
  · apply takeCell
    · decide +kernel
    · exact part24408
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1285 : scan (.fork 48 deck) 1 6 5 f1285 3 1303 412 = true := by decide +kernel
theorem part24440 : scan (.fork 48 deck) 1 6 4 f24440 4 7403 4136 = true := by decide +kernel
theorem part24441 : scan (.fork 48 deck) 1 6 4 f24441 4 8403 4137 = true := by decide +kernel
theorem part24442 : scan (.fork 48 deck) 1 6 4 f24442 4 9403 4138 = true := by decide +kernel
theorem part24443 : scan (.fork 48 deck) 1 6 4 f24443 4 10403 4139 = true := by decide +kernel
theorem part24444 : scan (.fork 48 deck) 1 6 4 f24444 4 11403 4140 = true := by decide +kernel
theorem part24445 : scan (.fork 48 deck) 1 6 4 f24445 4 12403 4141 = true := by decide +kernel
theorem part24446 : scan (.fork 48 deck) 1 6 4 f24446 4 13403 4142 = true := by decide +kernel
theorem part24447 : scan (.fork 48 deck) 1 6 4 f24447 4 14403 4143 = true := by decide +kernel
theorem part24448 : scan (.fork 48 deck) 1 6 4 f24448 4 15403 4144 = true := by decide +kernel
theorem part24449 : scan (.fork 48 deck) 1 6 4 f24449 4 16403 4145 = true := by decide +kernel
theorem part1286 : scan (.fork 48 deck) 1 6 5 f1286 3 1403 413 = true := by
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

theorem part1287 : scan (.fork 48 deck) 1 6 5 f1287 3 1503 414 = true := by decide +kernel
theorem part1288 : scan (.fork 48 deck) 1 6 5 f1288 3 1603 415 = true := by decide +kernel
theorem part1289 : scan (.fork 48 deck) 1 6 5 f1289 3 1703 416 = true := by decide +kernel
theorem part67 : scan (.fork 48 deck) 1 6 6 f67 2 103 40 = true := by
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
  · decide +kernel
  · decide +kernel

theorem part68 : scan (.fork 48 deck) 1 6 6 f68 2 113 41 = true := by decide +kernel
theorem part1321 : scan (.fork 48 deck) 1 6 5 f1321 3 1123 430 = true := by decide +kernel
theorem part1323 : scan (.fork 48 deck) 1 6 5 f1323 3 1323 432 = true := by decide +kernel
theorem part1324 : scan (.fork 48 deck) 1 6 5 f1324 3 1423 433 = true := by decide +kernel
theorem part1325 : scan (.fork 48 deck) 1 6 5 f1325 3 1523 434 = true := by decide +kernel
theorem part25201 : scan (.fork 48 deck) 1 6 4 f25201 4 8623 4357 = true := by decide +kernel
theorem part25202 : scan (.fork 48 deck) 1 6 4 f25202 4 9623 4358 = true := by decide +kernel
theorem part25203 : scan (.fork 48 deck) 1 6 4 f25203 4 10623 4359 = true := by decide +kernel
theorem part25204 : scan (.fork 48 deck) 1 6 4 f25204 4 11623 4360 = true := by decide +kernel
theorem part25205 : scan (.fork 48 deck) 1 6 4 f25205 4 12623 4361 = true := by decide +kernel
theorem part25206 : scan (.fork 48 deck) 1 6 4 f25206 4 13623 4362 = true := by decide +kernel
theorem part25208 : scan (.fork 48 deck) 1 6 4 f25208 4 15623 4364 = true := by decide +kernel
theorem part25209 : scan (.fork 48 deck) 1 6 4 f25209 4 16623 4365 = true := by decide +kernel
theorem part1326 : scan (.fork 48 deck) 1 6 5 f1326 3 1623 435 = true := by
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

theorem part1327 : scan (.fork 48 deck) 1 6 5 f1327 3 1723 436 = true := by decide +kernel
theorem part1328 : scan (.fork 48 deck) 1 6 5 f1328 3 1823 437 = true := by decide +kernel
theorem part1329 : scan (.fork 48 deck) 1 6 5 f1329 3 1923 438 = true := by decide +kernel
theorem part69 : scan (.fork 48 deck) 1 6 6 f69 2 123 42 = true := by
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
  · decide +kernel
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

theorem part3 : scan (.fork 48 deck) 1 6 7 f3 1 3 3 = true := by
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

theorem part1482 : scan (.fork 48 deck) 1 6 5 f1482 3 24 420 = true := by decide +kernel
theorem part1483 : scan (.fork 48 deck) 1 6 5 f1483 3 124 421 = true := by decide +kernel
theorem part1484 : scan (.fork 48 deck) 1 6 5 f1484 3 224 422 = true := by decide +kernel
theorem part1500 : scan (.fork 48 deck) 1 6 5 f1500 3 1824 438 = true := by decide +kernel
theorem part78 : scan (.fork 48 deck) 1 6 6 f78 2 24 42 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part1501 : scan (.fork 48 deck) 1 6 5 f1501 3 34 430 = true := by decide +kernel
theorem part1502 : scan (.fork 48 deck) 1 6 5 f1502 3 134 431 = true := by decide +kernel
theorem part1503 : scan (.fork 48 deck) 1 6 5 f1503 3 234 432 = true := by decide +kernel
theorem part1504 : scan (.fork 48 deck) 1 6 5 f1504 3 334 433 = true := by decide +kernel
theorem part1506 : scan (.fork 48 deck) 1 6 5 f1506 3 534 435 = true := by decide +kernel
theorem part1507 : scan (.fork 48 deck) 1 6 5 f1507 3 634 436 = true := by decide +kernel
theorem part1508 : scan (.fork 48 deck) 1 6 5 f1508 3 734 437 = true := by decide +kernel
theorem part1509 : scan (.fork 48 deck) 1 6 5 f1509 3 834 438 = true := by decide +kernel
theorem part1510 : scan (.fork 48 deck) 1 6 5 f1510 3 934 439 = true := by decide +kernel
theorem part1511 : scan (.fork 48 deck) 1 6 5 f1511 3 1034 440 = true := by decide +kernel
theorem part1514 : scan (.fork 48 deck) 1 6 5 f1514 3 1334 443 = true := by decide +kernel
theorem part1515 : scan (.fork 48 deck) 1 6 5 f1515 3 1434 444 = true := by decide +kernel
theorem part1516 : scan (.fork 48 deck) 1 6 5 f1516 3 1534 445 = true := by decide +kernel
theorem part1518 : scan (.fork 48 deck) 1 6 5 f1518 3 1734 447 = true := by decide +kernel
theorem part79 : scan (.fork 48 deck) 1 6 6 f79 2 34 43 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1514
  · apply takeCell
    · decide +kernel
    · exact part1515
  · apply takeCell
    · decide +kernel
    · exact part1516
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1518
  · decide +kernel

theorem part28880 : scan (.fork 48 deck) 1 6 4 f28880 4 44 4400 = true := by decide +kernel
theorem part28882 : scan (.fork 48 deck) 1 6 4 f28882 4 2044 4402 = true := by decide +kernel
theorem part28883 : scan (.fork 48 deck) 1 6 4 f28883 4 3044 4403 = true := by decide +kernel
theorem part28884 : scan (.fork 48 deck) 1 6 4 f28884 4 4044 4404 = true := by decide +kernel
theorem part28886 : scan (.fork 48 deck) 1 6 4 f28886 4 6044 4406 = true := by decide +kernel
theorem part28888 : scan (.fork 48 deck) 1 6 4 f28888 4 8044 4408 = true := by decide +kernel
theorem part1520 : scan (.fork 48 deck) 1 6 5 f1520 3 44 440 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part28880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28882
  · apply takeCell
    · decide +kernel
    · exact part28883
  · apply takeCell
    · decide +kernel
    · exact part28884
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28886
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28888
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28901 : scan (.fork 48 deck) 1 6 4 f28901 4 2144 4412 = true := by decide +kernel
theorem part28905 : scan (.fork 48 deck) 1 6 4 f28905 4 6144 4416 = true := by decide +kernel
theorem part28906 : scan (.fork 48 deck) 1 6 4 f28906 4 7144 4417 = true := by decide +kernel
theorem part28907 : scan (.fork 48 deck) 1 6 4 f28907 4 8144 4418 = true := by decide +kernel
theorem part28908 : scan (.fork 48 deck) 1 6 4 f28908 4 9144 4419 = true := by decide +kernel
theorem part1521 : scan (.fork 48 deck) 1 6 5 f1521 3 144 441 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28901
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part28918 : scan (.fork 48 deck) 1 6 4 f28918 4 244 4420 = true := by decide +kernel
theorem part28919 : scan (.fork 48 deck) 1 6 4 f28919 4 1244 4421 = true := by decide +kernel
theorem part28920 : scan (.fork 48 deck) 1 6 4 f28920 4 2244 4422 = true := by decide +kernel
theorem part28921 : scan (.fork 48 deck) 1 6 4 f28921 4 3244 4423 = true := by decide +kernel
theorem part28922 : scan (.fork 48 deck) 1 6 4 f28922 4 4244 4424 = true := by decide +kernel
theorem part28925 : scan (.fork 48 deck) 1 6 4 f28925 4 7244 4427 = true := by decide +kernel
theorem part28926 : scan (.fork 48 deck) 1 6 4 f28926 4 8244 4428 = true := by decide +kernel
theorem part28927 : scan (.fork 48 deck) 1 6 4 f28927 4 9244 4429 = true := by decide +kernel
theorem part1522 : scan (.fork 48 deck) 1 6 5 f1522 3 244 442 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part28925
  · apply takeCell
    · decide +kernel
    · exact part28926
  · apply takeCell
    · decide +kernel
    · exact part28927
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1523 : scan (.fork 48 deck) 1 6 5 f1523 3 344 443 = true := by decide +kernel
theorem part28960 : scan (.fork 48 deck) 1 6 4 f28960 4 4444 4444 = true := by decide +kernel
theorem part28961 : scan (.fork 48 deck) 1 6 4 f28961 4 5444 4445 = true := by decide +kernel
theorem part28962 : scan (.fork 48 deck) 1 6 4 f28962 4 6444 4446 = true := by decide +kernel
theorem part28963 : scan (.fork 48 deck) 1 6 4 f28963 4 7444 4447 = true := by decide +kernel
theorem part28964 : scan (.fork 48 deck) 1 6 4 f28964 4 8444 4448 = true := by decide +kernel
theorem part28965 : scan (.fork 48 deck) 1 6 4 f28965 4 9444 4449 = true := by decide +kernel
theorem part28968 : scan (.fork 48 deck) 1 6 4 f28968 4 12444 4452 = true := by decide +kernel
theorem part28969 : scan (.fork 48 deck) 1 6 4 f28969 4 13444 4453 = true := by decide +kernel
theorem part28970 : scan (.fork 48 deck) 1 6 4 f28970 4 14444 4454 = true := by decide +kernel
theorem part1524 : scan (.fork 48 deck) 1 6 5 f1524 3 444 444 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1525 : scan (.fork 48 deck) 1 6 5 f1525 3 544 445 = true := by decide +kernel
theorem part28998 : scan (.fork 48 deck) 1 6 4 f28998 4 4644 4464 = true := by decide +kernel
theorem part29003 : scan (.fork 48 deck) 1 6 4 f29003 4 9644 4469 = true := by decide +kernel
theorem part29004 : scan (.fork 48 deck) 1 6 4 f29004 4 10644 4470 = true := by decide +kernel
theorem part29005 : scan (.fork 48 deck) 1 6 4 f29005 4 11644 4471 = true := by decide +kernel
theorem part29006 : scan (.fork 48 deck) 1 6 4 f29006 4 12644 4472 = true := by decide +kernel
theorem part29007 : scan (.fork 48 deck) 1 6 4 f29007 4 13644 4473 = true := by decide +kernel
theorem part29008 : scan (.fork 48 deck) 1 6 4 f29008 4 14644 4474 = true := by decide +kernel
theorem part29009 : scan (.fork 48 deck) 1 6 4 f29009 4 15644 4475 = true := by decide +kernel
theorem part29012 : scan (.fork 48 deck) 1 6 4 f29012 4 18644 4478 = true := by decide +kernel
theorem part1526 : scan (.fork 48 deck) 1 6 5 f1526 3 644 446 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29012

theorem part29014 : scan (.fork 48 deck) 1 6 4 f29014 4 1744 4471 = true := by decide +kernel
theorem part29020 : scan (.fork 48 deck) 1 6 4 f29020 4 7744 4477 = true := by decide +kernel
theorem part29021 : scan (.fork 48 deck) 1 6 4 f29021 4 8744 4478 = true := by decide +kernel
theorem part29022 : scan (.fork 48 deck) 1 6 4 f29022 4 9744 4479 = true := by decide +kernel
theorem part29027 : scan (.fork 48 deck) 1 6 4 f29027 4 14744 4484 = true := by decide +kernel
theorem part29028 : scan (.fork 48 deck) 1 6 4 f29028 4 15744 4485 = true := by decide +kernel
theorem part29029 : scan (.fork 48 deck) 1 6 4 f29029 4 16744 4486 = true := by decide +kernel
theorem part29030 : scan (.fork 48 deck) 1 6 4 f29030 4 17744 4487 = true := by decide +kernel
theorem part1527 : scan (.fork 48 deck) 1 6 5 f1527 3 744 447 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29014
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29020
  · apply takeCell
    · decide +kernel
    · exact part29021
  · apply takeCell
    · decide +kernel
    · exact part29022
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part29039 : scan (.fork 48 deck) 1 6 4 f29039 4 7844 4487 = true := by decide +kernel
theorem part29040 : scan (.fork 48 deck) 1 6 4 f29040 4 8844 4488 = true := by decide +kernel
theorem part29041 : scan (.fork 48 deck) 1 6 4 f29041 4 9844 4489 = true := by decide +kernel
theorem part29044 : scan (.fork 48 deck) 1 6 4 f29044 4 12844 4492 = true := by decide +kernel
theorem part29046 : scan (.fork 48 deck) 1 6 4 f29046 4 14844 4494 = true := by decide +kernel
theorem part29047 : scan (.fork 48 deck) 1 6 4 f29047 4 15844 4495 = true := by decide +kernel
theorem part29048 : scan (.fork 48 deck) 1 6 4 f29048 4 16844 4496 = true := by decide +kernel
theorem part29049 : scan (.fork 48 deck) 1 6 4 f29049 4 17844 4497 = true := by decide +kernel
theorem part29050 : scan (.fork 48 deck) 1 6 4 f29050 4 18844 4498 = true := by decide +kernel
theorem part1528 : scan (.fork 48 deck) 1 6 5 f1528 3 844 448 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part29044
  · decide +kernel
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

theorem part29051 : scan (.fork 48 deck) 1 6 4 f29051 4 944 4490 = true := by decide +kernel
theorem part29052 : scan (.fork 48 deck) 1 6 4 f29052 4 1944 4491 = true := by decide +kernel
theorem part29056 : scan (.fork 48 deck) 1 6 4 f29056 4 5944 4495 = true := by decide +kernel
theorem part29057 : scan (.fork 48 deck) 1 6 4 f29057 4 6944 4496 = true := by decide +kernel
theorem part29059 : scan (.fork 48 deck) 1 6 4 f29059 4 8944 4498 = true := by decide +kernel
theorem part29060 : scan (.fork 48 deck) 1 6 4 f29060 4 9944 4499 = true := by decide +kernel
theorem part29064 : scan (.fork 48 deck) 1 6 4 f29064 4 13944 4503 = true := by decide +kernel
theorem part29065 : scan (.fork 48 deck) 1 6 4 f29065 4 14944 4504 = true := by decide +kernel
theorem part1529 : scan (.fork 48 deck) 1 6 5 f1529 3 944 449 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel

theorem part29070 : scan (.fork 48 deck) 1 6 4 f29070 4 1044 4500 = true := by decide +kernel
theorem part29071 : scan (.fork 48 deck) 1 6 4 f29071 4 2044 4501 = true := by decide +kernel
theorem part29072 : scan (.fork 48 deck) 1 6 4 f29072 4 3044 4502 = true := by decide +kernel
theorem part29073 : scan (.fork 48 deck) 1 6 4 f29073 4 4044 4503 = true := by decide +kernel
theorem part1530 : scan (.fork 48 deck) 1 6 5 f1530 3 1044 450 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1531 : scan (.fork 48 deck) 1 6 5 f1531 3 1144 451 = true := by decide +kernel
theorem part1532 : scan (.fork 48 deck) 1 6 5 f1532 3 1244 452 = true := by decide +kernel
theorem part1533 : scan (.fork 48 deck) 1 6 5 f1533 3 1344 453 = true := by decide +kernel
theorem part1534 : scan (.fork 48 deck) 1 6 5 f1534 3 1444 454 = true := by decide +kernel
theorem part1536 : scan (.fork 48 deck) 1 6 5 f1536 3 1644 456 = true := by decide +kernel
theorem part1537 : scan (.fork 48 deck) 1 6 5 f1537 3 1744 457 = true := by decide +kernel
theorem part1538 : scan (.fork 48 deck) 1 6 5 f1538 3 1844 458 = true := by decide +kernel
theorem part80 : scan (.fork 48 deck) 1 6 6 f80 2 44 44 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1536
  · apply takeCell
    · decide +kernel
    · exact part1537
  · apply takeCell
    · decide +kernel
    · exact part1538

theorem part1539 : scan (.fork 48 deck) 1 6 5 f1539 3 54 450 = true := by decide +kernel
theorem part1540 : scan (.fork 48 deck) 1 6 5 f1540 3 154 451 = true := by decide +kernel
theorem part1541 : scan (.fork 48 deck) 1 6 5 f1541 3 254 452 = true := by decide +kernel
theorem part1542 : scan (.fork 48 deck) 1 6 5 f1542 3 354 453 = true := by decide +kernel
theorem part1543 : scan (.fork 48 deck) 1 6 5 f1543 3 454 454 = true := by decide +kernel
theorem part29340 : scan (.fork 48 deck) 1 6 4 f29340 4 4554 4554 = true := by decide +kernel
theorem part29341 : scan (.fork 48 deck) 1 6 4 f29341 4 5554 4555 = true := by decide +kernel
theorem part29343 : scan (.fork 48 deck) 1 6 4 f29343 4 7554 4557 = true := by decide +kernel
theorem part29344 : scan (.fork 48 deck) 1 6 4 f29344 4 8554 4558 = true := by decide +kernel
theorem part29345 : scan (.fork 48 deck) 1 6 4 f29345 4 9554 4559 = true := by decide +kernel
theorem part29346 : scan (.fork 48 deck) 1 6 4 f29346 4 10554 4560 = true := by decide +kernel
theorem part29348 : scan (.fork 48 deck) 1 6 4 f29348 4 12554 4562 = true := by decide +kernel
theorem part1544 : scan (.fork 48 deck) 1 6 5 f1544 3 554 455 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel

theorem part1545 : scan (.fork 48 deck) 1 6 5 f1545 3 654 456 = true := by decide +kernel
theorem part1546 : scan (.fork 48 deck) 1 6 5 f1546 3 754 457 = true := by decide +kernel
theorem part1547 : scan (.fork 48 deck) 1 6 5 f1547 3 854 458 = true := by decide +kernel
theorem part1548 : scan (.fork 48 deck) 1 6 5 f1548 3 954 459 = true := by decide +kernel
theorem part1549 : scan (.fork 48 deck) 1 6 5 f1549 3 1054 460 = true := by decide +kernel
theorem part1553 : scan (.fork 48 deck) 1 6 5 f1553 3 1454 464 = true := by decide +kernel
theorem part81 : scan (.fork 48 deck) 1 6 6 f81 2 54 45 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1553
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1558 : scan (.fork 48 deck) 1 6 5 f1558 3 64 460 = true := by decide +kernel
theorem part1560 : scan (.fork 48 deck) 1 6 5 f1560 3 264 462 = true := by decide +kernel
theorem part1562 : scan (.fork 48 deck) 1 6 5 f1562 3 464 464 = true := by decide +kernel
theorem part1564 : scan (.fork 48 deck) 1 6 5 f1564 3 664 466 = true := by decide +kernel
theorem part1565 : scan (.fork 48 deck) 1 6 5 f1565 3 764 467 = true := by decide +kernel
theorem part1569 : scan (.fork 48 deck) 1 6 5 f1569 3 1164 471 = true := by decide +kernel
theorem part1572 : scan (.fork 48 deck) 1 6 5 f1572 3 1464 474 = true := by decide +kernel
theorem part82 : scan (.fork 48 deck) 1 6 6 f82 2 64 46 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1558
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1564
  · apply takeCell
    · decide +kernel
    · exact part1565
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1569
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1572
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part83 : scan (.fork 48 deck) 1 6 6 f83 2 74 47 = true := by decide +kernel
theorem part1600 : scan (.fork 48 deck) 1 6 5 f1600 3 484 484 = true := by decide +kernel
theorem part1601 : scan (.fork 48 deck) 1 6 5 f1601 3 584 485 = true := by decide +kernel
theorem part1604 : scan (.fork 48 deck) 1 6 5 f1604 3 884 488 = true := by decide +kernel
theorem part1605 : scan (.fork 48 deck) 1 6 5 f1605 3 984 489 = true := by decide +kernel
theorem part1606 : scan (.fork 48 deck) 1 6 5 f1606 3 1084 490 = true := by decide +kernel
theorem part1608 : scan (.fork 48 deck) 1 6 5 f1608 3 1284 492 = true := by decide +kernel
theorem part1609 : scan (.fork 48 deck) 1 6 5 f1609 3 1384 493 = true := by decide +kernel
theorem part1610 : scan (.fork 48 deck) 1 6 5 f1610 3 1484 494 = true := by decide +kernel
theorem part1612 : scan (.fork 48 deck) 1 6 5 f1612 3 1684 496 = true := by decide +kernel
theorem part1613 : scan (.fork 48 deck) 1 6 5 f1613 3 1784 497 = true := by decide +kernel
theorem part1614 : scan (.fork 48 deck) 1 6 5 f1614 3 1884 498 = true := by decide +kernel
theorem part84 : scan (.fork 48 deck) 1 6 6 f84 2 84 48 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1600
  · apply takeCell
    · decide +kernel
    · exact part1601
  · decide +kernel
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

theorem part1615 : scan (.fork 48 deck) 1 6 5 f1615 3 94 490 = true := by decide +kernel
theorem part1616 : scan (.fork 48 deck) 1 6 5 f1616 3 194 491 = true := by decide +kernel
theorem part1617 : scan (.fork 48 deck) 1 6 5 f1617 3 294 492 = true := by decide +kernel
theorem part1620 : scan (.fork 48 deck) 1 6 5 f1620 3 594 495 = true := by decide +kernel
theorem part1621 : scan (.fork 48 deck) 1 6 5 f1621 3 694 496 = true := by decide +kernel
theorem part1622 : scan (.fork 48 deck) 1 6 5 f1622 3 794 497 = true := by decide +kernel
theorem part1623 : scan (.fork 48 deck) 1 6 5 f1623 3 894 498 = true := by decide +kernel
theorem part1624 : scan (.fork 48 deck) 1 6 5 f1624 3 994 499 = true := by decide +kernel
theorem part1625 : scan (.fork 48 deck) 1 6 5 f1625 3 1094 500 = true := by decide +kernel
theorem part1626 : scan (.fork 48 deck) 1 6 5 f1626 3 1194 501 = true := by decide +kernel
theorem part1627 : scan (.fork 48 deck) 1 6 5 f1627 3 1294 502 = true := by decide +kernel
theorem part1628 : scan (.fork 48 deck) 1 6 5 f1628 3 1394 503 = true := by decide +kernel
theorem part1629 : scan (.fork 48 deck) 1 6 5 f1629 3 1494 504 = true := by decide +kernel
theorem part1630 : scan (.fork 48 deck) 1 6 5 f1630 3 1594 505 = true := by decide +kernel
theorem part1632 : scan (.fork 48 deck) 1 6 5 f1632 3 1794 507 = true := by decide +kernel
theorem part85 : scan (.fork 48 deck) 1 6 6 f85 2 94 49 = true := by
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
  · decide +kernel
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

theorem part1636 : scan (.fork 48 deck) 1 6 5 f1636 3 304 502 = true := by decide +kernel
theorem part1637 : scan (.fork 48 deck) 1 6 5 f1637 3 404 503 = true := by decide +kernel
theorem part1638 : scan (.fork 48 deck) 1 6 5 f1638 3 504 504 = true := by decide +kernel
theorem part1640 : scan (.fork 48 deck) 1 6 5 f1640 3 704 506 = true := by decide +kernel
theorem part1641 : scan (.fork 48 deck) 1 6 5 f1641 3 804 507 = true := by decide +kernel
theorem part1642 : scan (.fork 48 deck) 1 6 5 f1642 3 904 508 = true := by decide +kernel
theorem part1643 : scan (.fork 48 deck) 1 6 5 f1643 3 1004 509 = true := by decide +kernel
theorem part1644 : scan (.fork 48 deck) 1 6 5 f1644 3 1104 510 = true := by decide +kernel
theorem part1646 : scan (.fork 48 deck) 1 6 5 f1646 3 1304 512 = true := by decide +kernel
theorem part1647 : scan (.fork 48 deck) 1 6 5 f1647 3 1404 513 = true := by decide +kernel
theorem part1648 : scan (.fork 48 deck) 1 6 5 f1648 3 1504 514 = true := by decide +kernel
theorem part1649 : scan (.fork 48 deck) 1 6 5 f1649 3 1604 515 = true := by decide +kernel
theorem part1650 : scan (.fork 48 deck) 1 6 5 f1650 3 1704 516 = true := by decide +kernel
theorem part1652 : scan (.fork 48 deck) 1 6 5 f1652 3 1904 518 = true := by decide +kernel
theorem part86 : scan (.fork 48 deck) 1 6 6 f86 2 104 50 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1636
  · apply takeCell
    · decide +kernel
    · exact part1637
  · apply takeCell
    · decide +kernel
    · exact part1638
  · decide +kernel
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

theorem part1660 : scan (.fork 48 deck) 1 6 5 f1660 3 814 517 = true := by decide +kernel
theorem part1661 : scan (.fork 48 deck) 1 6 5 f1661 3 914 518 = true := by decide +kernel
theorem part1662 : scan (.fork 48 deck) 1 6 5 f1662 3 1014 519 = true := by decide +kernel
theorem part1663 : scan (.fork 48 deck) 1 6 5 f1663 3 1114 520 = true := by decide +kernel
theorem part1664 : scan (.fork 48 deck) 1 6 5 f1664 3 1214 521 = true := by decide +kernel
theorem part1665 : scan (.fork 48 deck) 1 6 5 f1665 3 1314 522 = true := by decide +kernel
theorem part1666 : scan (.fork 48 deck) 1 6 5 f1666 3 1414 523 = true := by decide +kernel
theorem part87 : scan (.fork 48 deck) 1 6 6 f87 2 114 51 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1678 : scan (.fork 48 deck) 1 6 5 f1678 3 724 526 = true := by decide +kernel
theorem part1679 : scan (.fork 48 deck) 1 6 5 f1679 3 824 527 = true := by decide +kernel
theorem part31920 : scan (.fork 48 deck) 1 6 4 f31920 4 924 5280 = true := by decide +kernel
theorem part31922 : scan (.fork 48 deck) 1 6 4 f31922 4 2924 5282 = true := by decide +kernel
theorem part31924 : scan (.fork 48 deck) 1 6 4 f31924 4 4924 5284 = true := by decide +kernel
theorem part31929 : scan (.fork 48 deck) 1 6 4 f31929 4 9924 5289 = true := by decide +kernel
theorem part31932 : scan (.fork 48 deck) 1 6 4 f31932 4 12924 5292 = true := by decide +kernel
theorem part31937 : scan (.fork 48 deck) 1 6 4 f31937 4 17924 5297 = true := by decide +kernel
theorem part1680 : scan (.fork 48 deck) 1 6 5 f1680 3 924 528 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part31920
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31922
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31924
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31929
  · decide +kernel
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
  · decide +kernel

theorem part1681 : scan (.fork 48 deck) 1 6 5 f1681 3 1024 529 = true := by decide +kernel
theorem part1682 : scan (.fork 48 deck) 1 6 5 f1682 3 1124 530 = true := by decide +kernel
theorem part1683 : scan (.fork 48 deck) 1 6 5 f1683 3 1224 531 = true := by decide +kernel
theorem part31998 : scan (.fork 48 deck) 1 6 4 f31998 4 3324 5322 = true := by decide +kernel
theorem part32000 : scan (.fork 48 deck) 1 6 4 f32000 4 5324 5324 = true := by decide +kernel
theorem part32004 : scan (.fork 48 deck) 1 6 4 f32004 4 9324 5328 = true := by decide +kernel
theorem part32006 : scan (.fork 48 deck) 1 6 4 f32006 4 11324 5330 = true := by decide +kernel
theorem part32008 : scan (.fork 48 deck) 1 6 4 f32008 4 13324 5332 = true := by decide +kernel
theorem part32009 : scan (.fork 48 deck) 1 6 4 f32009 4 14324 5333 = true := by decide +kernel
theorem part1684 : scan (.fork 48 deck) 1 6 5 f1684 3 1324 532 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part31998
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32000
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32004
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part32008
  · apply takeCell
    · decide +kernel
    · exact part32009
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1685 : scan (.fork 48 deck) 1 6 5 f1685 3 1424 533 = true := by decide +kernel
theorem part1686 : scan (.fork 48 deck) 1 6 5 f1686 3 1524 534 = true := by decide +kernel
theorem part1687 : scan (.fork 48 deck) 1 6 5 f1687 3 1624 535 = true := by decide +kernel
theorem part1688 : scan (.fork 48 deck) 1 6 5 f1688 3 1724 536 = true := by decide +kernel
theorem part1689 : scan (.fork 48 deck) 1 6 5 f1689 3 1824 537 = true := by decide +kernel
theorem part1690 : scan (.fork 48 deck) 1 6 5 f1690 3 1924 538 = true := by decide +kernel
theorem part88 : scan (.fork 48 deck) 1 6 6 f88 2 124 52 = true := by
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

theorem part1691 : scan (.fork 48 deck) 1 6 5 f1691 3 134 530 = true := by decide +kernel
theorem part1692 : scan (.fork 48 deck) 1 6 5 f1692 3 234 531 = true := by decide +kernel
theorem part1693 : scan (.fork 48 deck) 1 6 5 f1693 3 334 532 = true := by decide +kernel
theorem part1695 : scan (.fork 48 deck) 1 6 5 f1695 3 534 534 = true := by decide +kernel
theorem part1696 : scan (.fork 48 deck) 1 6 5 f1696 3 634 535 = true := by decide +kernel
theorem part1697 : scan (.fork 48 deck) 1 6 5 f1697 3 734 536 = true := by decide +kernel
theorem part32301 : scan (.fork 48 deck) 1 6 4 f32301 4 2034 5391 = true := by decide +kernel
theorem part32302 : scan (.fork 48 deck) 1 6 4 f32302 4 3034 5392 = true := by decide +kernel
theorem part32306 : scan (.fork 48 deck) 1 6 4 f32306 4 7034 5396 = true := by decide +kernel
theorem part32309 : scan (.fork 48 deck) 1 6 4 f32309 4 10034 5399 = true := by decide +kernel
theorem part32310 : scan (.fork 48 deck) 1 6 4 f32310 4 11034 5400 = true := by decide +kernel
theorem part32313 : scan (.fork 48 deck) 1 6 4 f32313 4 14034 5403 = true := by decide +kernel
theorem part32314 : scan (.fork 48 deck) 1 6 4 f32314 4 15034 5404 = true := by decide +kernel
theorem part32315 : scan (.fork 48 deck) 1 6 4 f32315 4 16034 5405 = true := by decide +kernel
theorem part32318 : scan (.fork 48 deck) 1 6 4 f32318 4 19034 5408 = true := by decide +kernel
theorem part1700 : scan (.fork 48 deck) 1 6 5 f1700 3 1034 539 = true := by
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
  · decide +kernel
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

theorem part1701 : scan (.fork 48 deck) 1 6 5 f1701 3 1134 540 = true := by decide +kernel
theorem part1702 : scan (.fork 48 deck) 1 6 5 f1702 3 1234 541 = true := by decide +kernel
theorem part1704 : scan (.fork 48 deck) 1 6 5 f1704 3 1434 543 = true := by decide +kernel
theorem part1705 : scan (.fork 48 deck) 1 6 5 f1705 3 1534 544 = true := by decide +kernel
theorem part1706 : scan (.fork 48 deck) 1 6 5 f1706 3 1634 545 = true := by decide +kernel
theorem part1708 : scan (.fork 48 deck) 1 6 5 f1708 3 1834 547 = true := by decide +kernel
theorem part89 : scan (.fork 48 deck) 1 6 6 f89 2 134 53 = true := by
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
  · decide +kernel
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

theorem part1710 : scan (.fork 48 deck) 1 6 5 f1710 3 144 540 = true := by decide +kernel
theorem part1711 : scan (.fork 48 deck) 1 6 5 f1711 3 244 541 = true := by decide +kernel
theorem part1712 : scan (.fork 48 deck) 1 6 5 f1712 3 344 542 = true := by decide +kernel
theorem part1713 : scan (.fork 48 deck) 1 6 5 f1713 3 444 543 = true := by decide +kernel
theorem part1717 : scan (.fork 48 deck) 1 6 5 f1717 3 844 547 = true := by decide +kernel
theorem part1718 : scan (.fork 48 deck) 1 6 5 f1718 3 944 548 = true := by decide +kernel
theorem part1728 : scan (.fork 48 deck) 1 6 5 f1728 3 1944 558 = true := by decide +kernel
theorem part90 : scan (.fork 48 deck) 1 6 6 f90 2 144 54 = true := by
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
    · exact part1728

theorem part91 : scan (.fork 48 deck) 1 6 6 f91 2 154 55 = true := by decide +kernel
theorem part1758 : scan (.fork 48 deck) 1 6 5 f1758 3 1164 570 = true := by decide +kernel
theorem part1760 : scan (.fork 48 deck) 1 6 5 f1760 3 1364 572 = true := by decide +kernel
theorem part1761 : scan (.fork 48 deck) 1 6 5 f1761 3 1464 573 = true := by decide +kernel
theorem part1762 : scan (.fork 48 deck) 1 6 5 f1762 3 1564 574 = true := by decide +kernel
theorem part1764 : scan (.fork 48 deck) 1 6 5 f1764 3 1764 576 = true := by decide +kernel
theorem part1765 : scan (.fork 48 deck) 1 6 5 f1765 3 1864 577 = true := by decide +kernel
theorem part1766 : scan (.fork 48 deck) 1 6 5 f1766 3 1964 578 = true := by decide +kernel
theorem part92 : scan (.fork 48 deck) 1 6 6 f92 2 164 56 = true := by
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

theorem part1767 : scan (.fork 48 deck) 1 6 5 f1767 3 174 570 = true := by decide +kernel
theorem part1768 : scan (.fork 48 deck) 1 6 5 f1768 3 274 571 = true := by decide +kernel
theorem part1769 : scan (.fork 48 deck) 1 6 5 f1769 3 374 572 = true := by decide +kernel
theorem part1771 : scan (.fork 48 deck) 1 6 5 f1771 3 574 574 = true := by decide +kernel
theorem part1772 : scan (.fork 48 deck) 1 6 5 f1772 3 674 575 = true := by decide +kernel
theorem part1773 : scan (.fork 48 deck) 1 6 5 f1773 3 774 576 = true := by decide +kernel
theorem part1774 : scan (.fork 48 deck) 1 6 5 f1774 3 874 577 = true := by decide +kernel
theorem part1775 : scan (.fork 48 deck) 1 6 5 f1775 3 974 578 = true := by decide +kernel
theorem part1776 : scan (.fork 48 deck) 1 6 5 f1776 3 1074 579 = true := by decide +kernel
theorem part1777 : scan (.fork 48 deck) 1 6 5 f1777 3 1174 580 = true := by decide +kernel
theorem part1778 : scan (.fork 48 deck) 1 6 5 f1778 3 1274 581 = true := by decide +kernel
theorem part1780 : scan (.fork 48 deck) 1 6 5 f1780 3 1474 583 = true := by decide +kernel
theorem part1781 : scan (.fork 48 deck) 1 6 5 f1781 3 1574 584 = true := by decide +kernel
theorem part1784 : scan (.fork 48 deck) 1 6 5 f1784 3 1874 587 = true := by decide +kernel
theorem part93 : scan (.fork 48 deck) 1 6 6 f93 2 174 57 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1780
  · apply takeCell
    · decide +kernel
    · exact part1781
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1784
  · decide +kernel

theorem part1787 : scan (.fork 48 deck) 1 6 5 f1787 3 284 581 = true := by decide +kernel
theorem part1788 : scan (.fork 48 deck) 1 6 5 f1788 3 384 582 = true := by decide +kernel
theorem part1791 : scan (.fork 48 deck) 1 6 5 f1791 3 684 585 = true := by decide +kernel
theorem part1792 : scan (.fork 48 deck) 1 6 5 f1792 3 784 586 = true := by decide +kernel
theorem part1793 : scan (.fork 48 deck) 1 6 5 f1793 3 884 587 = true := by decide +kernel
theorem part1796 : scan (.fork 48 deck) 1 6 5 f1796 3 1184 590 = true := by decide +kernel
theorem part1797 : scan (.fork 48 deck) 1 6 5 f1797 3 1284 591 = true := by decide +kernel
theorem part1798 : scan (.fork 48 deck) 1 6 5 f1798 3 1384 592 = true := by decide +kernel
theorem part1799 : scan (.fork 48 deck) 1 6 5 f1799 3 1484 593 = true := by decide +kernel
theorem part1802 : scan (.fork 48 deck) 1 6 5 f1802 3 1784 596 = true := by decide +kernel
theorem part1804 : scan (.fork 48 deck) 1 6 5 f1804 3 1984 598 = true := by decide +kernel
theorem part94 : scan (.fork 48 deck) 1 6 6 f94 2 184 58 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1787
  · apply takeCell
    · decide +kernel
    · exact part1788
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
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

theorem part4 : scan (.fork 48 deck) 1 6 7 f4 1 4 4 = true := by
  apply attach
  apply all19
  · decide +kernel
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

theorem part95 : scan (.fork 48 deck) 1 6 6 f95 2 5 50 = true := by decide +kernel
theorem part1825 : scan (.fork 48 deck) 1 6 5 f1825 3 115 511 = true := by decide +kernel
theorem part34696 : scan (.fork 48 deck) 1 6 4 f34696 4 2215 5122 = true := by decide +kernel
theorem part34700 : scan (.fork 48 deck) 1 6 4 f34700 4 6215 5126 = true := by decide +kernel
theorem part34701 : scan (.fork 48 deck) 1 6 4 f34701 4 7215 5127 = true := by decide +kernel
theorem part34704 : scan (.fork 48 deck) 1 6 4 f34704 4 10215 5130 = true := by decide +kernel
theorem part34705 : scan (.fork 48 deck) 1 6 4 f34705 4 11215 5131 = true := by decide +kernel
theorem part34706 : scan (.fork 48 deck) 1 6 4 f34706 4 12215 5132 = true := by decide +kernel
theorem part34709 : scan (.fork 48 deck) 1 6 4 f34709 4 15215 5135 = true := by decide +kernel
theorem part1826 : scan (.fork 48 deck) 1 6 5 f1826 3 215 512 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34696
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34700
  · apply takeCell
    · decide +kernel
    · exact part34701
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34704
  · apply takeCell
    · decide +kernel
    · exact part34705
  · apply takeCell
    · decide +kernel
    · exact part34706
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34709
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1827 : scan (.fork 48 deck) 1 6 5 f1827 3 315 513 = true := by decide +kernel
theorem part1828 : scan (.fork 48 deck) 1 6 5 f1828 3 415 514 = true := by decide +kernel
theorem part1829 : scan (.fork 48 deck) 1 6 5 f1829 3 515 515 = true := by decide +kernel
theorem part34770 : scan (.fork 48 deck) 1 6 4 f34770 4 615 5160 = true := by decide +kernel
theorem part34771 : scan (.fork 48 deck) 1 6 4 f34771 4 1615 5161 = true := by decide +kernel
theorem part34772 : scan (.fork 48 deck) 1 6 4 f34772 4 2615 5162 = true := by decide +kernel
theorem part34773 : scan (.fork 48 deck) 1 6 4 f34773 4 3615 5163 = true := by decide +kernel
theorem part34775 : scan (.fork 48 deck) 1 6 4 f34775 4 5615 5165 = true := by decide +kernel
theorem part34776 : scan (.fork 48 deck) 1 6 4 f34776 4 6615 5166 = true := by decide +kernel
theorem part1830 : scan (.fork 48 deck) 1 6 5 f1830 3 615 516 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part34770
  · apply takeCell
    · decide +kernel
    · exact part34771
  · apply takeCell
    · decide +kernel
    · exact part34772
  · apply takeCell
    · decide +kernel
    · exact part34773
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34775
  · apply takeCell
    · decide +kernel
    · exact part34776
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1831 : scan (.fork 48 deck) 1 6 5 f1831 3 715 517 = true := by decide +kernel
theorem part1832 : scan (.fork 48 deck) 1 6 5 f1832 3 815 518 = true := by decide +kernel
theorem part1833 : scan (.fork 48 deck) 1 6 5 f1833 3 915 519 = true := by decide +kernel
theorem part34847 : scan (.fork 48 deck) 1 6 4 f34847 4 2015 5201 = true := by decide +kernel
theorem part34848 : scan (.fork 48 deck) 1 6 4 f34848 4 3015 5202 = true := by decide +kernel
theorem part34851 : scan (.fork 48 deck) 1 6 4 f34851 4 6015 5205 = true := by decide +kernel
theorem part34852 : scan (.fork 48 deck) 1 6 4 f34852 4 7015 5206 = true := by decide +kernel
theorem part34856 : scan (.fork 48 deck) 1 6 4 f34856 4 11015 5210 = true := by decide +kernel
theorem part34860 : scan (.fork 48 deck) 1 6 4 f34860 4 15015 5214 = true := by decide +kernel
theorem part1834 : scan (.fork 48 deck) 1 6 5 f1834 3 1015 520 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34847
  · apply takeCell
    · decide +kernel
    · exact part34848
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34851
  · apply takeCell
    · decide +kernel
    · exact part34852
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34856
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part34860
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1835 : scan (.fork 48 deck) 1 6 5 f1835 3 1115 521 = true := by decide +kernel
theorem part1836 : scan (.fork 48 deck) 1 6 5 f1836 3 1215 522 = true := by decide +kernel
theorem part1837 : scan (.fork 48 deck) 1 6 5 f1837 3 1315 523 = true := by decide +kernel
theorem part1838 : scan (.fork 48 deck) 1 6 5 f1838 3 1415 524 = true := by decide +kernel
theorem part1839 : scan (.fork 48 deck) 1 6 5 f1839 3 1515 525 = true := by decide +kernel
theorem part1840 : scan (.fork 48 deck) 1 6 5 f1840 3 1615 526 = true := by decide +kernel
theorem part1841 : scan (.fork 48 deck) 1 6 5 f1841 3 1715 527 = true := by decide +kernel
theorem part1842 : scan (.fork 48 deck) 1 6 5 f1842 3 1815 528 = true := by decide +kernel
theorem part96 : scan (.fork 48 deck) 1 6 6 f96 2 15 51 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1825
  · apply takeCell
    · decide +kernel
    · exact part1826
  · apply takeCell
    · decide +kernel
    · exact part1827
  · apply takeCell
    · decide +kernel
    · exact part1828
  · apply takeCell
    · decide +kernel
    · exact part1829
  · apply takeCell
    · decide +kernel
    · exact part1830
  · apply takeCell
    · decide +kernel
    · exact part1831
  · apply takeCell
    · decide +kernel
    · exact part1832
  · apply takeCell
    · decide +kernel
    · exact part1833
  · apply takeCell
    · decide +kernel
    · exact part1834
  · apply takeCell
    · decide +kernel
    · exact part1835
  · apply takeCell
    · decide +kernel
    · exact part1836
  · apply takeCell
    · decide +kernel
    · exact part1837
  · apply takeCell
    · decide +kernel
    · exact part1838
  · apply takeCell
    · decide +kernel
    · exact part1839
  · apply takeCell
    · decide +kernel
    · exact part1840
  · apply takeCell
    · decide +kernel
    · exact part1841
  · apply takeCell
    · decide +kernel
    · exact part1842

theorem part1845 : scan (.fork 48 deck) 1 6 5 f1845 3 225 522 = true := by decide +kernel
theorem part1846 : scan (.fork 48 deck) 1 6 5 f1846 3 325 523 = true := by decide +kernel
theorem part1847 : scan (.fork 48 deck) 1 6 5 f1847 3 425 524 = true := by decide +kernel
theorem part1849 : scan (.fork 48 deck) 1 6 5 f1849 3 625 526 = true := by decide +kernel
theorem part1850 : scan (.fork 48 deck) 1 6 5 f1850 3 725 527 = true := by decide +kernel
theorem part1851 : scan (.fork 48 deck) 1 6 5 f1851 3 825 528 = true := by decide +kernel
theorem part35191 : scan (.fork 48 deck) 1 6 4 f35191 4 3925 5293 = true := by decide +kernel
theorem part35194 : scan (.fork 48 deck) 1 6 4 f35194 4 6925 5296 = true := by decide +kernel
theorem part35195 : scan (.fork 48 deck) 1 6 4 f35195 4 7925 5297 = true := by decide +kernel
theorem part35196 : scan (.fork 48 deck) 1 6 4 f35196 4 8925 5298 = true := by decide +kernel
theorem part35197 : scan (.fork 48 deck) 1 6 4 f35197 4 9925 5299 = true := by decide +kernel
theorem part35200 : scan (.fork 48 deck) 1 6 4 f35200 4 12925 5302 = true := by decide +kernel
theorem part35206 : scan (.fork 48 deck) 1 6 4 f35206 4 18925 5308 = true := by decide +kernel
theorem part1852 : scan (.fork 48 deck) 1 6 5 f1852 3 925 529 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35191
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35194
  · apply takeCell
    · decide +kernel
    · exact part35195
  · apply takeCell
    · decide +kernel
    · exact part35196
  · apply takeCell
    · decide +kernel
    · exact part35197
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35200
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part35206

theorem part1853 : scan (.fork 48 deck) 1 6 5 f1853 3 1025 530 = true := by decide +kernel
theorem part1854 : scan (.fork 48 deck) 1 6 5 f1854 3 1125 531 = true := by decide +kernel
theorem part1855 : scan (.fork 48 deck) 1 6 5 f1855 3 1225 532 = true := by decide +kernel
theorem part1858 : scan (.fork 48 deck) 1 6 5 f1858 3 1525 535 = true := by decide +kernel
theorem part1859 : scan (.fork 48 deck) 1 6 5 f1859 3 1625 536 = true := by decide +kernel
theorem part1860 : scan (.fork 48 deck) 1 6 5 f1860 3 1725 537 = true := by decide +kernel
theorem part97 : scan (.fork 48 deck) 1 6 6 f97 2 25 52 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1845
  · apply takeCell
    · decide +kernel
    · exact part1846
  · apply takeCell
    · decide +kernel
    · exact part1847
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1849
  · apply takeCell
    · decide +kernel
    · exact part1850
  · apply takeCell
    · decide +kernel
    · exact part1851
  · apply takeCell
    · decide +kernel
    · exact part1852
  · apply takeCell
    · decide +kernel
    · exact part1853
  · apply takeCell
    · decide +kernel
    · exact part1854
  · apply takeCell
    · decide +kernel
    · exact part1855
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1858
  · apply takeCell
    · decide +kernel
    · exact part1859
  · apply takeCell
    · decide +kernel
    · exact part1860
  · decide +kernel

theorem part98 : scan (.fork 48 deck) 1 6 6 f98 2 35 53 = true := by decide +kernel
theorem part99 : scan (.fork 48 deck) 1 6 6 f99 2 45 54 = true := by decide +kernel
theorem part1901 : scan (.fork 48 deck) 1 6 5 f1901 3 155 551 = true := by decide +kernel
theorem part1902 : scan (.fork 48 deck) 1 6 5 f1902 3 255 552 = true := by decide +kernel
theorem part1903 : scan (.fork 48 deck) 1 6 5 f1903 3 355 553 = true := by decide +kernel
theorem part1904 : scan (.fork 48 deck) 1 6 5 f1904 3 455 554 = true := by decide +kernel
theorem part1905 : scan (.fork 48 deck) 1 6 5 f1905 3 555 555 = true := by decide +kernel
theorem part1906 : scan (.fork 48 deck) 1 6 5 f1906 3 655 556 = true := by decide +kernel
theorem part1907 : scan (.fork 48 deck) 1 6 5 f1907 3 755 557 = true := by decide +kernel
theorem part1908 : scan (.fork 48 deck) 1 6 5 f1908 3 855 558 = true := by decide +kernel
theorem part1909 : scan (.fork 48 deck) 1 6 5 f1909 3 955 559 = true := by decide +kernel
theorem part1910 : scan (.fork 48 deck) 1 6 5 f1910 3 1055 560 = true := by decide +kernel
theorem part1911 : scan (.fork 48 deck) 1 6 5 f1911 3 1155 561 = true := by decide +kernel
theorem part1913 : scan (.fork 48 deck) 1 6 5 f1913 3 1355 563 = true := by decide +kernel
theorem part1914 : scan (.fork 48 deck) 1 6 5 f1914 3 1455 564 = true := by decide +kernel
theorem part1915 : scan (.fork 48 deck) 1 6 5 f1915 3 1555 565 = true := by decide +kernel
theorem part1917 : scan (.fork 48 deck) 1 6 5 f1917 3 1755 567 = true := by decide +kernel
theorem part1918 : scan (.fork 48 deck) 1 6 5 f1918 3 1855 568 = true := by decide +kernel
theorem part100 : scan (.fork 48 deck) 1 6 6 f100 2 55 55 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1901
  · apply takeCell
    · decide +kernel
    · exact part1902
  · apply takeCell
    · decide +kernel
    · exact part1903
  · apply takeCell
    · decide +kernel
    · exact part1904
  · apply takeCell
    · decide +kernel
    · exact part1905
  · apply takeCell
    · decide +kernel
    · exact part1906
  · apply takeCell
    · decide +kernel
    · exact part1907
  · apply takeCell
    · decide +kernel
    · exact part1908
  · apply takeCell
    · decide +kernel
    · exact part1909
  · apply takeCell
    · decide +kernel
    · exact part1910
  · apply takeCell
    · decide +kernel
    · exact part1911
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1913
  · apply takeCell
    · decide +kernel
    · exact part1914
  · apply takeCell
    · decide +kernel
    · exact part1915
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1917
  · apply takeCell
    · decide +kernel
    · exact part1918

theorem part1921 : scan (.fork 48 deck) 1 6 5 f1921 3 265 562 = true := by decide +kernel
theorem part1922 : scan (.fork 48 deck) 1 6 5 f1922 3 365 563 = true := by decide +kernel
theorem part1923 : scan (.fork 48 deck) 1 6 5 f1923 3 465 564 = true := by decide +kernel
theorem part1924 : scan (.fork 48 deck) 1 6 5 f1924 3 565 565 = true := by decide +kernel
theorem part1925 : scan (.fork 48 deck) 1 6 5 f1925 3 665 566 = true := by decide +kernel
theorem part1926 : scan (.fork 48 deck) 1 6 5 f1926 3 765 567 = true := by decide +kernel
theorem part1927 : scan (.fork 48 deck) 1 6 5 f1927 3 865 568 = true := by decide +kernel
theorem part1928 : scan (.fork 48 deck) 1 6 5 f1928 3 965 569 = true := by decide +kernel
theorem part1929 : scan (.fork 48 deck) 1 6 5 f1929 3 1065 570 = true := by decide +kernel
theorem part1930 : scan (.fork 48 deck) 1 6 5 f1930 3 1165 571 = true := by decide +kernel
theorem part1931 : scan (.fork 48 deck) 1 6 5 f1931 3 1265 572 = true := by decide +kernel
theorem part1932 : scan (.fork 48 deck) 1 6 5 f1932 3 1365 573 = true := by decide +kernel
theorem part1933 : scan (.fork 48 deck) 1 6 5 f1933 3 1465 574 = true := by decide +kernel
theorem part1934 : scan (.fork 48 deck) 1 6 5 f1934 3 1565 575 = true := by decide +kernel
theorem part1935 : scan (.fork 48 deck) 1 6 5 f1935 3 1665 576 = true := by decide +kernel
theorem part101 : scan (.fork 48 deck) 1 6 6 f101 2 65 56 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1921
  · apply takeCell
    · decide +kernel
    · exact part1922
  · apply takeCell
    · decide +kernel
    · exact part1923
  · apply takeCell
    · decide +kernel
    · exact part1924
  · apply takeCell
    · decide +kernel
    · exact part1925
  · apply takeCell
    · decide +kernel
    · exact part1926
  · apply takeCell
    · decide +kernel
    · exact part1927
  · apply takeCell
    · decide +kernel
    · exact part1928
  · apply takeCell
    · decide +kernel
    · exact part1929
  · apply takeCell
    · decide +kernel
    · exact part1930
  · apply takeCell
    · decide +kernel
    · exact part1931
  · apply takeCell
    · decide +kernel
    · exact part1932
  · apply takeCell
    · decide +kernel
    · exact part1933
  · apply takeCell
    · decide +kernel
    · exact part1934
  · apply takeCell
    · decide +kernel
    · exact part1935
  · decide +kernel
  · decide +kernel

theorem part36822 : scan (.fork 48 deck) 1 6 4 f36822 4 75 5700 = true := by decide +kernel
theorem part36823 : scan (.fork 48 deck) 1 6 4 f36823 4 1075 5701 = true := by decide +kernel
theorem part36827 : scan (.fork 48 deck) 1 6 4 f36827 4 5075 5705 = true := by decide +kernel
theorem part36831 : scan (.fork 48 deck) 1 6 4 f36831 4 9075 5709 = true := by decide +kernel
theorem part36839 : scan (.fork 48 deck) 1 6 4 f36839 4 17075 5717 = true := by decide +kernel
theorem part36840 : scan (.fork 48 deck) 1 6 4 f36840 4 18075 5718 = true := by decide +kernel
theorem part1938 : scan (.fork 48 deck) 1 6 5 f1938 3 75 570 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part36822
  · apply takeCell
    · decide +kernel
    · exact part36823
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36827
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36831
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36839
  · apply takeCell
    · decide +kernel
    · exact part36840

theorem part1939 : scan (.fork 48 deck) 1 6 5 f1939 3 175 571 = true := by decide +kernel
theorem part1940 : scan (.fork 48 deck) 1 6 5 f1940 3 275 572 = true := by decide +kernel
theorem part1941 : scan (.fork 48 deck) 1 6 5 f1941 3 375 573 = true := by decide +kernel
theorem part1942 : scan (.fork 48 deck) 1 6 5 f1942 3 475 574 = true := by decide +kernel
theorem part1943 : scan (.fork 48 deck) 1 6 5 f1943 3 575 575 = true := by decide +kernel
theorem part36941 : scan (.fork 48 deck) 1 6 4 f36941 4 5675 5765 = true := by decide +kernel
theorem part36943 : scan (.fork 48 deck) 1 6 4 f36943 4 7675 5767 = true := by decide +kernel
theorem part36944 : scan (.fork 48 deck) 1 6 4 f36944 4 8675 5768 = true := by decide +kernel
theorem part36945 : scan (.fork 48 deck) 1 6 4 f36945 4 9675 5769 = true := by decide +kernel
theorem part36948 : scan (.fork 48 deck) 1 6 4 f36948 4 12675 5772 = true := by decide +kernel
theorem part1944 : scan (.fork 48 deck) 1 6 5 f1944 3 675 576 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36941
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36943
  · apply takeCell
    · decide +kernel
    · exact part36944
  · apply takeCell
    · decide +kernel
    · exact part36945
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part36948
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1945 : scan (.fork 48 deck) 1 6 5 f1945 3 775 577 = true := by decide +kernel
theorem part1946 : scan (.fork 48 deck) 1 6 5 f1946 3 875 578 = true := by decide +kernel
theorem part37000 : scan (.fork 48 deck) 1 6 4 f37000 4 7975 5797 = true := by decide +kernel
theorem part37001 : scan (.fork 48 deck) 1 6 4 f37001 4 8975 5798 = true := by decide +kernel
theorem part37002 : scan (.fork 48 deck) 1 6 4 f37002 4 9975 5799 = true := by decide +kernel
theorem part37003 : scan (.fork 48 deck) 1 6 4 f37003 4 10975 5800 = true := by decide +kernel
theorem part37004 : scan (.fork 48 deck) 1 6 4 f37004 4 11975 5801 = true := by decide +kernel
theorem part37006 : scan (.fork 48 deck) 1 6 4 f37006 4 13975 5803 = true := by decide +kernel
theorem part37007 : scan (.fork 48 deck) 1 6 4 f37007 4 14975 5804 = true := by decide +kernel
theorem part37008 : scan (.fork 48 deck) 1 6 4 f37008 4 15975 5805 = true := by decide +kernel
theorem part37009 : scan (.fork 48 deck) 1 6 4 f37009 4 16975 5806 = true := by decide +kernel
theorem part1947 : scan (.fork 48 deck) 1 6 5 f1947 3 975 579 = true := by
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
    · exact part37000
  · apply takeCell
    · decide +kernel
    · exact part37001
  · apply takeCell
    · decide +kernel
    · exact part37002
  · apply takeCell
    · decide +kernel
    · exact part37003
  · apply takeCell
    · decide +kernel
    · exact part37004
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37006
  · apply takeCell
    · decide +kernel
    · exact part37007
  · apply takeCell
    · decide +kernel
    · exact part37008
  · apply takeCell
    · decide +kernel
    · exact part37009
  · decide +kernel
  · decide +kernel

theorem part37021 : scan (.fork 48 deck) 1 6 4 f37021 4 10075 5809 = true := by decide +kernel
theorem part37023 : scan (.fork 48 deck) 1 6 4 f37023 4 12075 5811 = true := by decide +kernel
theorem part37024 : scan (.fork 48 deck) 1 6 4 f37024 4 13075 5812 = true := by decide +kernel
theorem part37025 : scan (.fork 48 deck) 1 6 4 f37025 4 14075 5813 = true := by decide +kernel
theorem part37028 : scan (.fork 48 deck) 1 6 4 f37028 4 17075 5816 = true := by decide +kernel
theorem part1948 : scan (.fork 48 deck) 1 6 5 f1948 3 1075 580 = true := by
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
    · exact part37021
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37023
  · apply takeCell
    · decide +kernel
    · exact part37024
  · apply takeCell
    · decide +kernel
    · exact part37025
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37028
  · decide +kernel
  · decide +kernel

theorem part102 : scan (.fork 48 deck) 1 6 6 f102 2 75 57 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1938
  · apply takeCell
    · decide +kernel
    · exact part1939
  · apply takeCell
    · decide +kernel
    · exact part1940
  · apply takeCell
    · decide +kernel
    · exact part1941
  · apply takeCell
    · decide +kernel
    · exact part1942
  · apply takeCell
    · decide +kernel
    · exact part1943
  · apply takeCell
    · decide +kernel
    · exact part1944
  · apply takeCell
    · decide +kernel
    · exact part1945
  · apply takeCell
    · decide +kernel
    · exact part1946
  · apply takeCell
    · decide +kernel
    · exact part1947
  · apply takeCell
    · decide +kernel
    · exact part1948
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1960 : scan (.fork 48 deck) 1 6 5 f1960 3 385 583 = true := by decide +kernel
theorem part1961 : scan (.fork 48 deck) 1 6 5 f1961 3 485 584 = true := by decide +kernel
theorem part1963 : scan (.fork 48 deck) 1 6 5 f1963 3 685 586 = true := by decide +kernel
theorem part1964 : scan (.fork 48 deck) 1 6 5 f1964 3 785 587 = true := by decide +kernel
theorem part1965 : scan (.fork 48 deck) 1 6 5 f1965 3 885 588 = true := by decide +kernel
theorem part1968 : scan (.fork 48 deck) 1 6 5 f1968 3 1185 591 = true := by decide +kernel
theorem part103 : scan (.fork 48 deck) 1 6 6 f103 2 85 58 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1960
  · apply takeCell
    · decide +kernel
    · exact part1961
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1963
  · apply takeCell
    · decide +kernel
    · exact part1964
  · apply takeCell
    · decide +kernel
    · exact part1965
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1968
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1979 : scan (.fork 48 deck) 1 6 5 f1979 3 395 593 = true := by decide +kernel
theorem part1980 : scan (.fork 48 deck) 1 6 5 f1980 3 495 594 = true := by decide +kernel
theorem part37640 : scan (.fork 48 deck) 1 6 4 f37640 4 1595 5951 = true := by decide +kernel
theorem part37644 : scan (.fork 48 deck) 1 6 4 f37644 4 5595 5955 = true := by decide +kernel
theorem part37645 : scan (.fork 48 deck) 1 6 4 f37645 4 6595 5956 = true := by decide +kernel
theorem part37648 : scan (.fork 48 deck) 1 6 4 f37648 4 9595 5959 = true := by decide +kernel
theorem part37649 : scan (.fork 48 deck) 1 6 4 f37649 4 10595 5960 = true := by decide +kernel
theorem part37657 : scan (.fork 48 deck) 1 6 4 f37657 4 18595 5968 = true := by decide +kernel
theorem part1981 : scan (.fork 48 deck) 1 6 5 f1981 3 595 595 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37640
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37644
  · apply takeCell
    · decide +kernel
    · exact part37645
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37648
  · apply takeCell
    · decide +kernel
    · exact part37649
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37657

theorem part1982 : scan (.fork 48 deck) 1 6 5 f1982 3 695 596 = true := by decide +kernel
theorem part1983 : scan (.fork 48 deck) 1 6 5 f1983 3 795 597 = true := by decide +kernel
theorem part1984 : scan (.fork 48 deck) 1 6 5 f1984 3 895 598 = true := by decide +kernel
theorem part37718 : scan (.fork 48 deck) 1 6 4 f37718 4 3995 5993 = true := by decide +kernel
theorem part37720 : scan (.fork 48 deck) 1 6 4 f37720 4 5995 5995 = true := by decide +kernel
theorem part37724 : scan (.fork 48 deck) 1 6 4 f37724 4 9995 5999 = true := by decide +kernel
theorem part37725 : scan (.fork 48 deck) 1 6 4 f37725 4 10995 6000 = true := by decide +kernel
theorem part1985 : scan (.fork 48 deck) 1 6 5 f1985 3 995 599 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37718
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37720
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part37724
  · apply takeCell
    · decide +kernel
    · exact part37725
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1986 : scan (.fork 48 deck) 1 6 5 f1986 3 1095 600 = true := by decide +kernel
theorem part1987 : scan (.fork 48 deck) 1 6 5 f1987 3 1195 601 = true := by decide +kernel
theorem part1989 : scan (.fork 48 deck) 1 6 5 f1989 3 1395 603 = true := by decide +kernel
theorem part1990 : scan (.fork 48 deck) 1 6 5 f1990 3 1495 604 = true := by decide +kernel
theorem part1991 : scan (.fork 48 deck) 1 6 5 f1991 3 1595 605 = true := by decide +kernel
theorem part1993 : scan (.fork 48 deck) 1 6 5 f1993 3 1795 607 = true := by decide +kernel
theorem part1994 : scan (.fork 48 deck) 1 6 5 f1994 3 1895 608 = true := by decide +kernel
theorem part104 : scan (.fork 48 deck) 1 6 6 f104 2 95 59 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1979
  · apply takeCell
    · decide +kernel
    · exact part1980
  · apply takeCell
    · decide +kernel
    · exact part1981
  · apply takeCell
    · decide +kernel
    · exact part1982
  · apply takeCell
    · decide +kernel
    · exact part1983
  · apply takeCell
    · decide +kernel
    · exact part1984
  · apply takeCell
    · decide +kernel
    · exact part1985
  · apply takeCell
    · decide +kernel
    · exact part1986
  · apply takeCell
    · decide +kernel
    · exact part1987
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1989
  · apply takeCell
    · decide +kernel
    · exact part1990
  · apply takeCell
    · decide +kernel
    · exact part1991
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1993
  · apply takeCell
    · decide +kernel
    · exact part1994

theorem part1996 : scan (.fork 48 deck) 1 6 5 f1996 3 205 601 = true := by decide +kernel
theorem part1997 : scan (.fork 48 deck) 1 6 5 f1997 3 305 602 = true := by decide +kernel
theorem part2000 : scan (.fork 48 deck) 1 6 5 f2000 3 605 605 = true := by decide +kernel
theorem part2001 : scan (.fork 48 deck) 1 6 5 f2001 3 705 606 = true := by decide +kernel
theorem part2002 : scan (.fork 48 deck) 1 6 5 f2002 3 805 607 = true := by decide +kernel
theorem part2004 : scan (.fork 48 deck) 1 6 5 f2004 3 1005 609 = true := by decide +kernel
theorem part2005 : scan (.fork 48 deck) 1 6 5 f2005 3 1105 610 = true := by decide +kernel
theorem part105 : scan (.fork 48 deck) 1 6 6 f105 2 105 60 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1996
  · apply takeCell
    · decide +kernel
    · exact part1997
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2000
  · apply takeCell
    · decide +kernel
    · exact part2001
  · apply takeCell
    · decide +kernel
    · exact part2002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2004
  · apply takeCell
    · decide +kernel
    · exact part2005
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106 : scan (.fork 48 deck) 1 6 6 f106 2 115 61 = true := by decide +kernel
theorem part107 : scan (.fork 48 deck) 1 6 6 f107 2 125 62 = true := by decide +kernel
theorem part108 : scan (.fork 48 deck) 1 6 6 f108 2 135 63 = true := by decide +kernel
theorem part2072 : scan (.fork 48 deck) 1 6 5 f2072 3 245 641 = true := by decide +kernel
theorem part2073 : scan (.fork 48 deck) 1 6 5 f2073 3 345 642 = true := by decide +kernel
theorem part2074 : scan (.fork 48 deck) 1 6 5 f2074 3 445 643 = true := by decide +kernel
theorem part2077 : scan (.fork 48 deck) 1 6 5 f2077 3 745 646 = true := by decide +kernel
theorem part2078 : scan (.fork 48 deck) 1 6 5 f2078 3 845 647 = true := by decide +kernel
theorem part2080 : scan (.fork 48 deck) 1 6 5 f2080 3 1045 649 = true := by decide +kernel
theorem part2081 : scan (.fork 48 deck) 1 6 5 f2081 3 1145 650 = true := by decide +kernel
theorem part2082 : scan (.fork 48 deck) 1 6 5 f2082 3 1245 651 = true := by decide +kernel
theorem part2083 : scan (.fork 48 deck) 1 6 5 f2083 3 1345 652 = true := by decide +kernel
theorem part2085 : scan (.fork 48 deck) 1 6 5 f2085 3 1545 654 = true := by decide +kernel
theorem part2086 : scan (.fork 48 deck) 1 6 5 f2086 3 1645 655 = true := by decide +kernel
theorem part2087 : scan (.fork 48 deck) 1 6 5 f2087 3 1745 656 = true := by decide +kernel
theorem part2088 : scan (.fork 48 deck) 1 6 5 f2088 3 1845 657 = true := by decide +kernel
theorem part2089 : scan (.fork 48 deck) 1 6 5 f2089 3 1945 658 = true := by decide +kernel
theorem part109 : scan (.fork 48 deck) 1 6 6 f109 2 145 64 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2072
  · apply takeCell
    · decide +kernel
    · exact part2073
  · apply takeCell
    · decide +kernel
    · exact part2074
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2077
  · apply takeCell
    · decide +kernel
    · exact part2078
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2080
  · apply takeCell
    · decide +kernel
    · exact part2081
  · apply takeCell
    · decide +kernel
    · exact part2082
  · apply takeCell
    · decide +kernel
    · exact part2083
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2085
  · apply takeCell
    · decide +kernel
    · exact part2086
  · apply takeCell
    · decide +kernel
    · exact part2087
  · apply takeCell
    · decide +kernel
    · exact part2088
  · apply takeCell
    · decide +kernel
    · exact part2089

theorem part110 : scan (.fork 48 deck) 1 6 6 f110 2 155 65 = true := by decide +kernel
theorem part2145 : scan (.fork 48 deck) 1 6 5 f2145 3 1875 687 = true := by decide +kernel
theorem part2146 : scan (.fork 48 deck) 1 6 5 f2146 3 1975 688 = true := by decide +kernel
theorem part112 : scan (.fork 48 deck) 1 6 6 f112 2 175 67 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2145
  · apply takeCell
    · decide +kernel
    · exact part2146

theorem part5 : scan (.fork 48 deck) 1 6 7 f5 1 5 5 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part95
  · apply takeCell
    · decide +kernel
    · exact part96
  · apply takeCell
    · decide +kernel
    · exact part97
  · apply takeCell
    · decide +kernel
    · exact part98
  · apply takeCell
    · decide +kernel
    · exact part99
  · apply takeCell
    · decide +kernel
    · exact part100
  · apply takeCell
    · decide +kernel
    · exact part101
  · apply takeCell
    · decide +kernel
    · exact part102
  · apply takeCell
    · decide +kernel
    · exact part103
  · apply takeCell
    · decide +kernel
    · exact part104
  · apply takeCell
    · decide +kernel
    · exact part105
  · apply takeCell
    · decide +kernel
    · exact part106
  · apply takeCell
    · decide +kernel
    · exact part107
  · apply takeCell
    · decide +kernel
    · exact part108
  · apply takeCell
    · decide +kernel
    · exact part109
  · apply takeCell
    · decide +kernel
    · exact part110
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part112
  · decide +kernel

theorem part114 : scan (.fork 48 deck) 1 6 6 f114 2 6 60 = true := by decide +kernel
theorem part2206 : scan (.fork 48 deck) 1 6 5 f2206 3 226 622 = true := by decide +kernel
theorem part2207 : scan (.fork 48 deck) 1 6 5 f2207 3 326 623 = true := by decide +kernel
theorem part2208 : scan (.fork 48 deck) 1 6 5 f2208 3 426 624 = true := by decide +kernel
theorem part2210 : scan (.fork 48 deck) 1 6 5 f2210 3 626 626 = true := by decide +kernel
theorem part2211 : scan (.fork 48 deck) 1 6 5 f2211 3 726 627 = true := by decide +kernel
theorem part2212 : scan (.fork 48 deck) 1 6 5 f2212 3 826 628 = true := by decide +kernel
theorem part2216 : scan (.fork 48 deck) 1 6 5 f2216 3 1226 632 = true := by decide +kernel
theorem part2220 : scan (.fork 48 deck) 1 6 5 f2220 3 1626 636 = true := by decide +kernel
theorem part116 : scan (.fork 48 deck) 1 6 6 f116 2 26 62 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2206
  · apply takeCell
    · decide +kernel
    · exact part2207
  · apply takeCell
    · decide +kernel
    · exact part2208
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2210
  · apply takeCell
    · decide +kernel
    · exact part2211
  · apply takeCell
    · decide +kernel
    · exact part2212
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2216
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2220
  · decide +kernel
  · decide +kernel

theorem part2223 : scan (.fork 48 deck) 1 6 5 f2223 3 36 630 = true := by decide +kernel
theorem part2226 : scan (.fork 48 deck) 1 6 5 f2226 3 336 633 = true := by decide +kernel
theorem part2227 : scan (.fork 48 deck) 1 6 5 f2227 3 436 634 = true := by decide +kernel
theorem part2228 : scan (.fork 48 deck) 1 6 5 f2228 3 536 635 = true := by decide +kernel
theorem part2230 : scan (.fork 48 deck) 1 6 5 f2230 3 736 637 = true := by decide +kernel
theorem part2231 : scan (.fork 48 deck) 1 6 5 f2231 3 836 638 = true := by decide +kernel
theorem part2232 : scan (.fork 48 deck) 1 6 5 f2232 3 936 639 = true := by decide +kernel
theorem part2234 : scan (.fork 48 deck) 1 6 5 f2234 3 1136 641 = true := by decide +kernel
theorem part2235 : scan (.fork 48 deck) 1 6 5 f2235 3 1236 642 = true := by decide +kernel
theorem part2236 : scan (.fork 48 deck) 1 6 5 f2236 3 1336 643 = true := by decide +kernel
theorem part2239 : scan (.fork 48 deck) 1 6 5 f2239 3 1636 646 = true := by decide +kernel
theorem part2240 : scan (.fork 48 deck) 1 6 5 f2240 3 1736 647 = true := by decide +kernel
theorem part117 : scan (.fork 48 deck) 1 6 6 f117 2 36 63 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2223
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2226
  · apply takeCell
    · decide +kernel
    · exact part2227
  · apply takeCell
    · decide +kernel
    · exact part2228
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2230
  · apply takeCell
    · decide +kernel
    · exact part2231
  · apply takeCell
    · decide +kernel
    · exact part2232
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2234
  · apply takeCell
    · decide +kernel
    · exact part2235
  · apply takeCell
    · decide +kernel
    · exact part2236
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2239
  · apply takeCell
    · decide +kernel
    · exact part2240
  · decide +kernel

theorem part2270 : scan (.fork 48 deck) 1 6 5 f2270 3 956 659 = true := by decide +kernel
theorem part2271 : scan (.fork 48 deck) 1 6 5 f2271 3 1056 660 = true := by decide +kernel
theorem part2272 : scan (.fork 48 deck) 1 6 5 f2272 3 1156 661 = true := by decide +kernel
theorem part2273 : scan (.fork 48 deck) 1 6 5 f2273 3 1256 662 = true := by decide +kernel
theorem part2274 : scan (.fork 48 deck) 1 6 5 f2274 3 1356 663 = true := by decide +kernel
theorem part2275 : scan (.fork 48 deck) 1 6 5 f2275 3 1456 664 = true := by decide +kernel
theorem part2276 : scan (.fork 48 deck) 1 6 5 f2276 3 1556 665 = true := by decide +kernel
theorem part2277 : scan (.fork 48 deck) 1 6 5 f2277 3 1656 666 = true := by decide +kernel
theorem part2278 : scan (.fork 48 deck) 1 6 5 f2278 3 1756 667 = true := by decide +kernel
theorem part2279 : scan (.fork 48 deck) 1 6 5 f2279 3 1856 668 = true := by decide +kernel
theorem part119 : scan (.fork 48 deck) 1 6 6 f119 2 56 65 = true := by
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
    · exact part2270
  · apply takeCell
    · decide +kernel
    · exact part2271
  · apply takeCell
    · decide +kernel
    · exact part2272
  · apply takeCell
    · decide +kernel
    · exact part2273
  · apply takeCell
    · decide +kernel
    · exact part2274
  · apply takeCell
    · decide +kernel
    · exact part2275
  · apply takeCell
    · decide +kernel
    · exact part2276
  · apply takeCell
    · decide +kernel
    · exact part2277
  · apply takeCell
    · decide +kernel
    · exact part2278
  · apply takeCell
    · decide +kernel
    · exact part2279

theorem part2280 : scan (.fork 48 deck) 1 6 5 f2280 3 66 660 = true := by decide +kernel
theorem part2281 : scan (.fork 48 deck) 1 6 5 f2281 3 166 661 = true := by decide +kernel
theorem part2282 : scan (.fork 48 deck) 1 6 5 f2282 3 266 662 = true := by decide +kernel
theorem part43380 : scan (.fork 48 deck) 1 6 4 f43380 4 3366 6633 = true := by decide +kernel
theorem part43381 : scan (.fork 48 deck) 1 6 4 f43381 4 4366 6634 = true := by decide +kernel
theorem part43382 : scan (.fork 48 deck) 1 6 4 f43382 4 5366 6635 = true := by decide +kernel
theorem part43383 : scan (.fork 48 deck) 1 6 4 f43383 4 6366 6636 = true := by decide +kernel
theorem part43384 : scan (.fork 48 deck) 1 6 4 f43384 4 7366 6637 = true := by decide +kernel
theorem part43385 : scan (.fork 48 deck) 1 6 4 f43385 4 8366 6638 = true := by decide +kernel
theorem part43386 : scan (.fork 48 deck) 1 6 4 f43386 4 9366 6639 = true := by decide +kernel
theorem part43388 : scan (.fork 48 deck) 1 6 4 f43388 4 11366 6641 = true := by decide +kernel
theorem part2283 : scan (.fork 48 deck) 1 6 5 f2283 3 366 663 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43380
  · apply takeCell
    · decide +kernel
    · exact part43381
  · apply takeCell
    · decide +kernel
    · exact part43382
  · apply takeCell
    · decide +kernel
    · exact part43383
  · apply takeCell
    · decide +kernel
    · exact part43384
  · apply takeCell
    · decide +kernel
    · exact part43385
  · apply takeCell
    · decide +kernel
    · exact part43386
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43388
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2284 : scan (.fork 48 deck) 1 6 5 f2284 3 466 664 = true := by decide +kernel
theorem part2285 : scan (.fork 48 deck) 1 6 5 f2285 3 566 665 = true := by decide +kernel
theorem part2286 : scan (.fork 48 deck) 1 6 5 f2286 3 666 666 = true := by decide +kernel
theorem part2287 : scan (.fork 48 deck) 1 6 5 f2287 3 766 667 = true := by decide +kernel
theorem part2289 : scan (.fork 48 deck) 1 6 5 f2289 3 966 669 = true := by decide +kernel
theorem part2290 : scan (.fork 48 deck) 1 6 5 f2290 3 1066 670 = true := by decide +kernel
theorem part120 : scan (.fork 48 deck) 1 6 6 f120 2 66 66 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2280
  · apply takeCell
    · decide +kernel
    · exact part2281
  · apply takeCell
    · decide +kernel
    · exact part2282
  · apply takeCell
    · decide +kernel
    · exact part2283
  · apply takeCell
    · decide +kernel
    · exact part2284
  · apply takeCell
    · decide +kernel
    · exact part2285
  · apply takeCell
    · decide +kernel
    · exact part2286
  · apply takeCell
    · decide +kernel
    · exact part2287
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2289
  · apply takeCell
    · decide +kernel
    · exact part2290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2299 : scan (.fork 48 deck) 1 6 5 f2299 3 76 670 = true := by decide +kernel
theorem part2300 : scan (.fork 48 deck) 1 6 5 f2300 3 176 671 = true := by decide +kernel
theorem part2304 : scan (.fork 48 deck) 1 6 5 f2304 3 576 675 = true := by decide +kernel
theorem part2307 : scan (.fork 48 deck) 1 6 5 f2307 3 876 678 = true := by decide +kernel
theorem part2308 : scan (.fork 48 deck) 1 6 5 f2308 3 976 679 = true := by decide +kernel
theorem part2309 : scan (.fork 48 deck) 1 6 5 f2309 3 1076 680 = true := by decide +kernel
theorem part121 : scan (.fork 48 deck) 1 6 6 f121 2 76 67 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2299
  · apply takeCell
    · decide +kernel
    · exact part2300
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2304
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2307
  · apply takeCell
    · decide +kernel
    · exact part2308
  · apply takeCell
    · decide +kernel
    · exact part2309
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2320 : scan (.fork 48 deck) 1 6 5 f2320 3 286 682 = true := by decide +kernel
theorem part44101 : scan (.fork 48 deck) 1 6 4 f44101 4 2386 6832 = true := by decide +kernel
theorem part44102 : scan (.fork 48 deck) 1 6 4 f44102 4 3386 6833 = true := by decide +kernel
theorem part44103 : scan (.fork 48 deck) 1 6 4 f44103 4 4386 6834 = true := by decide +kernel
theorem part44104 : scan (.fork 48 deck) 1 6 4 f44104 4 5386 6835 = true := by decide +kernel
theorem part44105 : scan (.fork 48 deck) 1 6 4 f44105 4 6386 6836 = true := by decide +kernel
theorem part44106 : scan (.fork 48 deck) 1 6 4 f44106 4 7386 6837 = true := by decide +kernel
theorem part44107 : scan (.fork 48 deck) 1 6 4 f44107 4 8386 6838 = true := by decide +kernel
theorem part2321 : scan (.fork 48 deck) 1 6 5 f2321 3 386 683 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44101
  · apply takeCell
    · decide +kernel
    · exact part44102
  · apply takeCell
    · decide +kernel
    · exact part44103
  · apply takeCell
    · decide +kernel
    · exact part44104
  · apply takeCell
    · decide +kernel
    · exact part44105
  · apply takeCell
    · decide +kernel
    · exact part44106
  · apply takeCell
    · decide +kernel
    · exact part44107
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2322 : scan (.fork 48 deck) 1 6 5 f2322 3 486 684 = true := by decide +kernel
theorem part2323 : scan (.fork 48 deck) 1 6 5 f2323 3 586 685 = true := by decide +kernel
theorem part2324 : scan (.fork 48 deck) 1 6 5 f2324 3 686 686 = true := by decide +kernel
theorem part44180 : scan (.fork 48 deck) 1 6 4 f44180 4 5786 6875 = true := by decide +kernel
theorem part44181 : scan (.fork 48 deck) 1 6 4 f44181 4 6786 6876 = true := by decide +kernel
theorem part44182 : scan (.fork 48 deck) 1 6 4 f44182 4 7786 6877 = true := by decide +kernel
theorem part44184 : scan (.fork 48 deck) 1 6 4 f44184 4 9786 6879 = true := by decide +kernel
theorem part44187 : scan (.fork 48 deck) 1 6 4 f44187 4 12786 6882 = true := by decide +kernel
theorem part44188 : scan (.fork 48 deck) 1 6 4 f44188 4 13786 6883 = true := by decide +kernel
theorem part44189 : scan (.fork 48 deck) 1 6 4 f44189 4 14786 6884 = true := by decide +kernel
theorem part2325 : scan (.fork 48 deck) 1 6 5 f2325 3 786 687 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44180
  · apply takeCell
    · decide +kernel
    · exact part44181
  · apply takeCell
    · decide +kernel
    · exact part44182
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44184
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44187
  · apply takeCell
    · decide +kernel
    · exact part44188
  · apply takeCell
    · decide +kernel
    · exact part44189
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2326 : scan (.fork 48 deck) 1 6 5 f2326 3 886 688 = true := by decide +kernel
theorem part2327 : scan (.fork 48 deck) 1 6 5 f2327 3 986 689 = true := by decide +kernel
theorem part2328 : scan (.fork 48 deck) 1 6 5 f2328 3 1086 690 = true := by decide +kernel
theorem part2329 : scan (.fork 48 deck) 1 6 5 f2329 3 1186 691 = true := by decide +kernel
theorem part122 : scan (.fork 48 deck) 1 6 6 f122 2 86 68 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2320
  · apply takeCell
    · decide +kernel
    · exact part2321
  · apply takeCell
    · decide +kernel
    · exact part2322
  · apply takeCell
    · decide +kernel
    · exact part2323
  · apply takeCell
    · decide +kernel
    · exact part2324
  · apply takeCell
    · decide +kernel
    · exact part2325
  · apply takeCell
    · decide +kernel
    · exact part2326
  · apply takeCell
    · decide +kernel
    · exact part2327
  · apply takeCell
    · decide +kernel
    · exact part2328
  · apply takeCell
    · decide +kernel
    · exact part2329
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2339 : scan (.fork 48 deck) 1 6 5 f2339 3 296 692 = true := by decide +kernel
theorem part2340 : scan (.fork 48 deck) 1 6 5 f2340 3 396 693 = true := by decide +kernel
theorem part2342 : scan (.fork 48 deck) 1 6 5 f2342 3 596 695 = true := by decide +kernel
theorem part2343 : scan (.fork 48 deck) 1 6 5 f2343 3 696 696 = true := by decide +kernel
theorem part2344 : scan (.fork 48 deck) 1 6 5 f2344 3 796 697 = true := by decide +kernel
theorem part2345 : scan (.fork 48 deck) 1 6 5 f2345 3 896 698 = true := by decide +kernel
theorem part2346 : scan (.fork 48 deck) 1 6 5 f2346 3 996 699 = true := by decide +kernel
theorem part2349 : scan (.fork 48 deck) 1 6 5 f2349 3 1296 702 = true := by decide +kernel
theorem part123 : scan (.fork 48 deck) 1 6 6 f123 2 96 69 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2339
  · apply takeCell
    · decide +kernel
    · exact part2340
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2342
  · apply takeCell
    · decide +kernel
    · exact part2343
  · apply takeCell
    · decide +kernel
    · exact part2344
  · apply takeCell
    · decide +kernel
    · exact part2345
  · apply takeCell
    · decide +kernel
    · exact part2346
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2349
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2359 : scan (.fork 48 deck) 1 6 5 f2359 3 406 703 = true := by decide +kernel
theorem part2360 : scan (.fork 48 deck) 1 6 5 f2360 3 506 704 = true := by decide +kernel
theorem part2361 : scan (.fork 48 deck) 1 6 5 f2361 3 606 705 = true := by decide +kernel
theorem part2362 : scan (.fork 48 deck) 1 6 5 f2362 3 706 706 = true := by decide +kernel
theorem part2363 : scan (.fork 48 deck) 1 6 5 f2363 3 806 707 = true := by decide +kernel
theorem part2364 : scan (.fork 48 deck) 1 6 5 f2364 3 906 708 = true := by decide +kernel
theorem part2365 : scan (.fork 48 deck) 1 6 5 f2365 3 1006 709 = true := by decide +kernel
theorem part2366 : scan (.fork 48 deck) 1 6 5 f2366 3 1106 710 = true := by decide +kernel
theorem part44973 : scan (.fork 48 deck) 1 6 4 f44973 4 1206 7110 = true := by decide +kernel
theorem part44982 : scan (.fork 48 deck) 1 6 4 f44982 4 10206 7119 = true := by decide +kernel
theorem part44983 : scan (.fork 48 deck) 1 6 4 f44983 4 11206 7120 = true := by decide +kernel
theorem part44984 : scan (.fork 48 deck) 1 6 4 f44984 4 12206 7121 = true := by decide +kernel
theorem part44985 : scan (.fork 48 deck) 1 6 4 f44985 4 13206 7122 = true := by decide +kernel
theorem part44986 : scan (.fork 48 deck) 1 6 4 f44986 4 14206 7123 = true := by decide +kernel
theorem part44988 : scan (.fork 48 deck) 1 6 4 f44988 4 16206 7125 = true := by decide +kernel
theorem part44989 : scan (.fork 48 deck) 1 6 4 f44989 4 17206 7126 = true := by decide +kernel
theorem part44990 : scan (.fork 48 deck) 1 6 4 f44990 4 18206 7127 = true := by decide +kernel
theorem part2367 : scan (.fork 48 deck) 1 6 5 f2367 3 1206 711 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part44973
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
    · exact part44982
  · apply takeCell
    · decide +kernel
    · exact part44983
  · apply takeCell
    · decide +kernel
    · exact part44984
  · apply takeCell
    · decide +kernel
    · exact part44985
  · apply takeCell
    · decide +kernel
    · exact part44986
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44988
  · apply takeCell
    · decide +kernel
    · exact part44989
  · apply takeCell
    · decide +kernel
    · exact part44990
  · decide +kernel

theorem part2368 : scan (.fork 48 deck) 1 6 5 f2368 3 1306 712 = true := by decide +kernel
theorem part2369 : scan (.fork 48 deck) 1 6 5 f2369 3 1406 713 = true := by decide +kernel
theorem part2370 : scan (.fork 48 deck) 1 6 5 f2370 3 1506 714 = true := by decide +kernel
theorem part2372 : scan (.fork 48 deck) 1 6 5 f2372 3 1706 716 = true := by decide +kernel
theorem part2373 : scan (.fork 48 deck) 1 6 5 f2373 3 1806 717 = true := by decide +kernel
theorem part2374 : scan (.fork 48 deck) 1 6 5 f2374 3 1906 718 = true := by decide +kernel
theorem part124 : scan (.fork 48 deck) 1 6 6 f124 2 106 70 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2359
  · apply takeCell
    · decide +kernel
    · exact part2360
  · apply takeCell
    · decide +kernel
    · exact part2361
  · apply takeCell
    · decide +kernel
    · exact part2362
  · apply takeCell
    · decide +kernel
    · exact part2363
  · apply takeCell
    · decide +kernel
    · exact part2364
  · apply takeCell
    · decide +kernel
    · exact part2365
  · apply takeCell
    · decide +kernel
    · exact part2366
  · apply takeCell
    · decide +kernel
    · exact part2367
  · apply takeCell
    · decide +kernel
    · exact part2368
  · apply takeCell
    · decide +kernel
    · exact part2369
  · apply takeCell
    · decide +kernel
    · exact part2370
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2372
  · apply takeCell
    · decide +kernel
    · exact part2373
  · apply takeCell
    · decide +kernel
    · exact part2374

theorem part125 : scan (.fork 48 deck) 1 6 6 f125 2 116 71 = true := by decide +kernel
theorem part2400 : scan (.fork 48 deck) 1 6 5 f2400 3 726 726 = true := by decide +kernel
theorem part2402 : scan (.fork 48 deck) 1 6 5 f2402 3 926 728 = true := by decide +kernel
theorem part2403 : scan (.fork 48 deck) 1 6 5 f2403 3 1026 729 = true := by decide +kernel
theorem part2404 : scan (.fork 48 deck) 1 6 5 f2404 3 1126 730 = true := by decide +kernel
theorem part2405 : scan (.fork 48 deck) 1 6 5 f2405 3 1226 731 = true := by decide +kernel
theorem part2406 : scan (.fork 48 deck) 1 6 5 f2406 3 1326 732 = true := by decide +kernel
theorem part2407 : scan (.fork 48 deck) 1 6 5 f2407 3 1426 733 = true := by decide +kernel
theorem part2408 : scan (.fork 48 deck) 1 6 5 f2408 3 1526 734 = true := by decide +kernel
theorem part2410 : scan (.fork 48 deck) 1 6 5 f2410 3 1726 736 = true := by decide +kernel
theorem part2411 : scan (.fork 48 deck) 1 6 5 f2411 3 1826 737 = true := by decide +kernel
theorem part2412 : scan (.fork 48 deck) 1 6 5 f2412 3 1926 738 = true := by decide +kernel
theorem part126 : scan (.fork 48 deck) 1 6 6 f126 2 126 72 = true := by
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
    · exact part2400
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2402
  · apply takeCell
    · decide +kernel
    · exact part2403
  · apply takeCell
    · decide +kernel
    · exact part2404
  · apply takeCell
    · decide +kernel
    · exact part2405
  · apply takeCell
    · decide +kernel
    · exact part2406
  · apply takeCell
    · decide +kernel
    · exact part2407
  · apply takeCell
    · decide +kernel
    · exact part2408
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2410
  · apply takeCell
    · decide +kernel
    · exact part2411
  · apply takeCell
    · decide +kernel
    · exact part2412

theorem part2414 : scan (.fork 48 deck) 1 6 5 f2414 3 236 731 = true := by decide +kernel
theorem part2416 : scan (.fork 48 deck) 1 6 5 f2416 3 436 733 = true := by decide +kernel
theorem part2420 : scan (.fork 48 deck) 1 6 5 f2420 3 836 737 = true := by decide +kernel
theorem part2422 : scan (.fork 48 deck) 1 6 5 f2422 3 1036 739 = true := by decide +kernel
theorem part2423 : scan (.fork 48 deck) 1 6 5 f2423 3 1136 740 = true := by decide +kernel
theorem part2424 : scan (.fork 48 deck) 1 6 5 f2424 3 1236 741 = true := by decide +kernel
theorem part2425 : scan (.fork 48 deck) 1 6 5 f2425 3 1336 742 = true := by decide +kernel
theorem part2428 : scan (.fork 48 deck) 1 6 5 f2428 3 1636 745 = true := by decide +kernel
theorem part2430 : scan (.fork 48 deck) 1 6 5 f2430 3 1836 747 = true := by decide +kernel
theorem part127 : scan (.fork 48 deck) 1 6 6 f127 2 136 73 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2414
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2416
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2420
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2422
  · apply takeCell
    · decide +kernel
    · exact part2423
  · apply takeCell
    · decide +kernel
    · exact part2424
  · apply takeCell
    · decide +kernel
    · exact part2425
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2428
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2430
  · decide +kernel

theorem part2440 : scan (.fork 48 deck) 1 6 5 f2440 3 946 748 = true := by decide +kernel
theorem part2445 : scan (.fork 48 deck) 1 6 5 f2445 3 1446 753 = true := by decide +kernel
theorem part46480 : scan (.fork 48 deck) 1 6 4 f46480 4 7546 7546 = true := by decide +kernel
theorem part46482 : scan (.fork 48 deck) 1 6 4 f46482 4 9546 7548 = true := by decide +kernel
theorem part46484 : scan (.fork 48 deck) 1 6 4 f46484 4 11546 7550 = true := by decide +kernel
theorem part46486 : scan (.fork 48 deck) 1 6 4 f46486 4 13546 7552 = true := by decide +kernel
theorem part46487 : scan (.fork 48 deck) 1 6 4 f46487 4 14546 7553 = true := by decide +kernel
theorem part46488 : scan (.fork 48 deck) 1 6 4 f46488 4 15546 7554 = true := by decide +kernel
theorem part2446 : scan (.fork 48 deck) 1 6 5 f2446 3 1546 754 = true := by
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
    · exact part46480
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46482
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46484
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46486
  · apply takeCell
    · decide +kernel
    · exact part46487
  · apply takeCell
    · decide +kernel
    · exact part46488
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2447 : scan (.fork 48 deck) 1 6 5 f2447 3 1646 755 = true := by decide +kernel
theorem part46520 : scan (.fork 48 deck) 1 6 4 f46520 4 9746 7568 = true := by decide +kernel
theorem part46522 : scan (.fork 48 deck) 1 6 4 f46522 4 11746 7570 = true := by decide +kernel
theorem part46523 : scan (.fork 48 deck) 1 6 4 f46523 4 12746 7571 = true := by decide +kernel
theorem part46524 : scan (.fork 48 deck) 1 6 4 f46524 4 13746 7572 = true := by decide +kernel
theorem part46528 : scan (.fork 48 deck) 1 6 4 f46528 4 17746 7576 = true := by decide +kernel
theorem part2448 : scan (.fork 48 deck) 1 6 5 f2448 3 1746 756 = true := by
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
    · exact part46520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46522
  · apply takeCell
    · decide +kernel
    · exact part46523
  · apply takeCell
    · decide +kernel
    · exact part46524
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46528
  · decide +kernel
  · decide +kernel

theorem part2449 : scan (.fork 48 deck) 1 6 5 f2449 3 1846 757 = true := by decide +kernel
theorem part2450 : scan (.fork 48 deck) 1 6 5 f2450 3 1946 758 = true := by decide +kernel
theorem part128 : scan (.fork 48 deck) 1 6 6 f128 2 146 74 = true := by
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
    · exact part2440
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2445
  · apply takeCell
    · decide +kernel
    · exact part2446
  · apply takeCell
    · decide +kernel
    · exact part2447
  · apply takeCell
    · decide +kernel
    · exact part2448
  · apply takeCell
    · decide +kernel
    · exact part2449
  · apply takeCell
    · decide +kernel
    · exact part2450

theorem part129 : scan (.fork 48 deck) 1 6 6 f129 2 156 75 = true := by decide +kernel
theorem part130 : scan (.fork 48 deck) 1 6 6 f130 2 166 76 = true := by decide +kernel
theorem part131 : scan (.fork 48 deck) 1 6 6 f131 2 176 77 = true := by decide +kernel
theorem part2508 : scan (.fork 48 deck) 1 6 5 f2508 3 186 780 = true := by decide +kernel
theorem part2509 : scan (.fork 48 deck) 1 6 5 f2509 3 286 781 = true := by decide +kernel
theorem part2510 : scan (.fork 48 deck) 1 6 5 f2510 3 386 782 = true := by decide +kernel
theorem part2512 : scan (.fork 48 deck) 1 6 5 f2512 3 586 784 = true := by decide +kernel
theorem part2513 : scan (.fork 48 deck) 1 6 5 f2513 3 686 785 = true := by decide +kernel
theorem part2514 : scan (.fork 48 deck) 1 6 5 f2514 3 786 786 = true := by decide +kernel
theorem part2518 : scan (.fork 48 deck) 1 6 5 f2518 3 1186 790 = true := by decide +kernel
theorem part2519 : scan (.fork 48 deck) 1 6 5 f2519 3 1286 791 = true := by decide +kernel
theorem part2520 : scan (.fork 48 deck) 1 6 5 f2520 3 1386 792 = true := by decide +kernel
theorem part2521 : scan (.fork 48 deck) 1 6 5 f2521 3 1486 793 = true := by decide +kernel
theorem part2522 : scan (.fork 48 deck) 1 6 5 f2522 3 1586 794 = true := by decide +kernel
theorem part2524 : scan (.fork 48 deck) 1 6 5 f2524 3 1786 796 = true := by decide +kernel
theorem part2525 : scan (.fork 48 deck) 1 6 5 f2525 3 1886 797 = true := by decide +kernel
theorem part2526 : scan (.fork 48 deck) 1 6 5 f2526 3 1986 798 = true := by decide +kernel
theorem part132 : scan (.fork 48 deck) 1 6 6 f132 2 186 78 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2508
  · apply takeCell
    · decide +kernel
    · exact part2509
  · apply takeCell
    · decide +kernel
    · exact part2510
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2512
  · apply takeCell
    · decide +kernel
    · exact part2513
  · apply takeCell
    · decide +kernel
    · exact part2514
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2518
  · apply takeCell
    · decide +kernel
    · exact part2519
  · apply takeCell
    · decide +kernel
    · exact part2520
  · apply takeCell
    · decide +kernel
    · exact part2521
  · apply takeCell
    · decide +kernel
    · exact part2522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2524
  · apply takeCell
    · decide +kernel
    · exact part2525
  · apply takeCell
    · decide +kernel
    · exact part2526

theorem part6 : scan (.fork 48 deck) 1 6 7 f6 1 6 6 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part114
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116
  · apply takeCell
    · decide +kernel
    · exact part117
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part119
  · apply takeCell
    · decide +kernel
    · exact part120
  · apply takeCell
    · decide +kernel
    · exact part121
  · apply takeCell
    · decide +kernel
    · exact part122
  · apply takeCell
    · decide +kernel
    · exact part123
  · apply takeCell
    · decide +kernel
    · exact part124
  · apply takeCell
    · decide +kernel
    · exact part125
  · apply takeCell
    · decide +kernel
    · exact part126
  · apply takeCell
    · decide +kernel
    · exact part127
  · apply takeCell
    · decide +kernel
    · exact part128
  · apply takeCell
    · decide +kernel
    · exact part129
  · apply takeCell
    · decide +kernel
    · exact part130
  · apply takeCell
    · decide +kernel
    · exact part131
  · apply takeCell
    · decide +kernel
    · exact part132

theorem part133 : scan (.fork 48 deck) 1 6 6 f133 2 7 70 = true := by decide +kernel
theorem part2547 : scan (.fork 48 deck) 1 6 5 f2547 3 117 711 = true := by decide +kernel
theorem part2548 : scan (.fork 48 deck) 1 6 5 f2548 3 217 712 = true := by decide +kernel
theorem part2549 : scan (.fork 48 deck) 1 6 5 f2549 3 317 713 = true := by decide +kernel
theorem part2550 : scan (.fork 48 deck) 1 6 5 f2550 3 417 714 = true := by decide +kernel
theorem part2551 : scan (.fork 48 deck) 1 6 5 f2551 3 517 715 = true := by decide +kernel
theorem part2552 : scan (.fork 48 deck) 1 6 5 f2552 3 617 716 = true := by decide +kernel
theorem part2553 : scan (.fork 48 deck) 1 6 5 f2553 3 717 717 = true := by decide +kernel
theorem part48526 : scan (.fork 48 deck) 1 6 4 f48526 4 817 7180 = true := by decide +kernel
theorem part48527 : scan (.fork 48 deck) 1 6 4 f48527 4 1817 7181 = true := by decide +kernel
theorem part48528 : scan (.fork 48 deck) 1 6 4 f48528 4 2817 7182 = true := by decide +kernel
theorem part48529 : scan (.fork 48 deck) 1 6 4 f48529 4 3817 7183 = true := by decide +kernel
theorem part48530 : scan (.fork 48 deck) 1 6 4 f48530 4 4817 7184 = true := by decide +kernel
theorem part48531 : scan (.fork 48 deck) 1 6 4 f48531 4 5817 7185 = true := by decide +kernel
theorem part48532 : scan (.fork 48 deck) 1 6 4 f48532 4 6817 7186 = true := by decide +kernel
theorem part48534 : scan (.fork 48 deck) 1 6 4 f48534 4 8817 7188 = true := by decide +kernel
theorem part48535 : scan (.fork 48 deck) 1 6 4 f48535 4 9817 7189 = true := by decide +kernel
theorem part48536 : scan (.fork 48 deck) 1 6 4 f48536 4 10817 7190 = true := by decide +kernel
theorem part2554 : scan (.fork 48 deck) 1 6 5 f2554 3 817 718 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48534
  · apply takeCell
    · decide +kernel
    · exact part48535
  · apply takeCell
    · decide +kernel
    · exact part48536
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2556 : scan (.fork 48 deck) 1 6 5 f2556 3 1017 720 = true := by decide +kernel
theorem part2557 : scan (.fork 48 deck) 1 6 5 f2557 3 1117 721 = true := by decide +kernel
theorem part2558 : scan (.fork 48 deck) 1 6 5 f2558 3 1217 722 = true := by decide +kernel
theorem part2560 : scan (.fork 48 deck) 1 6 5 f2560 3 1417 724 = true := by decide +kernel
theorem part134 : scan (.fork 48 deck) 1 6 6 f134 2 17 71 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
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

theorem part135 : scan (.fork 48 deck) 1 6 6 f135 2 27 72 = true := by decide +kernel
theorem part136 : scan (.fork 48 deck) 1 6 6 f136 2 37 73 = true := by decide +kernel
theorem part2623 : scan (.fork 48 deck) 1 6 5 f2623 3 157 751 = true := by decide +kernel
theorem part2624 : scan (.fork 48 deck) 1 6 5 f2624 3 257 752 = true := by decide +kernel
theorem part2628 : scan (.fork 48 deck) 1 6 5 f2628 3 657 756 = true := by decide +kernel
theorem part2629 : scan (.fork 48 deck) 1 6 5 f2629 3 757 757 = true := by decide +kernel
theorem part2630 : scan (.fork 48 deck) 1 6 5 f2630 3 857 758 = true := by decide +kernel
theorem part2631 : scan (.fork 48 deck) 1 6 5 f2631 3 957 759 = true := by decide +kernel
theorem part2632 : scan (.fork 48 deck) 1 6 5 f2632 3 1057 760 = true := by decide +kernel
theorem part2633 : scan (.fork 48 deck) 1 6 5 f2633 3 1157 761 = true := by decide +kernel
theorem part2634 : scan (.fork 48 deck) 1 6 5 f2634 3 1257 762 = true := by decide +kernel
theorem part2636 : scan (.fork 48 deck) 1 6 5 f2636 3 1457 764 = true := by decide +kernel
theorem part2637 : scan (.fork 48 deck) 1 6 5 f2637 3 1557 765 = true := by decide +kernel
theorem part2640 : scan (.fork 48 deck) 1 6 5 f2640 3 1857 768 = true := by decide +kernel
theorem part138 : scan (.fork 48 deck) 1 6 6 f138 2 57 75 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2623
  · apply takeCell
    · decide +kernel
    · exact part2624
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2640

theorem part141 : scan (.fork 48 deck) 1 6 6 f141 2 87 78 = true := by decide +kernel
theorem part2698 : scan (.fork 48 deck) 1 6 5 f2698 3 97 790 = true := by decide +kernel
theorem part2700 : scan (.fork 48 deck) 1 6 5 f2700 3 297 792 = true := by decide +kernel
theorem part2701 : scan (.fork 48 deck) 1 6 5 f2701 3 397 793 = true := by decide +kernel
theorem part2702 : scan (.fork 48 deck) 1 6 5 f2702 3 497 794 = true := by decide +kernel
theorem part2703 : scan (.fork 48 deck) 1 6 5 f2703 3 597 795 = true := by decide +kernel
theorem part2704 : scan (.fork 48 deck) 1 6 5 f2704 3 697 796 = true := by decide +kernel
theorem part2705 : scan (.fork 48 deck) 1 6 5 f2705 3 797 797 = true := by decide +kernel
theorem part2706 : scan (.fork 48 deck) 1 6 5 f2706 3 897 798 = true := by decide +kernel
theorem part2707 : scan (.fork 48 deck) 1 6 5 f2707 3 997 799 = true := by decide +kernel
theorem part2708 : scan (.fork 48 deck) 1 6 5 f2708 3 1097 800 = true := by decide +kernel
theorem part2709 : scan (.fork 48 deck) 1 6 5 f2709 3 1197 801 = true := by decide +kernel
theorem part142 : scan (.fork 48 deck) 1 6 6 f142 2 97 79 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2698
  · decide +kernel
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

theorem part2719 : scan (.fork 48 deck) 1 6 5 f2719 3 307 802 = true := by decide +kernel
theorem part2720 : scan (.fork 48 deck) 1 6 5 f2720 3 407 803 = true := by decide +kernel
theorem part2721 : scan (.fork 48 deck) 1 6 5 f2721 3 507 804 = true := by decide +kernel
theorem part2722 : scan (.fork 48 deck) 1 6 5 f2722 3 607 805 = true := by decide +kernel
theorem part2723 : scan (.fork 48 deck) 1 6 5 f2723 3 707 806 = true := by decide +kernel
theorem part2724 : scan (.fork 48 deck) 1 6 5 f2724 3 807 807 = true := by decide +kernel
theorem part2728 : scan (.fork 48 deck) 1 6 5 f2728 3 1207 811 = true := by decide +kernel
theorem part143 : scan (.fork 48 deck) 1 6 6 f143 2 107 80 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2728
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2740 : scan (.fork 48 deck) 1 6 5 f2740 3 517 814 = true := by decide +kernel
theorem part2745 : scan (.fork 48 deck) 1 6 5 f2745 3 1017 819 = true := by decide +kernel
theorem part2746 : scan (.fork 48 deck) 1 6 5 f2746 3 1117 820 = true := by decide +kernel
theorem part2747 : scan (.fork 48 deck) 1 6 5 f2747 3 1217 821 = true := by decide +kernel
theorem part2748 : scan (.fork 48 deck) 1 6 5 f2748 3 1317 822 = true := by decide +kernel
theorem part144 : scan (.fork 48 deck) 1 6 6 f144 2 117 81 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2740
  · decide +kernel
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

theorem part145 : scan (.fork 48 deck) 1 6 6 f145 2 127 82 = true := by decide +kernel
theorem part2781 : scan (.fork 48 deck) 1 6 5 f2781 3 837 837 = true := by decide +kernel
theorem part2783 : scan (.fork 48 deck) 1 6 5 f2783 3 1037 839 = true := by decide +kernel
theorem part2784 : scan (.fork 48 deck) 1 6 5 f2784 3 1137 840 = true := by decide +kernel
theorem part2785 : scan (.fork 48 deck) 1 6 5 f2785 3 1237 841 = true := by decide +kernel
theorem part2786 : scan (.fork 48 deck) 1 6 5 f2786 3 1337 842 = true := by decide +kernel
theorem part2788 : scan (.fork 48 deck) 1 6 5 f2788 3 1537 844 = true := by decide +kernel
theorem part146 : scan (.fork 48 deck) 1 6 6 f146 2 137 83 = true := by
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
    · exact part2781
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2788
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part53200 : scan (.fork 48 deck) 1 6 4 f53200 4 847 8470 = true := by decide +kernel
theorem part53201 : scan (.fork 48 deck) 1 6 4 f53201 4 1847 8471 = true := by decide +kernel
theorem part53202 : scan (.fork 48 deck) 1 6 4 f53202 4 2847 8472 = true := by decide +kernel
theorem part53204 : scan (.fork 48 deck) 1 6 4 f53204 4 4847 8474 = true := by decide +kernel
theorem part53205 : scan (.fork 48 deck) 1 6 4 f53205 4 5847 8475 = true := by decide +kernel
theorem part53207 : scan (.fork 48 deck) 1 6 4 f53207 4 7847 8477 = true := by decide +kernel
theorem part53208 : scan (.fork 48 deck) 1 6 4 f53208 4 8847 8478 = true := by decide +kernel
theorem part53209 : scan (.fork 48 deck) 1 6 4 f53209 4 9847 8479 = true := by decide +kernel
theorem part2800 : scan (.fork 48 deck) 1 6 5 f2800 3 847 847 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part53204
  · apply takeCell
    · decide +kernel
    · exact part53205
  · decide +kernel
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

theorem part2801 : scan (.fork 48 deck) 1 6 5 f2801 3 947 848 = true := by decide +kernel
theorem part2802 : scan (.fork 48 deck) 1 6 5 f2802 3 1047 849 = true := by decide +kernel
theorem part2803 : scan (.fork 48 deck) 1 6 5 f2803 3 1147 850 = true := by decide +kernel
theorem part2804 : scan (.fork 48 deck) 1 6 5 f2804 3 1247 851 = true := by decide +kernel
theorem part2805 : scan (.fork 48 deck) 1 6 5 f2805 3 1347 852 = true := by decide +kernel
theorem part2806 : scan (.fork 48 deck) 1 6 5 f2806 3 1447 853 = true := by decide +kernel
theorem part2807 : scan (.fork 48 deck) 1 6 5 f2807 3 1547 854 = true := by decide +kernel
theorem part53360 : scan (.fork 48 deck) 1 6 4 f53360 4 9647 8558 = true := by decide +kernel
theorem part53362 : scan (.fork 48 deck) 1 6 4 f53362 4 11647 8560 = true := by decide +kernel
theorem part53363 : scan (.fork 48 deck) 1 6 4 f53363 4 12647 8561 = true := by decide +kernel
theorem part53364 : scan (.fork 48 deck) 1 6 4 f53364 4 13647 8562 = true := by decide +kernel
theorem part53365 : scan (.fork 48 deck) 1 6 4 f53365 4 14647 8563 = true := by decide +kernel
theorem part53366 : scan (.fork 48 deck) 1 6 4 f53366 4 15647 8564 = true := by decide +kernel
theorem part53367 : scan (.fork 48 deck) 1 6 4 f53367 4 16647 8565 = true := by decide +kernel
theorem part53368 : scan (.fork 48 deck) 1 6 4 f53368 4 17647 8566 = true := by decide +kernel
theorem part2808 : scan (.fork 48 deck) 1 6 5 f2808 3 1647 855 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel

theorem part2809 : scan (.fork 48 deck) 1 6 5 f2809 3 1747 856 = true := by decide +kernel
theorem part147 : scan (.fork 48 deck) 1 6 6 f147 2 147 84 = true := by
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

theorem part2819 : scan (.fork 48 deck) 1 6 5 f2819 3 857 857 = true := by decide +kernel
theorem part2820 : scan (.fork 48 deck) 1 6 5 f2820 3 957 858 = true := by decide +kernel
theorem part2821 : scan (.fork 48 deck) 1 6 5 f2821 3 1057 859 = true := by decide +kernel
theorem part2822 : scan (.fork 48 deck) 1 6 5 f2822 3 1157 860 = true := by decide +kernel
theorem part2823 : scan (.fork 48 deck) 1 6 5 f2823 3 1257 861 = true := by decide +kernel
theorem part2824 : scan (.fork 48 deck) 1 6 5 f2824 3 1357 862 = true := by decide +kernel
theorem part2825 : scan (.fork 48 deck) 1 6 5 f2825 3 1457 863 = true := by decide +kernel
theorem part53699 : scan (.fork 48 deck) 1 6 4 f53699 4 6557 8645 = true := by decide +kernel
theorem part53700 : scan (.fork 48 deck) 1 6 4 f53700 4 7557 8646 = true := by decide +kernel
theorem part53703 : scan (.fork 48 deck) 1 6 4 f53703 4 10557 8649 = true := by decide +kernel
theorem part53704 : scan (.fork 48 deck) 1 6 4 f53704 4 11557 8650 = true := by decide +kernel
theorem part53705 : scan (.fork 48 deck) 1 6 4 f53705 4 12557 8651 = true := by decide +kernel
theorem part53706 : scan (.fork 48 deck) 1 6 4 f53706 4 13557 8652 = true := by decide +kernel
theorem part53708 : scan (.fork 48 deck) 1 6 4 f53708 4 15557 8654 = true := by decide +kernel
theorem part53709 : scan (.fork 48 deck) 1 6 4 f53709 4 16557 8655 = true := by decide +kernel
theorem part53710 : scan (.fork 48 deck) 1 6 4 f53710 4 17557 8656 = true := by decide +kernel
theorem part2826 : scan (.fork 48 deck) 1 6 5 f2826 3 1557 864 = true := by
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
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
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

theorem part2827 : scan (.fork 48 deck) 1 6 5 f2827 3 1657 865 = true := by decide +kernel
theorem part2828 : scan (.fork 48 deck) 1 6 5 f2828 3 1757 866 = true := by decide +kernel
theorem part148 : scan (.fork 48 deck) 1 6 6 f148 2 157 85 = true := by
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

theorem part2840 : scan (.fork 48 deck) 1 6 5 f2840 3 1067 869 = true := by decide +kernel
theorem part2841 : scan (.fork 48 deck) 1 6 5 f2841 3 1167 870 = true := by decide +kernel
theorem part2842 : scan (.fork 48 deck) 1 6 5 f2842 3 1267 871 = true := by decide +kernel
theorem part2843 : scan (.fork 48 deck) 1 6 5 f2843 3 1367 872 = true := by decide +kernel
theorem part2844 : scan (.fork 48 deck) 1 6 5 f2844 3 1467 873 = true := by decide +kernel
theorem part2845 : scan (.fork 48 deck) 1 6 5 f2845 3 1567 874 = true := by decide +kernel
theorem part2846 : scan (.fork 48 deck) 1 6 5 f2846 3 1667 875 = true := by decide +kernel
theorem part2847 : scan (.fork 48 deck) 1 6 5 f2847 3 1767 876 = true := by decide +kernel
theorem part2848 : scan (.fork 48 deck) 1 6 5 f2848 3 1867 877 = true := by decide +kernel
theorem part2849 : scan (.fork 48 deck) 1 6 5 f2849 3 1967 878 = true := by decide +kernel
theorem part149 : scan (.fork 48 deck) 1 6 6 f149 2 167 86 = true := by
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

theorem part7 : scan (.fork 48 deck) 1 6 7 f7 1 7 7 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part138
  · decide +kernel
  · decide +kernel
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

theorem part156 : scan (.fork 48 deck) 1 6 6 f156 2 48 84 = true := by decide +kernel
theorem part157 : scan (.fork 48 deck) 1 6 6 f157 2 58 85 = true := by decide +kernel
theorem part3002 : scan (.fork 48 deck) 1 6 5 f3002 3 68 860 = true := by decide +kernel
theorem part3003 : scan (.fork 48 deck) 1 6 5 f3003 3 168 861 = true := by decide +kernel
theorem part3004 : scan (.fork 48 deck) 1 6 5 f3004 3 268 862 = true := by decide +kernel
theorem part3006 : scan (.fork 48 deck) 1 6 5 f3006 3 468 864 = true := by decide +kernel
theorem part3007 : scan (.fork 48 deck) 1 6 5 f3007 3 568 865 = true := by decide +kernel
theorem part3008 : scan (.fork 48 deck) 1 6 5 f3008 3 668 866 = true := by decide +kernel
theorem part3012 : scan (.fork 48 deck) 1 6 5 f3012 3 1068 870 = true := by decide +kernel
theorem part3014 : scan (.fork 48 deck) 1 6 5 f3014 3 1268 872 = true := by decide +kernel
theorem part3015 : scan (.fork 48 deck) 1 6 5 f3015 3 1368 873 = true := by decide +kernel
theorem part3016 : scan (.fork 48 deck) 1 6 5 f3016 3 1468 874 = true := by decide +kernel
theorem part3019 : scan (.fork 48 deck) 1 6 5 f3019 3 1768 877 = true := by decide +kernel
theorem part3020 : scan (.fork 48 deck) 1 6 5 f3020 3 1868 878 = true := by decide +kernel
theorem part158 : scan (.fork 48 deck) 1 6 6 f158 2 68 86 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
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

theorem part3021 : scan (.fork 48 deck) 1 6 5 f3021 3 78 870 = true := by decide +kernel
theorem part3022 : scan (.fork 48 deck) 1 6 5 f3022 3 178 871 = true := by decide +kernel
theorem part3027 : scan (.fork 48 deck) 1 6 5 f3027 3 678 876 = true := by decide +kernel
theorem part3028 : scan (.fork 48 deck) 1 6 5 f3028 3 778 877 = true := by decide +kernel
theorem part3029 : scan (.fork 48 deck) 1 6 5 f3029 3 878 878 = true := by decide +kernel
theorem part3030 : scan (.fork 48 deck) 1 6 5 f3030 3 978 879 = true := by decide +kernel
theorem part3032 : scan (.fork 48 deck) 1 6 5 f3032 3 1178 881 = true := by decide +kernel
theorem part3033 : scan (.fork 48 deck) 1 6 5 f3033 3 1278 882 = true := by decide +kernel
theorem part3034 : scan (.fork 48 deck) 1 6 5 f3034 3 1378 883 = true := by decide +kernel
theorem part3036 : scan (.fork 48 deck) 1 6 5 f3036 3 1578 885 = true := by decide +kernel
theorem part3037 : scan (.fork 48 deck) 1 6 5 f3037 3 1678 886 = true := by decide +kernel
theorem part3038 : scan (.fork 48 deck) 1 6 5 f3038 3 1778 887 = true := by decide +kernel
theorem part3039 : scan (.fork 48 deck) 1 6 5 f3039 3 1878 888 = true := by decide +kernel
theorem part159 : scan (.fork 48 deck) 1 6 6 f159 2 78 87 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3021
  · apply takeCell
    · decide +kernel
    · exact part3022
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3032
  · apply takeCell
    · decide +kernel
    · exact part3033
  · apply takeCell
    · decide +kernel
    · exact part3034
  · decide +kernel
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

theorem part57760 : scan (.fork 48 deck) 1 6 4 f57760 4 88 8800 = true := by decide +kernel
theorem part57761 : scan (.fork 48 deck) 1 6 4 f57761 4 1088 8801 = true := by decide +kernel
theorem part57762 : scan (.fork 48 deck) 1 6 4 f57762 4 2088 8802 = true := by decide +kernel
theorem part57767 : scan (.fork 48 deck) 1 6 4 f57767 4 7088 8807 = true := by decide +kernel
theorem part57768 : scan (.fork 48 deck) 1 6 4 f57768 4 8088 8808 = true := by decide +kernel
theorem part57769 : scan (.fork 48 deck) 1 6 4 f57769 4 9088 8809 = true := by decide +kernel
theorem part3040 : scan (.fork 48 deck) 1 6 5 f3040 3 88 880 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57767
  · apply takeCell
    · decide +kernel
    · exact part57768
  · apply takeCell
    · decide +kernel
    · exact part57769
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part57780 : scan (.fork 48 deck) 1 6 4 f57780 4 1188 8811 = true := by decide +kernel
theorem part57781 : scan (.fork 48 deck) 1 6 4 f57781 4 2188 8812 = true := by decide +kernel
theorem part57782 : scan (.fork 48 deck) 1 6 4 f57782 4 3188 8813 = true := by decide +kernel
theorem part57783 : scan (.fork 48 deck) 1 6 4 f57783 4 4188 8814 = true := by decide +kernel
theorem part57784 : scan (.fork 48 deck) 1 6 4 f57784 4 5188 8815 = true := by decide +kernel
theorem part57788 : scan (.fork 48 deck) 1 6 4 f57788 4 9188 8819 = true := by decide +kernel
theorem part3041 : scan (.fork 48 deck) 1 6 5 f3041 3 188 881 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57788
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part57802 : scan (.fork 48 deck) 1 6 4 f57802 4 4288 8824 = true := by decide +kernel
theorem part57803 : scan (.fork 48 deck) 1 6 4 f57803 4 5288 8825 = true := by decide +kernel
theorem part57804 : scan (.fork 48 deck) 1 6 4 f57804 4 6288 8826 = true := by decide +kernel
theorem part57810 : scan (.fork 48 deck) 1 6 4 f57810 4 12288 8832 = true := by decide +kernel
theorem part57811 : scan (.fork 48 deck) 1 6 4 f57811 4 13288 8833 = true := by decide +kernel
theorem part57812 : scan (.fork 48 deck) 1 6 4 f57812 4 14288 8834 = true := by decide +kernel
theorem part57816 : scan (.fork 48 deck) 1 6 4 f57816 4 18288 8838 = true := by decide +kernel
theorem part3042 : scan (.fork 48 deck) 1 6 5 f3042 3 288 882 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57802
  · apply takeCell
    · decide +kernel
    · exact part57803
  · apply takeCell
    · decide +kernel
    · exact part57804
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57810
  · apply takeCell
    · decide +kernel
    · exact part57811
  · apply takeCell
    · decide +kernel
    · exact part57812
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57816

theorem part3043 : scan (.fork 48 deck) 1 6 5 f3043 3 388 883 = true := by decide +kernel
theorem part57837 : scan (.fork 48 deck) 1 6 4 f57837 4 1488 8841 = true := by decide +kernel
theorem part57838 : scan (.fork 48 deck) 1 6 4 f57838 4 2488 8842 = true := by decide +kernel
theorem part57839 : scan (.fork 48 deck) 1 6 4 f57839 4 3488 8843 = true := by decide +kernel
theorem part57840 : scan (.fork 48 deck) 1 6 4 f57840 4 4488 8844 = true := by decide +kernel
theorem part57841 : scan (.fork 48 deck) 1 6 4 f57841 4 5488 8845 = true := by decide +kernel
theorem part57842 : scan (.fork 48 deck) 1 6 4 f57842 4 6488 8846 = true := by decide +kernel
theorem part57843 : scan (.fork 48 deck) 1 6 4 f57843 4 7488 8847 = true := by decide +kernel
theorem part57844 : scan (.fork 48 deck) 1 6 4 f57844 4 8488 8848 = true := by decide +kernel
theorem part57850 : scan (.fork 48 deck) 1 6 4 f57850 4 14488 8854 = true := by decide +kernel
theorem part57852 : scan (.fork 48 deck) 1 6 4 f57852 4 16488 8856 = true := by decide +kernel
theorem part3044 : scan (.fork 48 deck) 1 6 5 f3044 3 488 884 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57850
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57852
  · decide +kernel
  · decide +kernel

theorem part3045 : scan (.fork 48 deck) 1 6 5 f3045 3 588 885 = true := by decide +kernel
theorem part3046 : scan (.fork 48 deck) 1 6 5 f3046 3 688 886 = true := by decide +kernel
theorem part3047 : scan (.fork 48 deck) 1 6 5 f3047 3 788 887 = true := by decide +kernel
theorem part57920 : scan (.fork 48 deck) 1 6 4 f57920 4 8888 8888 = true := by decide +kernel
theorem part57921 : scan (.fork 48 deck) 1 6 4 f57921 4 9888 8889 = true := by decide +kernel
theorem part57923 : scan (.fork 48 deck) 1 6 4 f57923 4 11888 8891 = true := by decide +kernel
theorem part57924 : scan (.fork 48 deck) 1 6 4 f57924 4 12888 8892 = true := by decide +kernel
theorem part57925 : scan (.fork 48 deck) 1 6 4 f57925 4 13888 8893 = true := by decide +kernel
theorem part57926 : scan (.fork 48 deck) 1 6 4 f57926 4 14888 8894 = true := by decide +kernel
theorem part57927 : scan (.fork 48 deck) 1 6 4 f57927 4 15888 8895 = true := by decide +kernel
theorem part57928 : scan (.fork 48 deck) 1 6 4 f57928 4 16888 8896 = true := by decide +kernel
theorem part57930 : scan (.fork 48 deck) 1 6 4 f57930 4 18888 8898 = true := by decide +kernel
theorem part3048 : scan (.fork 48 deck) 1 6 5 f3048 3 888 888 = true := by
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
    · exact part57920
  · apply takeCell
    · decide +kernel
    · exact part57921
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part57930

theorem part3049 : scan (.fork 48 deck) 1 6 5 f3049 3 988 889 = true := by decide +kernel
theorem part3050 : scan (.fork 48 deck) 1 6 5 f3050 3 1088 890 = true := by decide +kernel
theorem part3051 : scan (.fork 48 deck) 1 6 5 f3051 3 1188 891 = true := by decide +kernel
theorem part3052 : scan (.fork 48 deck) 1 6 5 f3052 3 1288 892 = true := by decide +kernel
theorem part3053 : scan (.fork 48 deck) 1 6 5 f3053 3 1388 893 = true := by decide +kernel
theorem part3054 : scan (.fork 48 deck) 1 6 5 f3054 3 1488 894 = true := by decide +kernel
theorem part3055 : scan (.fork 48 deck) 1 6 5 f3055 3 1588 895 = true := by decide +kernel
theorem part3056 : scan (.fork 48 deck) 1 6 5 f3056 3 1688 896 = true := by decide +kernel
theorem part3057 : scan (.fork 48 deck) 1 6 5 f3057 3 1788 897 = true := by decide +kernel
theorem part3058 : scan (.fork 48 deck) 1 6 5 f3058 3 1888 898 = true := by decide +kernel
theorem part160 : scan (.fork 48 deck) 1 6 6 f160 2 88 88 = true := by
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

theorem part58122 : scan (.fork 48 deck) 1 6 4 f58122 4 1098 8901 = true := by decide +kernel
theorem part58124 : scan (.fork 48 deck) 1 6 4 f58124 4 3098 8903 = true := by decide +kernel
theorem part58125 : scan (.fork 48 deck) 1 6 4 f58125 4 4098 8904 = true := by decide +kernel
theorem part58126 : scan (.fork 48 deck) 1 6 4 f58126 4 5098 8905 = true := by decide +kernel
theorem part58127 : scan (.fork 48 deck) 1 6 4 f58127 4 6098 8906 = true := by decide +kernel
theorem part58128 : scan (.fork 48 deck) 1 6 4 f58128 4 7098 8907 = true := by decide +kernel
theorem part58129 : scan (.fork 48 deck) 1 6 4 f58129 4 8098 8908 = true := by decide +kernel
theorem part58139 : scan (.fork 48 deck) 1 6 4 f58139 4 18098 8918 = true := by decide +kernel
theorem part3059 : scan (.fork 48 deck) 1 6 5 f3059 3 98 890 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part58122
  · decide +kernel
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
    · exact part58139

theorem part3060 : scan (.fork 48 deck) 1 6 5 f3060 3 198 891 = true := by decide +kernel
theorem part3061 : scan (.fork 48 deck) 1 6 5 f3061 3 298 892 = true := by decide +kernel
theorem part3062 : scan (.fork 48 deck) 1 6 5 f3062 3 398 893 = true := by decide +kernel
theorem part3063 : scan (.fork 48 deck) 1 6 5 f3063 3 498 894 = true := by decide +kernel
theorem part3064 : scan (.fork 48 deck) 1 6 5 f3064 3 598 895 = true := by decide +kernel
theorem part3065 : scan (.fork 48 deck) 1 6 5 f3065 3 698 896 = true := by decide +kernel
theorem part3066 : scan (.fork 48 deck) 1 6 5 f3066 3 798 897 = true := by decide +kernel
theorem part3067 : scan (.fork 48 deck) 1 6 5 f3067 3 898 898 = true := by decide +kernel
theorem part3068 : scan (.fork 48 deck) 1 6 5 f3068 3 998 899 = true := by decide +kernel
theorem part3069 : scan (.fork 48 deck) 1 6 5 f3069 3 1098 900 = true := by decide +kernel
theorem part3072 : scan (.fork 48 deck) 1 6 5 f3072 3 1398 903 = true := by decide +kernel
theorem part3073 : scan (.fork 48 deck) 1 6 5 f3073 3 1498 904 = true := by decide +kernel
theorem part3074 : scan (.fork 48 deck) 1 6 5 f3074 3 1598 905 = true := by decide +kernel
theorem part3075 : scan (.fork 48 deck) 1 6 5 f3075 3 1698 906 = true := by decide +kernel
theorem part3076 : scan (.fork 48 deck) 1 6 5 f3076 3 1798 907 = true := by decide +kernel
theorem part161 : scan (.fork 48 deck) 1 6 6 f161 2 98 89 = true := by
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
  · decide +kernel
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

theorem part3078 : scan (.fork 48 deck) 1 6 5 f3078 3 108 900 = true := by decide +kernel
theorem part3079 : scan (.fork 48 deck) 1 6 5 f3079 3 208 901 = true := by decide +kernel
theorem part3080 : scan (.fork 48 deck) 1 6 5 f3080 3 308 902 = true := by decide +kernel
theorem part3081 : scan (.fork 48 deck) 1 6 5 f3081 3 408 903 = true := by decide +kernel
theorem part3082 : scan (.fork 48 deck) 1 6 5 f3082 3 508 904 = true := by decide +kernel
theorem part3083 : scan (.fork 48 deck) 1 6 5 f3083 3 608 905 = true := by decide +kernel
theorem part3084 : scan (.fork 48 deck) 1 6 5 f3084 3 708 906 = true := by decide +kernel
theorem part3085 : scan (.fork 48 deck) 1 6 5 f3085 3 808 907 = true := by decide +kernel
theorem part3086 : scan (.fork 48 deck) 1 6 5 f3086 3 908 908 = true := by decide +kernel
theorem part3087 : scan (.fork 48 deck) 1 6 5 f3087 3 1008 909 = true := by decide +kernel
theorem part3088 : scan (.fork 48 deck) 1 6 5 f3088 3 1108 910 = true := by decide +kernel
theorem part3089 : scan (.fork 48 deck) 1 6 5 f3089 3 1208 911 = true := by decide +kernel
theorem part3090 : scan (.fork 48 deck) 1 6 5 f3090 3 1308 912 = true := by decide +kernel
theorem part3091 : scan (.fork 48 deck) 1 6 5 f3091 3 1408 913 = true := by decide +kernel
theorem part3092 : scan (.fork 48 deck) 1 6 5 f3092 3 1508 914 = true := by decide +kernel
theorem part3093 : scan (.fork 48 deck) 1 6 5 f3093 3 1608 915 = true := by decide +kernel
theorem part3094 : scan (.fork 48 deck) 1 6 5 f3094 3 1708 916 = true := by decide +kernel
theorem part3095 : scan (.fork 48 deck) 1 6 5 f3095 3 1808 917 = true := by decide +kernel
theorem part3096 : scan (.fork 48 deck) 1 6 5 f3096 3 1908 918 = true := by decide +kernel
theorem part162 : scan (.fork 48 deck) 1 6 6 f162 2 108 90 = true := by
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

theorem part3097 : scan (.fork 48 deck) 1 6 5 f3097 3 118 910 = true := by decide +kernel
theorem part3098 : scan (.fork 48 deck) 1 6 5 f3098 3 218 911 = true := by decide +kernel
theorem part3099 : scan (.fork 48 deck) 1 6 5 f3099 3 318 912 = true := by decide +kernel
theorem part3100 : scan (.fork 48 deck) 1 6 5 f3100 3 418 913 = true := by decide +kernel
theorem part3101 : scan (.fork 48 deck) 1 6 5 f3101 3 518 914 = true := by decide +kernel
theorem part3103 : scan (.fork 48 deck) 1 6 5 f3103 3 718 916 = true := by decide +kernel
theorem part3104 : scan (.fork 48 deck) 1 6 5 f3104 3 818 917 = true := by decide +kernel
theorem part3105 : scan (.fork 48 deck) 1 6 5 f3105 3 918 918 = true := by decide +kernel
theorem part3106 : scan (.fork 48 deck) 1 6 5 f3106 3 1018 919 = true := by decide +kernel
theorem part3107 : scan (.fork 48 deck) 1 6 5 f3107 3 1118 920 = true := by decide +kernel
theorem part3108 : scan (.fork 48 deck) 1 6 5 f3108 3 1218 921 = true := by decide +kernel
theorem part3109 : scan (.fork 48 deck) 1 6 5 f3109 3 1318 922 = true := by decide +kernel
theorem part163 : scan (.fork 48 deck) 1 6 6 f163 2 118 91 = true := by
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
  · decide +kernel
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

theorem part3120 : scan (.fork 48 deck) 1 6 5 f3120 3 528 924 = true := by decide +kernel
theorem part3121 : scan (.fork 48 deck) 1 6 5 f3121 3 628 925 = true := by decide +kernel
theorem part3122 : scan (.fork 48 deck) 1 6 5 f3122 3 728 926 = true := by decide +kernel
theorem part3123 : scan (.fork 48 deck) 1 6 5 f3123 3 828 927 = true := by decide +kernel
theorem part3124 : scan (.fork 48 deck) 1 6 5 f3124 3 928 928 = true := by decide +kernel
theorem part3125 : scan (.fork 48 deck) 1 6 5 f3125 3 1028 929 = true := by decide +kernel
theorem part3126 : scan (.fork 48 deck) 1 6 5 f3126 3 1128 930 = true := by decide +kernel
theorem part3127 : scan (.fork 48 deck) 1 6 5 f3127 3 1228 931 = true := by decide +kernel
theorem part3128 : scan (.fork 48 deck) 1 6 5 f3128 3 1328 932 = true := by decide +kernel
theorem part3129 : scan (.fork 48 deck) 1 6 5 f3129 3 1428 933 = true := by decide +kernel
theorem part3130 : scan (.fork 48 deck) 1 6 5 f3130 3 1528 934 = true := by decide +kernel
theorem part164 : scan (.fork 48 deck) 1 6 6 f164 2 128 92 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3138 : scan (.fork 48 deck) 1 6 5 f3138 3 438 933 = true := by decide +kernel
theorem part3140 : scan (.fork 48 deck) 1 6 5 f3140 3 638 935 = true := by decide +kernel
theorem part3141 : scan (.fork 48 deck) 1 6 5 f3141 3 738 936 = true := by decide +kernel
theorem part3142 : scan (.fork 48 deck) 1 6 5 f3142 3 838 937 = true := by decide +kernel
theorem part3143 : scan (.fork 48 deck) 1 6 5 f3143 3 938 938 = true := by decide +kernel
theorem part3144 : scan (.fork 48 deck) 1 6 5 f3144 3 1038 939 = true := by decide +kernel
theorem part3145 : scan (.fork 48 deck) 1 6 5 f3145 3 1138 940 = true := by decide +kernel
theorem part3146 : scan (.fork 48 deck) 1 6 5 f3146 3 1238 941 = true := by decide +kernel
theorem part3147 : scan (.fork 48 deck) 1 6 5 f3147 3 1338 942 = true := by decide +kernel
theorem part3148 : scan (.fork 48 deck) 1 6 5 f3148 3 1438 943 = true := by decide +kernel
theorem part3149 : scan (.fork 48 deck) 1 6 5 f3149 3 1538 944 = true := by decide +kernel
theorem part3150 : scan (.fork 48 deck) 1 6 5 f3150 3 1638 945 = true := by decide +kernel
theorem part165 : scan (.fork 48 deck) 1 6 6 f165 2 138 93 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3138
  · decide +kernel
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
  · decide +kernel
  · decide +kernel

theorem part3162 : scan (.fork 48 deck) 1 6 5 f3162 3 948 948 = true := by decide +kernel
theorem part3164 : scan (.fork 48 deck) 1 6 5 f3164 3 1148 950 = true := by decide +kernel
theorem part3165 : scan (.fork 48 deck) 1 6 5 f3165 3 1248 951 = true := by decide +kernel
theorem part3166 : scan (.fork 48 deck) 1 6 5 f3166 3 1348 952 = true := by decide +kernel
theorem part3167 : scan (.fork 48 deck) 1 6 5 f3167 3 1448 953 = true := by decide +kernel
theorem part3168 : scan (.fork 48 deck) 1 6 5 f3168 3 1548 954 = true := by decide +kernel
theorem part3169 : scan (.fork 48 deck) 1 6 5 f3169 3 1648 955 = true := by decide +kernel
theorem part3170 : scan (.fork 48 deck) 1 6 5 f3170 3 1748 956 = true := by decide +kernel
theorem part3172 : scan (.fork 48 deck) 1 6 5 f3172 3 1948 958 = true := by decide +kernel
theorem part166 : scan (.fork 48 deck) 1 6 6 f166 2 148 94 = true := by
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
    · exact part3162
  · decide +kernel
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

theorem part3180 : scan (.fork 48 deck) 1 6 5 f3180 3 858 957 = true := by decide +kernel
theorem part3181 : scan (.fork 48 deck) 1 6 5 f3181 3 958 958 = true := by decide +kernel
theorem part3182 : scan (.fork 48 deck) 1 6 5 f3182 3 1058 959 = true := by decide +kernel
theorem part3183 : scan (.fork 48 deck) 1 6 5 f3183 3 1158 960 = true := by decide +kernel
theorem part3184 : scan (.fork 48 deck) 1 6 5 f3184 3 1258 961 = true := by decide +kernel
theorem part3185 : scan (.fork 48 deck) 1 6 5 f3185 3 1358 962 = true := by decide +kernel
theorem part3186 : scan (.fork 48 deck) 1 6 5 f3186 3 1458 963 = true := by decide +kernel
theorem part3187 : scan (.fork 48 deck) 1 6 5 f3187 3 1558 964 = true := by decide +kernel
theorem part3188 : scan (.fork 48 deck) 1 6 5 f3188 3 1658 965 = true := by decide +kernel
theorem part167 : scan (.fork 48 deck) 1 6 6 f167 2 158 95 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3199 : scan (.fork 48 deck) 1 6 5 f3199 3 868 967 = true := by decide +kernel
theorem part3200 : scan (.fork 48 deck) 1 6 5 f3200 3 968 968 = true := by decide +kernel
theorem part3201 : scan (.fork 48 deck) 1 6 5 f3201 3 1068 969 = true := by decide +kernel
theorem part3202 : scan (.fork 48 deck) 1 6 5 f3202 3 1168 970 = true := by decide +kernel
theorem part3203 : scan (.fork 48 deck) 1 6 5 f3203 3 1268 971 = true := by decide +kernel
theorem part3205 : scan (.fork 48 deck) 1 6 5 f3205 3 1468 973 = true := by decide +kernel
theorem part3206 : scan (.fork 48 deck) 1 6 5 f3206 3 1568 974 = true := by decide +kernel
theorem part3208 : scan (.fork 48 deck) 1 6 5 f3208 3 1768 976 = true := by decide +kernel
theorem part3209 : scan (.fork 48 deck) 1 6 5 f3209 3 1868 977 = true := by decide +kernel
theorem part3210 : scan (.fork 48 deck) 1 6 5 f3210 3 1968 978 = true := by decide +kernel
theorem part168 : scan (.fork 48 deck) 1 6 6 f168 2 168 96 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3205
  · apply takeCell
    · decide +kernel
    · exact part3206
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3208
  · apply takeCell
    · decide +kernel
    · exact part3209
  · apply takeCell
    · decide +kernel
    · exact part3210

theorem part3211 : scan (.fork 48 deck) 1 6 5 f3211 3 178 970 = true := by decide +kernel
theorem part3212 : scan (.fork 48 deck) 1 6 5 f3212 3 278 971 = true := by decide +kernel
theorem part3215 : scan (.fork 48 deck) 1 6 5 f3215 3 578 974 = true := by decide +kernel
theorem part3216 : scan (.fork 48 deck) 1 6 5 f3216 3 678 975 = true := by decide +kernel
theorem part3217 : scan (.fork 48 deck) 1 6 5 f3217 3 778 976 = true := by decide +kernel
theorem part3218 : scan (.fork 48 deck) 1 6 5 f3218 3 878 977 = true := by decide +kernel
theorem part3224 : scan (.fork 48 deck) 1 6 5 f3224 3 1478 983 = true := by decide +kernel
theorem part3225 : scan (.fork 48 deck) 1 6 5 f3225 3 1578 984 = true := by decide +kernel
theorem part3226 : scan (.fork 48 deck) 1 6 5 f3226 3 1678 985 = true := by decide +kernel
theorem part3227 : scan (.fork 48 deck) 1 6 5 f3227 3 1778 986 = true := by decide +kernel
theorem part3228 : scan (.fork 48 deck) 1 6 5 f3228 3 1878 987 = true := by decide +kernel
theorem part169 : scan (.fork 48 deck) 1 6 6 f169 2 178 97 = true := by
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
  · decide +kernel
  · decide +kernel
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

theorem part3231 : scan (.fork 48 deck) 1 6 5 f3231 3 288 981 = true := by decide +kernel
theorem part3232 : scan (.fork 48 deck) 1 6 5 f3232 3 388 982 = true := by decide +kernel
theorem part3233 : scan (.fork 48 deck) 1 6 5 f3233 3 488 983 = true := by decide +kernel
theorem part3234 : scan (.fork 48 deck) 1 6 5 f3234 3 588 984 = true := by decide +kernel
theorem part3240 : scan (.fork 48 deck) 1 6 5 f3240 3 1188 990 = true := by decide +kernel
theorem part3242 : scan (.fork 48 deck) 1 6 5 f3242 3 1388 992 = true := by decide +kernel
theorem part3244 : scan (.fork 48 deck) 1 6 5 f3244 3 1588 994 = true := by decide +kernel
theorem part3246 : scan (.fork 48 deck) 1 6 5 f3246 3 1788 996 = true := by decide +kernel
theorem part3248 : scan (.fork 48 deck) 1 6 5 f3248 3 1988 998 = true := by decide +kernel
theorem part170 : scan (.fork 48 deck) 1 6 6 f170 2 188 98 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3242
  · decide +kernel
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

theorem part8 : scan (.fork 48 deck) 1 6 7 f8 1 8 8 = true := by
  apply attach
  apply all19
  · decide +kernel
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

theorem part3256 : scan (.fork 48 deck) 1 6 5 f3256 3 709 907 = true := by decide +kernel
theorem part3257 : scan (.fork 48 deck) 1 6 5 f3257 3 809 908 = true := by decide +kernel
theorem part3258 : scan (.fork 48 deck) 1 6 5 f3258 3 909 909 = true := by decide +kernel
theorem part3259 : scan (.fork 48 deck) 1 6 5 f3259 3 1009 910 = true := by decide +kernel
theorem part3263 : scan (.fork 48 deck) 1 6 5 f3263 3 1409 914 = true := by decide +kernel
theorem part3267 : scan (.fork 48 deck) 1 6 5 f3267 3 1809 918 = true := by decide +kernel
theorem part171 : scan (.fork 48 deck) 1 6 6 f171 2 9 90 = true := by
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
    · exact part3256
  · apply takeCell
    · decide +kernel
    · exact part3257
  · apply takeCell
    · decide +kernel
    · exact part3258
  · apply takeCell
    · decide +kernel
    · exact part3259
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3263
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3267

theorem part3270 : scan (.fork 48 deck) 1 6 5 f3270 3 219 912 = true := by decide +kernel
theorem part3273 : scan (.fork 48 deck) 1 6 5 f3273 3 519 915 = true := by decide +kernel
theorem part3274 : scan (.fork 48 deck) 1 6 5 f3274 3 619 916 = true := by decide +kernel
theorem part3276 : scan (.fork 48 deck) 1 6 5 f3276 3 819 918 = true := by decide +kernel
theorem part3278 : scan (.fork 48 deck) 1 6 5 f3278 3 1019 920 = true := by decide +kernel
theorem part3280 : scan (.fork 48 deck) 1 6 5 f3280 3 1219 922 = true := by decide +kernel
theorem part3281 : scan (.fork 48 deck) 1 6 5 f3281 3 1319 923 = true := by decide +kernel
theorem part3285 : scan (.fork 48 deck) 1 6 5 f3285 3 1719 927 = true := by decide +kernel
theorem part3286 : scan (.fork 48 deck) 1 6 5 f3286 3 1819 928 = true := by decide +kernel
theorem part172 : scan (.fork 48 deck) 1 6 6 f172 2 19 91 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3270
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3273
  · apply takeCell
    · decide +kernel
    · exact part3274
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3276
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3278
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3280
  · apply takeCell
    · decide +kernel
    · exact part3281
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3285
  · apply takeCell
    · decide +kernel
    · exact part3286

theorem part173 : scan (.fork 48 deck) 1 6 6 f173 2 29 92 = true := by decide +kernel
theorem part3306 : scan (.fork 48 deck) 1 6 5 f3306 3 39 930 = true := by decide +kernel
theorem part3307 : scan (.fork 48 deck) 1 6 5 f3307 3 139 931 = true := by decide +kernel
theorem part3308 : scan (.fork 48 deck) 1 6 5 f3308 3 239 932 = true := by decide +kernel
theorem part3309 : scan (.fork 48 deck) 1 6 5 f3309 3 339 933 = true := by decide +kernel
theorem part3310 : scan (.fork 48 deck) 1 6 5 f3310 3 439 934 = true := by decide +kernel
theorem part3311 : scan (.fork 48 deck) 1 6 5 f3311 3 539 935 = true := by decide +kernel
theorem part3312 : scan (.fork 48 deck) 1 6 5 f3312 3 639 936 = true := by decide +kernel
theorem part3313 : scan (.fork 48 deck) 1 6 5 f3313 3 739 937 = true := by decide +kernel
theorem part3314 : scan (.fork 48 deck) 1 6 5 f3314 3 839 938 = true := by decide +kernel
theorem part174 : scan (.fork 48 deck) 1 6 6 f174 2 39 93 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3306
  · apply takeCell
    · decide +kernel
    · exact part3307
  · apply takeCell
    · decide +kernel
    · exact part3308
  · apply takeCell
    · decide +kernel
    · exact part3309
  · apply takeCell
    · decide +kernel
    · exact part3310
  · apply takeCell
    · decide +kernel
    · exact part3311
  · apply takeCell
    · decide +kernel
    · exact part3312
  · apply takeCell
    · decide +kernel
    · exact part3313
  · apply takeCell
    · decide +kernel
    · exact part3314
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3334 : scan (.fork 48 deck) 1 6 5 f3334 3 949 949 = true := by decide +kernel
theorem part3338 : scan (.fork 48 deck) 1 6 5 f3338 3 1349 953 = true := by decide +kernel
theorem part3341 : scan (.fork 48 deck) 1 6 5 f3341 3 1649 956 = true := by decide +kernel
theorem part3342 : scan (.fork 48 deck) 1 6 5 f3342 3 1749 957 = true := by decide +kernel
theorem part3343 : scan (.fork 48 deck) 1 6 5 f3343 3 1849 958 = true := by decide +kernel
theorem part175 : scan (.fork 48 deck) 1 6 6 f175 2 49 94 = true := by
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
    · exact part3334
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3338
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3341
  · apply takeCell
    · decide +kernel
    · exact part3342
  · apply takeCell
    · decide +kernel
    · exact part3343

theorem part3344 : scan (.fork 48 deck) 1 6 5 f3344 3 59 950 = true := by decide +kernel
theorem part3345 : scan (.fork 48 deck) 1 6 5 f3345 3 159 951 = true := by decide +kernel
theorem part3346 : scan (.fork 48 deck) 1 6 5 f3346 3 259 952 = true := by decide +kernel
theorem part3348 : scan (.fork 48 deck) 1 6 5 f3348 3 459 954 = true := by decide +kernel
theorem part3349 : scan (.fork 48 deck) 1 6 5 f3349 3 559 955 = true := by decide +kernel
theorem part3350 : scan (.fork 48 deck) 1 6 5 f3350 3 659 956 = true := by decide +kernel
theorem part3351 : scan (.fork 48 deck) 1 6 5 f3351 3 759 957 = true := by decide +kernel
theorem part3352 : scan (.fork 48 deck) 1 6 5 f3352 3 859 958 = true := by decide +kernel
theorem part3353 : scan (.fork 48 deck) 1 6 5 f3353 3 959 959 = true := by decide +kernel
theorem part3355 : scan (.fork 48 deck) 1 6 5 f3355 3 1159 961 = true := by decide +kernel
theorem part3356 : scan (.fork 48 deck) 1 6 5 f3356 3 1259 962 = true := by decide +kernel
theorem part3357 : scan (.fork 48 deck) 1 6 5 f3357 3 1359 963 = true := by decide +kernel
theorem part3358 : scan (.fork 48 deck) 1 6 5 f3358 3 1459 964 = true := by decide +kernel
theorem part3359 : scan (.fork 48 deck) 1 6 5 f3359 3 1559 965 = true := by decide +kernel
theorem part3360 : scan (.fork 48 deck) 1 6 5 f3360 3 1659 966 = true := by decide +kernel
theorem part3361 : scan (.fork 48 deck) 1 6 5 f3361 3 1759 967 = true := by decide +kernel
theorem part176 : scan (.fork 48 deck) 1 6 6 f176 2 59 95 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3344
  · apply takeCell
    · decide +kernel
    · exact part3345
  · apply takeCell
    · decide +kernel
    · exact part3346
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3348
  · apply takeCell
    · decide +kernel
    · exact part3349
  · apply takeCell
    · decide +kernel
    · exact part3350
  · apply takeCell
    · decide +kernel
    · exact part3351
  · apply takeCell
    · decide +kernel
    · exact part3352
  · apply takeCell
    · decide +kernel
    · exact part3353
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3355
  · apply takeCell
    · decide +kernel
    · exact part3356
  · apply takeCell
    · decide +kernel
    · exact part3357
  · apply takeCell
    · decide +kernel
    · exact part3358
  · apply takeCell
    · decide +kernel
    · exact part3359
  · apply takeCell
    · decide +kernel
    · exact part3360
  · apply takeCell
    · decide +kernel
    · exact part3361
  · decide +kernel

theorem part3365 : scan (.fork 48 deck) 1 6 5 f3365 3 269 962 = true := by decide +kernel
theorem part3366 : scan (.fork 48 deck) 1 6 5 f3366 3 369 963 = true := by decide +kernel
theorem part3367 : scan (.fork 48 deck) 1 6 5 f3367 3 469 964 = true := by decide +kernel
theorem part3368 : scan (.fork 48 deck) 1 6 5 f3368 3 569 965 = true := by decide +kernel
theorem part3369 : scan (.fork 48 deck) 1 6 5 f3369 3 669 966 = true := by decide +kernel
theorem part3372 : scan (.fork 48 deck) 1 6 5 f3372 3 969 969 = true := by decide +kernel
theorem part3373 : scan (.fork 48 deck) 1 6 5 f3373 3 1069 970 = true := by decide +kernel
theorem part3374 : scan (.fork 48 deck) 1 6 5 f3374 3 1169 971 = true := by decide +kernel
theorem part3375 : scan (.fork 48 deck) 1 6 5 f3375 3 1269 972 = true := by decide +kernel
theorem part177 : scan (.fork 48 deck) 1 6 6 f177 2 69 96 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3365
  · apply takeCell
    · decide +kernel
    · exact part3366
  · apply takeCell
    · decide +kernel
    · exact part3367
  · apply takeCell
    · decide +kernel
    · exact part3368
  · apply takeCell
    · decide +kernel
    · exact part3369
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3372
  · apply takeCell
    · decide +kernel
    · exact part3373
  · apply takeCell
    · decide +kernel
    · exact part3374
  · apply takeCell
    · decide +kernel
    · exact part3375
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3382 : scan (.fork 48 deck) 1 6 5 f3382 3 79 970 = true := by decide +kernel
theorem part3383 : scan (.fork 48 deck) 1 6 5 f3383 3 179 971 = true := by decide +kernel
theorem part3384 : scan (.fork 48 deck) 1 6 5 f3384 3 279 972 = true := by decide +kernel
theorem part3385 : scan (.fork 48 deck) 1 6 5 f3385 3 379 973 = true := by decide +kernel
theorem part3389 : scan (.fork 48 deck) 1 6 5 f3389 3 779 977 = true := by decide +kernel
theorem part3390 : scan (.fork 48 deck) 1 6 5 f3390 3 879 978 = true := by decide +kernel
theorem part3391 : scan (.fork 48 deck) 1 6 5 f3391 3 979 979 = true := by decide +kernel
theorem part3392 : scan (.fork 48 deck) 1 6 5 f3392 3 1079 980 = true := by decide +kernel
theorem part3393 : scan (.fork 48 deck) 1 6 5 f3393 3 1179 981 = true := by decide +kernel
theorem part3398 : scan (.fork 48 deck) 1 6 5 f3398 3 1679 986 = true := by decide +kernel
theorem part178 : scan (.fork 48 deck) 1 6 6 f178 2 79 97 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3382
  · apply takeCell
    · decide +kernel
    · exact part3383
  · apply takeCell
    · decide +kernel
    · exact part3384
  · apply takeCell
    · decide +kernel
    · exact part3385
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3389
  · apply takeCell
    · decide +kernel
    · exact part3390
  · apply takeCell
    · decide +kernel
    · exact part3391
  · apply takeCell
    · decide +kernel
    · exact part3392
  · apply takeCell
    · decide +kernel
    · exact part3393
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3398
  · decide +kernel
  · decide +kernel

theorem part3403 : scan (.fork 48 deck) 1 6 5 f3403 3 289 982 = true := by decide +kernel
theorem part3405 : scan (.fork 48 deck) 1 6 5 f3405 3 489 984 = true := by decide +kernel
theorem part3406 : scan (.fork 48 deck) 1 6 5 f3406 3 589 985 = true := by decide +kernel
theorem part3407 : scan (.fork 48 deck) 1 6 5 f3407 3 689 986 = true := by decide +kernel
theorem part3408 : scan (.fork 48 deck) 1 6 5 f3408 3 789 987 = true := by decide +kernel
theorem part3409 : scan (.fork 48 deck) 1 6 5 f3409 3 889 988 = true := by decide +kernel
theorem part3417 : scan (.fork 48 deck) 1 6 5 f3417 3 1689 996 = true := by decide +kernel
theorem part3418 : scan (.fork 48 deck) 1 6 5 f3418 3 1789 997 = true := by decide +kernel
theorem part3419 : scan (.fork 48 deck) 1 6 5 f3419 3 1889 998 = true := by decide +kernel
theorem part179 : scan (.fork 48 deck) 1 6 6 f179 2 89 98 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3403
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3405
  · apply takeCell
    · decide +kernel
    · exact part3406
  · apply takeCell
    · decide +kernel
    · exact part3407
  · apply takeCell
    · decide +kernel
    · exact part3408
  · apply takeCell
    · decide +kernel
    · exact part3409
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3417
  · apply takeCell
    · decide +kernel
    · exact part3418
  · apply takeCell
    · decide +kernel
    · exact part3419

theorem part3420 : scan (.fork 48 deck) 1 6 5 f3420 3 99 990 = true := by decide +kernel
theorem part3421 : scan (.fork 48 deck) 1 6 5 f3421 3 199 991 = true := by decide +kernel
theorem part3422 : scan (.fork 48 deck) 1 6 5 f3422 3 299 992 = true := by decide +kernel
theorem part3423 : scan (.fork 48 deck) 1 6 5 f3423 3 399 993 = true := by decide +kernel
theorem part3424 : scan (.fork 48 deck) 1 6 5 f3424 3 499 994 = true := by decide +kernel
theorem part3425 : scan (.fork 48 deck) 1 6 5 f3425 3 599 995 = true := by decide +kernel
theorem part3426 : scan (.fork 48 deck) 1 6 5 f3426 3 699 996 = true := by decide +kernel
theorem part3427 : scan (.fork 48 deck) 1 6 5 f3427 3 799 997 = true := by decide +kernel
theorem part3428 : scan (.fork 48 deck) 1 6 5 f3428 3 899 998 = true := by decide +kernel
theorem part3429 : scan (.fork 48 deck) 1 6 5 f3429 3 999 999 = true := by decide +kernel
theorem part3430 : scan (.fork 48 deck) 1 6 5 f3430 3 1099 1000 = true := by decide +kernel
theorem part3435 : scan (.fork 48 deck) 1 6 5 f3435 3 1599 1005 = true := by decide +kernel
theorem part3437 : scan (.fork 48 deck) 1 6 5 f3437 3 1799 1007 = true := by decide +kernel
theorem part3438 : scan (.fork 48 deck) 1 6 5 f3438 3 1899 1008 = true := by decide +kernel
theorem part180 : scan (.fork 48 deck) 1 6 6 f180 2 99 99 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3420
  · apply takeCell
    · decide +kernel
    · exact part3421
  · apply takeCell
    · decide +kernel
    · exact part3422
  · apply takeCell
    · decide +kernel
    · exact part3423
  · apply takeCell
    · decide +kernel
    · exact part3424
  · apply takeCell
    · decide +kernel
    · exact part3425
  · apply takeCell
    · decide +kernel
    · exact part3426
  · apply takeCell
    · decide +kernel
    · exact part3427
  · apply takeCell
    · decide +kernel
    · exact part3428
  · apply takeCell
    · decide +kernel
    · exact part3429
  · apply takeCell
    · decide +kernel
    · exact part3430
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3435
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3437
  · apply takeCell
    · decide +kernel
    · exact part3438

theorem part3440 : scan (.fork 48 deck) 1 6 5 f3440 3 209 1001 = true := by decide +kernel
theorem part3441 : scan (.fork 48 deck) 1 6 5 f3441 3 309 1002 = true := by decide +kernel
theorem part3442 : scan (.fork 48 deck) 1 6 5 f3442 3 409 1003 = true := by decide +kernel
theorem part3443 : scan (.fork 48 deck) 1 6 5 f3443 3 509 1004 = true := by decide +kernel
theorem part3444 : scan (.fork 48 deck) 1 6 5 f3444 3 609 1005 = true := by decide +kernel
theorem part3445 : scan (.fork 48 deck) 1 6 5 f3445 3 709 1006 = true := by decide +kernel
theorem part3448 : scan (.fork 48 deck) 1 6 5 f3448 3 1009 1009 = true := by decide +kernel
theorem part3449 : scan (.fork 48 deck) 1 6 5 f3449 3 1109 1010 = true := by decide +kernel
theorem part181 : scan (.fork 48 deck) 1 6 6 f181 2 109 100 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3440
  · apply takeCell
    · decide +kernel
    · exact part3441
  · apply takeCell
    · decide +kernel
    · exact part3442
  · apply takeCell
    · decide +kernel
    · exact part3443
  · apply takeCell
    · decide +kernel
    · exact part3444
  · apply takeCell
    · decide +kernel
    · exact part3445
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3448
  · apply takeCell
    · decide +kernel
    · exact part3449
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3459 : scan (.fork 48 deck) 1 6 5 f3459 3 219 1011 = true := by decide +kernel
theorem part3460 : scan (.fork 48 deck) 1 6 5 f3460 3 319 1012 = true := by decide +kernel
theorem part3462 : scan (.fork 48 deck) 1 6 5 f3462 3 519 1014 = true := by decide +kernel
theorem part3463 : scan (.fork 48 deck) 1 6 5 f3463 3 619 1015 = true := by decide +kernel
theorem part3464 : scan (.fork 48 deck) 1 6 5 f3464 3 719 1016 = true := by decide +kernel
theorem part3465 : scan (.fork 48 deck) 1 6 5 f3465 3 819 1017 = true := by decide +kernel
theorem part3466 : scan (.fork 48 deck) 1 6 5 f3466 3 919 1018 = true := by decide +kernel
theorem part3467 : scan (.fork 48 deck) 1 6 5 f3467 3 1019 1019 = true := by decide +kernel
theorem part3468 : scan (.fork 48 deck) 1 6 5 f3468 3 1119 1020 = true := by decide +kernel
theorem part3469 : scan (.fork 48 deck) 1 6 5 f3469 3 1219 1021 = true := by decide +kernel
theorem part182 : scan (.fork 48 deck) 1 6 6 f182 2 119 101 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3459
  · apply takeCell
    · decide +kernel
    · exact part3460
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3462
  · apply takeCell
    · decide +kernel
    · exact part3463
  · apply takeCell
    · decide +kernel
    · exact part3464
  · apply takeCell
    · decide +kernel
    · exact part3465
  · apply takeCell
    · decide +kernel
    · exact part3466
  · apply takeCell
    · decide +kernel
    · exact part3467
  · apply takeCell
    · decide +kernel
    · exact part3468
  · apply takeCell
    · decide +kernel
    · exact part3469
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3479 : scan (.fork 48 deck) 1 6 5 f3479 3 329 1022 = true := by decide +kernel
theorem part3480 : scan (.fork 48 deck) 1 6 5 f3480 3 429 1023 = true := by decide +kernel
theorem part3481 : scan (.fork 48 deck) 1 6 5 f3481 3 529 1024 = true := by decide +kernel
theorem part3482 : scan (.fork 48 deck) 1 6 5 f3482 3 629 1025 = true := by decide +kernel
theorem part3483 : scan (.fork 48 deck) 1 6 5 f3483 3 729 1026 = true := by decide +kernel
theorem part3484 : scan (.fork 48 deck) 1 6 5 f3484 3 829 1027 = true := by decide +kernel
theorem part3485 : scan (.fork 48 deck) 1 6 5 f3485 3 929 1028 = true := by decide +kernel
theorem part3486 : scan (.fork 48 deck) 1 6 5 f3486 3 1029 1029 = true := by decide +kernel
theorem part3487 : scan (.fork 48 deck) 1 6 5 f3487 3 1129 1030 = true := by decide +kernel
theorem part3488 : scan (.fork 48 deck) 1 6 5 f3488 3 1229 1031 = true := by decide +kernel
theorem part3489 : scan (.fork 48 deck) 1 6 5 f3489 3 1329 1032 = true := by decide +kernel
theorem part183 : scan (.fork 48 deck) 1 6 6 f183 2 129 102 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3479
  · apply takeCell
    · decide +kernel
    · exact part3480
  · apply takeCell
    · decide +kernel
    · exact part3481
  · apply takeCell
    · decide +kernel
    · exact part3482
  · apply takeCell
    · decide +kernel
    · exact part3483
  · apply takeCell
    · decide +kernel
    · exact part3484
  · apply takeCell
    · decide +kernel
    · exact part3485
  · apply takeCell
    · decide +kernel
    · exact part3486
  · apply takeCell
    · decide +kernel
    · exact part3487
  · apply takeCell
    · decide +kernel
    · exact part3488
  · apply takeCell
    · decide +kernel
    · exact part3489
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3497 : scan (.fork 48 deck) 1 6 5 f3497 3 239 1031 = true := by decide +kernel
theorem part3498 : scan (.fork 48 deck) 1 6 5 f3498 3 339 1032 = true := by decide +kernel
theorem part3499 : scan (.fork 48 deck) 1 6 5 f3499 3 439 1033 = true := by decide +kernel
theorem part3501 : scan (.fork 48 deck) 1 6 5 f3501 3 639 1035 = true := by decide +kernel
theorem part3502 : scan (.fork 48 deck) 1 6 5 f3502 3 739 1036 = true := by decide +kernel
theorem part3503 : scan (.fork 48 deck) 1 6 5 f3503 3 839 1037 = true := by decide +kernel
theorem part3504 : scan (.fork 48 deck) 1 6 5 f3504 3 939 1038 = true := by decide +kernel
theorem part3505 : scan (.fork 48 deck) 1 6 5 f3505 3 1039 1039 = true := by decide +kernel
theorem part3509 : scan (.fork 48 deck) 1 6 5 f3509 3 1439 1043 = true := by decide +kernel
theorem part3510 : scan (.fork 48 deck) 1 6 5 f3510 3 1539 1044 = true := by decide +kernel
theorem part3511 : scan (.fork 48 deck) 1 6 5 f3511 3 1639 1045 = true := by decide +kernel
theorem part3512 : scan (.fork 48 deck) 1 6 5 f3512 3 1739 1046 = true := by decide +kernel
theorem part3513 : scan (.fork 48 deck) 1 6 5 f3513 3 1839 1047 = true := by decide +kernel
theorem part3514 : scan (.fork 48 deck) 1 6 5 f3514 3 1939 1048 = true := by decide +kernel
theorem part184 : scan (.fork 48 deck) 1 6 6 f184 2 139 103 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3497
  · apply takeCell
    · decide +kernel
    · exact part3498
  · apply takeCell
    · decide +kernel
    · exact part3499
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3501
  · apply takeCell
    · decide +kernel
    · exact part3502
  · apply takeCell
    · decide +kernel
    · exact part3503
  · apply takeCell
    · decide +kernel
    · exact part3504
  · apply takeCell
    · decide +kernel
    · exact part3505
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3509
  · apply takeCell
    · decide +kernel
    · exact part3510
  · apply takeCell
    · decide +kernel
    · exact part3511
  · apply takeCell
    · decide +kernel
    · exact part3512
  · apply takeCell
    · decide +kernel
    · exact part3513
  · apply takeCell
    · decide +kernel
    · exact part3514

theorem part3516 : scan (.fork 48 deck) 1 6 5 f3516 3 249 1041 = true := by decide +kernel
theorem part3517 : scan (.fork 48 deck) 1 6 5 f3517 3 349 1042 = true := by decide +kernel
theorem part3518 : scan (.fork 48 deck) 1 6 5 f3518 3 449 1043 = true := by decide +kernel
theorem part3519 : scan (.fork 48 deck) 1 6 5 f3519 3 549 1044 = true := by decide +kernel
theorem part3520 : scan (.fork 48 deck) 1 6 5 f3520 3 649 1045 = true := by decide +kernel
theorem part3521 : scan (.fork 48 deck) 1 6 5 f3521 3 749 1046 = true := by decide +kernel
theorem part3522 : scan (.fork 48 deck) 1 6 5 f3522 3 849 1047 = true := by decide +kernel
theorem part3523 : scan (.fork 48 deck) 1 6 5 f3523 3 949 1048 = true := by decide +kernel
theorem part3524 : scan (.fork 48 deck) 1 6 5 f3524 3 1049 1049 = true := by decide +kernel
theorem part3525 : scan (.fork 48 deck) 1 6 5 f3525 3 1149 1050 = true := by decide +kernel
theorem part3526 : scan (.fork 48 deck) 1 6 5 f3526 3 1249 1051 = true := by decide +kernel
theorem part3527 : scan (.fork 48 deck) 1 6 5 f3527 3 1349 1052 = true := by decide +kernel
theorem part3528 : scan (.fork 48 deck) 1 6 5 f3528 3 1449 1053 = true := by decide +kernel
theorem part3529 : scan (.fork 48 deck) 1 6 5 f3529 3 1549 1054 = true := by decide +kernel
theorem part3530 : scan (.fork 48 deck) 1 6 5 f3530 3 1649 1055 = true := by decide +kernel
theorem part3531 : scan (.fork 48 deck) 1 6 5 f3531 3 1749 1056 = true := by decide +kernel
theorem part3533 : scan (.fork 48 deck) 1 6 5 f3533 3 1949 1058 = true := by decide +kernel
theorem part185 : scan (.fork 48 deck) 1 6 6 f185 2 149 104 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3516
  · apply takeCell
    · decide +kernel
    · exact part3517
  · apply takeCell
    · decide +kernel
    · exact part3518
  · apply takeCell
    · decide +kernel
    · exact part3519
  · apply takeCell
    · decide +kernel
    · exact part3520
  · apply takeCell
    · decide +kernel
    · exact part3521
  · apply takeCell
    · decide +kernel
    · exact part3522
  · apply takeCell
    · decide +kernel
    · exact part3523
  · apply takeCell
    · decide +kernel
    · exact part3524
  · apply takeCell
    · decide +kernel
    · exact part3525
  · apply takeCell
    · decide +kernel
    · exact part3526
  · apply takeCell
    · decide +kernel
    · exact part3527
  · apply takeCell
    · decide +kernel
    · exact part3528
  · apply takeCell
    · decide +kernel
    · exact part3529
  · apply takeCell
    · decide +kernel
    · exact part3530
  · apply takeCell
    · decide +kernel
    · exact part3531
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3533

theorem part3534 : scan (.fork 48 deck) 1 6 5 f3534 3 159 1050 = true := by decide +kernel
theorem part3536 : scan (.fork 48 deck) 1 6 5 f3536 3 359 1052 = true := by decide +kernel
theorem part3537 : scan (.fork 48 deck) 1 6 5 f3537 3 459 1053 = true := by decide +kernel
theorem part3540 : scan (.fork 48 deck) 1 6 5 f3540 3 759 1056 = true := by decide +kernel
theorem part3541 : scan (.fork 48 deck) 1 6 5 f3541 3 859 1057 = true := by decide +kernel
theorem part3542 : scan (.fork 48 deck) 1 6 5 f3542 3 959 1058 = true := by decide +kernel
theorem part3543 : scan (.fork 48 deck) 1 6 5 f3543 3 1059 1059 = true := by decide +kernel
theorem part3544 : scan (.fork 48 deck) 1 6 5 f3544 3 1159 1060 = true := by decide +kernel
theorem part3546 : scan (.fork 48 deck) 1 6 5 f3546 3 1359 1062 = true := by decide +kernel
theorem part3547 : scan (.fork 48 deck) 1 6 5 f3547 3 1459 1063 = true := by decide +kernel
theorem part3548 : scan (.fork 48 deck) 1 6 5 f3548 3 1559 1064 = true := by decide +kernel
theorem part3549 : scan (.fork 48 deck) 1 6 5 f3549 3 1659 1065 = true := by decide +kernel
theorem part3550 : scan (.fork 48 deck) 1 6 5 f3550 3 1759 1066 = true := by decide +kernel
theorem part186 : scan (.fork 48 deck) 1 6 6 f186 2 159 105 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3534
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3536
  · apply takeCell
    · decide +kernel
    · exact part3537
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3540
  · apply takeCell
    · decide +kernel
    · exact part3541
  · apply takeCell
    · decide +kernel
    · exact part3542
  · apply takeCell
    · decide +kernel
    · exact part3543
  · apply takeCell
    · decide +kernel
    · exact part3544
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3546
  · apply takeCell
    · decide +kernel
    · exact part3547
  · apply takeCell
    · decide +kernel
    · exact part3548
  · apply takeCell
    · decide +kernel
    · exact part3549
  · apply takeCell
    · decide +kernel
    · exact part3550
  · decide +kernel
  · decide +kernel

theorem part3557 : scan (.fork 48 deck) 1 6 5 f3557 3 569 1064 = true := by decide +kernel
theorem part3558 : scan (.fork 48 deck) 1 6 5 f3558 3 669 1065 = true := by decide +kernel
theorem part3559 : scan (.fork 48 deck) 1 6 5 f3559 3 769 1066 = true := by decide +kernel
theorem part3561 : scan (.fork 48 deck) 1 6 5 f3561 3 969 1068 = true := by decide +kernel
theorem part3563 : scan (.fork 48 deck) 1 6 5 f3563 3 1169 1070 = true := by decide +kernel
theorem part3565 : scan (.fork 48 deck) 1 6 5 f3565 3 1369 1072 = true := by decide +kernel
theorem part3566 : scan (.fork 48 deck) 1 6 5 f3566 3 1469 1073 = true := by decide +kernel
theorem part3567 : scan (.fork 48 deck) 1 6 5 f3567 3 1569 1074 = true := by decide +kernel
theorem part3568 : scan (.fork 48 deck) 1 6 5 f3568 3 1669 1075 = true := by decide +kernel
theorem part3569 : scan (.fork 48 deck) 1 6 5 f3569 3 1769 1076 = true := by decide +kernel
theorem part187 : scan (.fork 48 deck) 1 6 6 f187 2 169 106 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3557
  · apply takeCell
    · decide +kernel
    · exact part3558
  · apply takeCell
    · decide +kernel
    · exact part3559
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3561
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3563
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3565
  · apply takeCell
    · decide +kernel
    · exact part3566
  · apply takeCell
    · decide +kernel
    · exact part3567
  · apply takeCell
    · decide +kernel
    · exact part3568
  · apply takeCell
    · decide +kernel
    · exact part3569
  · decide +kernel
  · decide +kernel

theorem part3573 : scan (.fork 48 deck) 1 6 5 f3573 3 279 1071 = true := by decide +kernel
theorem part3574 : scan (.fork 48 deck) 1 6 5 f3574 3 379 1072 = true := by decide +kernel
theorem part3575 : scan (.fork 48 deck) 1 6 5 f3575 3 479 1073 = true := by decide +kernel
theorem part3576 : scan (.fork 48 deck) 1 6 5 f3576 3 579 1074 = true := by decide +kernel
theorem part3577 : scan (.fork 48 deck) 1 6 5 f3577 3 679 1075 = true := by decide +kernel
theorem part3578 : scan (.fork 48 deck) 1 6 5 f3578 3 779 1076 = true := by decide +kernel
theorem part3580 : scan (.fork 48 deck) 1 6 5 f3580 3 979 1078 = true := by decide +kernel
theorem part3583 : scan (.fork 48 deck) 1 6 5 f3583 3 1279 1081 = true := by decide +kernel
theorem part3584 : scan (.fork 48 deck) 1 6 5 f3584 3 1379 1082 = true := by decide +kernel
theorem part3585 : scan (.fork 48 deck) 1 6 5 f3585 3 1479 1083 = true := by decide +kernel
theorem part3586 : scan (.fork 48 deck) 1 6 5 f3586 3 1579 1084 = true := by decide +kernel
theorem part3588 : scan (.fork 48 deck) 1 6 5 f3588 3 1779 1086 = true := by decide +kernel
theorem part3589 : scan (.fork 48 deck) 1 6 5 f3589 3 1879 1087 = true := by decide +kernel
theorem part3590 : scan (.fork 48 deck) 1 6 5 f3590 3 1979 1088 = true := by decide +kernel
theorem part188 : scan (.fork 48 deck) 1 6 6 f188 2 179 107 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3573
  · apply takeCell
    · decide +kernel
    · exact part3574
  · apply takeCell
    · decide +kernel
    · exact part3575
  · apply takeCell
    · decide +kernel
    · exact part3576
  · apply takeCell
    · decide +kernel
    · exact part3577
  · apply takeCell
    · decide +kernel
    · exact part3578
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3580
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3583
  · apply takeCell
    · decide +kernel
    · exact part3584
  · apply takeCell
    · decide +kernel
    · exact part3585
  · apply takeCell
    · decide +kernel
    · exact part3586
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3588
  · apply takeCell
    · decide +kernel
    · exact part3589
  · apply takeCell
    · decide +kernel
    · exact part3590

theorem part3600 : scan (.fork 48 deck) 1 6 5 f3600 3 1089 1089 = true := by decide +kernel
theorem part3601 : scan (.fork 48 deck) 1 6 5 f3601 3 1189 1090 = true := by decide +kernel
theorem part3602 : scan (.fork 48 deck) 1 6 5 f3602 3 1289 1091 = true := by decide +kernel
theorem part3603 : scan (.fork 48 deck) 1 6 5 f3603 3 1389 1092 = true := by decide +kernel
theorem part3604 : scan (.fork 48 deck) 1 6 5 f3604 3 1489 1093 = true := by decide +kernel
theorem part3605 : scan (.fork 48 deck) 1 6 5 f3605 3 1589 1094 = true := by decide +kernel
theorem part3606 : scan (.fork 48 deck) 1 6 5 f3606 3 1689 1095 = true := by decide +kernel
theorem part3607 : scan (.fork 48 deck) 1 6 5 f3607 3 1789 1096 = true := by decide +kernel
theorem part3608 : scan (.fork 48 deck) 1 6 5 f3608 3 1889 1097 = true := by decide +kernel
theorem part3609 : scan (.fork 48 deck) 1 6 5 f3609 3 1989 1098 = true := by decide +kernel
theorem part189 : scan (.fork 48 deck) 1 6 6 f189 2 189 108 = true := by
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
    · exact part3600
  · apply takeCell
    · decide +kernel
    · exact part3601
  · apply takeCell
    · decide +kernel
    · exact part3602
  · apply takeCell
    · decide +kernel
    · exact part3603
  · apply takeCell
    · decide +kernel
    · exact part3604
  · apply takeCell
    · decide +kernel
    · exact part3605
  · apply takeCell
    · decide +kernel
    · exact part3606
  · apply takeCell
    · decide +kernel
    · exact part3607
  · apply takeCell
    · decide +kernel
    · exact part3608
  · apply takeCell
    · decide +kernel
    · exact part3609

theorem part9 : scan (.fork 48 deck) 1 6 7 f9 1 9 9 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part171
  · apply takeCell
    · decide +kernel
    · exact part172
  · apply takeCell
    · decide +kernel
    · exact part173
  · apply takeCell
    · decide +kernel
    · exact part174
  · apply takeCell
    · decide +kernel
    · exact part175
  · apply takeCell
    · decide +kernel
    · exact part176
  · apply takeCell
    · decide +kernel
    · exact part177
  · apply takeCell
    · decide +kernel
    · exact part178
  · apply takeCell
    · decide +kernel
    · exact part179
  · apply takeCell
    · decide +kernel
    · exact part180
  · apply takeCell
    · decide +kernel
    · exact part181
  · apply takeCell
    · decide +kernel
    · exact part182
  · apply takeCell
    · decide +kernel
    · exact part183
  · apply takeCell
    · decide +kernel
    · exact part184
  · apply takeCell
    · decide +kernel
    · exact part185
  · apply takeCell
    · decide +kernel
    · exact part186
  · apply takeCell
    · decide +kernel
    · exact part187
  · apply takeCell
    · decide +kernel
    · exact part188
  · apply takeCell
    · decide +kernel
    · exact part189

theorem part3610 : scan (.fork 48 deck) 1 6 5 f3610 3 10 1000 = true := by decide +kernel
theorem part3611 : scan (.fork 48 deck) 1 6 5 f3611 3 110 1001 = true := by decide +kernel
theorem part68628 : scan (.fork 48 deck) 1 6 4 f68628 4 210 10020 = true := by decide +kernel
theorem part68629 : scan (.fork 48 deck) 1 6 4 f68629 4 1210 10021 = true := by decide +kernel
theorem part68630 : scan (.fork 48 deck) 1 6 4 f68630 4 2210 10022 = true := by decide +kernel
theorem part68631 : scan (.fork 48 deck) 1 6 4 f68631 4 3210 10023 = true := by decide +kernel
theorem part68632 : scan (.fork 48 deck) 1 6 4 f68632 4 4210 10024 = true := by decide +kernel
theorem part68633 : scan (.fork 48 deck) 1 6 4 f68633 4 5210 10025 = true := by decide +kernel
theorem part68634 : scan (.fork 48 deck) 1 6 4 f68634 4 6210 10026 = true := by decide +kernel
theorem part68636 : scan (.fork 48 deck) 1 6 4 f68636 4 8210 10028 = true := by decide +kernel
theorem part68637 : scan (.fork 48 deck) 1 6 4 f68637 4 9210 10029 = true := by decide +kernel
theorem part68639 : scan (.fork 48 deck) 1 6 4 f68639 4 11210 10031 = true := by decide +kernel
theorem part3612 : scan (.fork 48 deck) 1 6 5 f3612 3 210 1002 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68636
  · apply takeCell
    · decide +kernel
    · exact part68637
  · decide +kernel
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

theorem part3613 : scan (.fork 48 deck) 1 6 5 f3613 3 310 1003 = true := by decide +kernel
theorem part3614 : scan (.fork 48 deck) 1 6 5 f3614 3 410 1004 = true := by decide +kernel
theorem part3615 : scan (.fork 48 deck) 1 6 5 f3615 3 510 1005 = true := by decide +kernel
theorem part3616 : scan (.fork 48 deck) 1 6 5 f3616 3 610 1006 = true := by decide +kernel
theorem part3617 : scan (.fork 48 deck) 1 6 5 f3617 3 710 1007 = true := by decide +kernel
theorem part3619 : scan (.fork 48 deck) 1 6 5 f3619 3 910 1009 = true := by decide +kernel
theorem part190 : scan (.fork 48 deck) 1 6 6 f190 2 10 100 = true := by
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
  · decide +kernel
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

theorem part3631 : scan (.fork 48 deck) 1 6 5 f3631 3 220 1012 = true := by decide +kernel
theorem part3632 : scan (.fork 48 deck) 1 6 5 f3632 3 320 1013 = true := by decide +kernel
theorem part3633 : scan (.fork 48 deck) 1 6 5 f3633 3 420 1014 = true := by decide +kernel
theorem part3635 : scan (.fork 48 deck) 1 6 5 f3635 3 620 1016 = true := by decide +kernel
theorem part3636 : scan (.fork 48 deck) 1 6 5 f3636 3 720 1017 = true := by decide +kernel
theorem part3637 : scan (.fork 48 deck) 1 6 5 f3637 3 820 1018 = true := by decide +kernel
theorem part3638 : scan (.fork 48 deck) 1 6 5 f3638 3 920 1019 = true := by decide +kernel
theorem part3639 : scan (.fork 48 deck) 1 6 5 f3639 3 1020 1020 = true := by decide +kernel
theorem part3644 : scan (.fork 48 deck) 1 6 5 f3644 3 1520 1025 = true := by decide +kernel
theorem part3645 : scan (.fork 48 deck) 1 6 5 f3645 3 1620 1026 = true := by decide +kernel
theorem part3646 : scan (.fork 48 deck) 1 6 5 f3646 3 1720 1027 = true := by decide +kernel
theorem part191 : scan (.fork 48 deck) 1 6 6 f191 2 20 101 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3631
  · apply takeCell
    · decide +kernel
    · exact part3632
  · apply takeCell
    · decide +kernel
    · exact part3633
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part3648 : scan (.fork 48 deck) 1 6 5 f3648 3 30 1020 = true := by decide +kernel
theorem part3650 : scan (.fork 48 deck) 1 6 5 f3650 3 230 1022 = true := by decide +kernel
theorem part3651 : scan (.fork 48 deck) 1 6 5 f3651 3 330 1023 = true := by decide +kernel
theorem part69392 : scan (.fork 48 deck) 1 6 4 f69392 4 4430 10244 = true := by decide +kernel
theorem part69393 : scan (.fork 48 deck) 1 6 4 f69393 4 5430 10245 = true := by decide +kernel
theorem part69400 : scan (.fork 48 deck) 1 6 4 f69400 4 12430 10252 = true := by decide +kernel
theorem part69401 : scan (.fork 48 deck) 1 6 4 f69401 4 13430 10253 = true := by decide +kernel
theorem part69402 : scan (.fork 48 deck) 1 6 4 f69402 4 14430 10254 = true := by decide +kernel
theorem part3652 : scan (.fork 48 deck) 1 6 5 f3652 3 430 1024 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69392
  · apply takeCell
    · decide +kernel
    · exact part69393
  · decide +kernel
  · decide +kernel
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

theorem part69407 : scan (.fork 48 deck) 1 6 4 f69407 4 530 10250 = true := by decide +kernel
theorem part69408 : scan (.fork 48 deck) 1 6 4 f69408 4 1530 10251 = true := by decide +kernel
theorem part69409 : scan (.fork 48 deck) 1 6 4 f69409 4 2530 10252 = true := by decide +kernel
theorem part69410 : scan (.fork 48 deck) 1 6 4 f69410 4 3530 10253 = true := by decide +kernel
theorem part69411 : scan (.fork 48 deck) 1 6 4 f69411 4 4530 10254 = true := by decide +kernel
theorem part69414 : scan (.fork 48 deck) 1 6 4 f69414 4 7530 10257 = true := by decide +kernel
theorem part69416 : scan (.fork 48 deck) 1 6 4 f69416 4 9530 10259 = true := by decide +kernel
theorem part69417 : scan (.fork 48 deck) 1 6 4 f69417 4 10530 10260 = true := by decide +kernel
theorem part69418 : scan (.fork 48 deck) 1 6 4 f69418 4 11530 10261 = true := by decide +kernel
theorem part69419 : scan (.fork 48 deck) 1 6 4 f69419 4 12530 10262 = true := by decide +kernel
theorem part3653 : scan (.fork 48 deck) 1 6 5 f3653 3 530 1025 = true := by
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69414
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3654 : scan (.fork 48 deck) 1 6 5 f3654 3 630 1026 = true := by decide +kernel
theorem part3655 : scan (.fork 48 deck) 1 6 5 f3655 3 730 1027 = true := by decide +kernel
theorem part3656 : scan (.fork 48 deck) 1 6 5 f3656 3 830 1028 = true := by decide +kernel
theorem part3657 : scan (.fork 48 deck) 1 6 5 f3657 3 930 1029 = true := by decide +kernel
theorem part69511 : scan (.fork 48 deck) 1 6 4 f69511 4 10030 10309 = true := by decide +kernel
theorem part69512 : scan (.fork 48 deck) 1 6 4 f69512 4 11030 10310 = true := by decide +kernel
theorem part69513 : scan (.fork 48 deck) 1 6 4 f69513 4 12030 10311 = true := by decide +kernel
theorem part69518 : scan (.fork 48 deck) 1 6 4 f69518 4 17030 10316 = true := by decide +kernel
theorem part69519 : scan (.fork 48 deck) 1 6 4 f69519 4 18030 10317 = true := by decide +kernel
theorem part69520 : scan (.fork 48 deck) 1 6 4 f69520 4 19030 10318 = true := by decide +kernel
theorem part3658 : scan (.fork 48 deck) 1 6 5 f3658 3 1030 1030 = true := by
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
    · exact part69511
  · apply takeCell
    · decide +kernel
    · exact part69512
  · apply takeCell
    · decide +kernel
    · exact part69513
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69518
  · apply takeCell
    · decide +kernel
    · exact part69519
  · apply takeCell
    · decide +kernel
    · exact part69520

theorem part3659 : scan (.fork 48 deck) 1 6 5 f3659 3 1130 1031 = true := by decide +kernel
theorem part69540 : scan (.fork 48 deck) 1 6 4 f69540 4 1230 10320 = true := by decide +kernel
theorem part69544 : scan (.fork 48 deck) 1 6 4 f69544 4 5230 10324 = true := by decide +kernel
theorem part69546 : scan (.fork 48 deck) 1 6 4 f69546 4 7230 10326 = true := by decide +kernel
theorem part69551 : scan (.fork 48 deck) 1 6 4 f69551 4 12230 10331 = true := by decide +kernel
theorem part69552 : scan (.fork 48 deck) 1 6 4 f69552 4 13230 10332 = true := by decide +kernel
theorem part69553 : scan (.fork 48 deck) 1 6 4 f69553 4 14230 10333 = true := by decide +kernel
theorem part3660 : scan (.fork 48 deck) 1 6 5 f3660 3 1230 1032 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part69540
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69544
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69546
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3661 : scan (.fork 48 deck) 1 6 5 f3661 3 1330 1033 = true := by decide +kernel
theorem part3662 : scan (.fork 48 deck) 1 6 5 f3662 3 1430 1034 = true := by decide +kernel
theorem part3663 : scan (.fork 48 deck) 1 6 5 f3663 3 1530 1035 = true := by decide +kernel
theorem part3664 : scan (.fork 48 deck) 1 6 5 f3664 3 1630 1036 = true := by decide +kernel
theorem part192 : scan (.fork 48 deck) 1 6 6 f192 2 30 102 = true := by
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
  · decide +kernel
  · decide +kernel

theorem part69677 : scan (.fork 48 deck) 1 6 4 f69677 4 4040 10304 = true := by decide +kernel
theorem part69678 : scan (.fork 48 deck) 1 6 4 f69678 4 5040 10305 = true := by decide +kernel
theorem part69685 : scan (.fork 48 deck) 1 6 4 f69685 4 12040 10312 = true := by decide +kernel
theorem part69686 : scan (.fork 48 deck) 1 6 4 f69686 4 13040 10313 = true := by decide +kernel
theorem part69687 : scan (.fork 48 deck) 1 6 4 f69687 4 14040 10314 = true := by decide +kernel
theorem part3667 : scan (.fork 48 deck) 1 6 5 f3667 3 40 1030 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69677
  · apply takeCell
    · decide +kernel
    · exact part69678
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part3668 : scan (.fork 48 deck) 1 6 5 f3668 3 140 1031 = true := by decide +kernel
theorem part3669 : scan (.fork 48 deck) 1 6 5 f3669 3 240 1032 = true := by decide +kernel
theorem part3670 : scan (.fork 48 deck) 1 6 5 f3670 3 340 1033 = true := by decide +kernel
theorem part3671 : scan (.fork 48 deck) 1 6 5 f3671 3 440 1034 = true := by decide +kernel
theorem part3672 : scan (.fork 48 deck) 1 6 5 f3672 3 540 1035 = true := by decide +kernel
theorem part3673 : scan (.fork 48 deck) 1 6 5 f3673 3 640 1036 = true := by decide +kernel
theorem part3674 : scan (.fork 48 deck) 1 6 5 f3674 3 740 1037 = true := by decide +kernel
theorem part3675 : scan (.fork 48 deck) 1 6 5 f3675 3 840 1038 = true := by decide +kernel
theorem part69847 : scan (.fork 48 deck) 1 6 4 f69847 4 3940 10393 = true := by decide +kernel
theorem part69848 : scan (.fork 48 deck) 1 6 4 f69848 4 4940 10394 = true := by decide +kernel
theorem part69849 : scan (.fork 48 deck) 1 6 4 f69849 4 5940 10395 = true := by decide +kernel
theorem part69850 : scan (.fork 48 deck) 1 6 4 f69850 4 6940 10396 = true := by decide +kernel
theorem part69851 : scan (.fork 48 deck) 1 6 4 f69851 4 7940 10397 = true := by decide +kernel
theorem part69853 : scan (.fork 48 deck) 1 6 4 f69853 4 9940 10399 = true := by decide +kernel
theorem part69854 : scan (.fork 48 deck) 1 6 4 f69854 4 10940 10400 = true := by decide +kernel
theorem part69855 : scan (.fork 48 deck) 1 6 4 f69855 4 11940 10401 = true := by decide +kernel
theorem part3676 : scan (.fork 48 deck) 1 6 5 f3676 3 940 1039 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part69853
  · apply takeCell
    · decide +kernel
    · exact part69854
  · apply takeCell
    · decide +kernel
    · exact part69855
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3677 : scan (.fork 48 deck) 1 6 5 f3677 3 1040 1040 = true := by decide +kernel
theorem part3678 : scan (.fork 48 deck) 1 6 5 f3678 3 1140 1041 = true := by decide +kernel
theorem part3679 : scan (.fork 48 deck) 1 6 5 f3679 3 1240 1042 = true := by decide +kernel
theorem part3680 : scan (.fork 48 deck) 1 6 5 f3680 3 1340 1043 = true := by decide +kernel
theorem part3681 : scan (.fork 48 deck) 1 6 5 f3681 3 1440 1044 = true := by decide +kernel
theorem part3682 : scan (.fork 48 deck) 1 6 5 f3682 3 1540 1045 = true := by decide +kernel
theorem part3683 : scan (.fork 48 deck) 1 6 5 f3683 3 1640 1046 = true := by decide +kernel
theorem part3684 : scan (.fork 48 deck) 1 6 5 f3684 3 1740 1047 = true := by decide +kernel
theorem part193 : scan (.fork 48 deck) 1 6 6 f193 2 40 103 = true := by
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

theorem part3690 : scan (.fork 48 deck) 1 6 5 f3690 3 450 1044 = true := by decide +kernel
theorem part3691 : scan (.fork 48 deck) 1 6 5 f3691 3 550 1045 = true := by decide +kernel
theorem part70153 : scan (.fork 48 deck) 1 6 4 f70153 4 5650 10465 = true := by decide +kernel
theorem part70154 : scan (.fork 48 deck) 1 6 4 f70154 4 6650 10466 = true := by decide +kernel
theorem part70155 : scan (.fork 48 deck) 1 6 4 f70155 4 7650 10467 = true := by decide +kernel
theorem part70156 : scan (.fork 48 deck) 1 6 4 f70156 4 8650 10468 = true := by decide +kernel
theorem part70157 : scan (.fork 48 deck) 1 6 4 f70157 4 9650 10469 = true := by decide +kernel
theorem part70162 : scan (.fork 48 deck) 1 6 4 f70162 4 14650 10474 = true := by decide +kernel
theorem part70164 : scan (.fork 48 deck) 1 6 4 f70164 4 16650 10476 = true := by decide +kernel
theorem part70166 : scan (.fork 48 deck) 1 6 4 f70166 4 18650 10478 = true := by decide +kernel
theorem part3692 : scan (.fork 48 deck) 1 6 5 f3692 3 650 1046 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70162
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70164
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70166

theorem part70170 : scan (.fork 48 deck) 1 6 4 f70170 4 3750 10473 = true := by decide +kernel
theorem part70171 : scan (.fork 48 deck) 1 6 4 f70171 4 4750 10474 = true := by decide +kernel
theorem part70172 : scan (.fork 48 deck) 1 6 4 f70172 4 5750 10475 = true := by decide +kernel
theorem part70173 : scan (.fork 48 deck) 1 6 4 f70173 4 6750 10476 = true := by decide +kernel
theorem part70174 : scan (.fork 48 deck) 1 6 4 f70174 4 7750 10477 = true := by decide +kernel
theorem part70175 : scan (.fork 48 deck) 1 6 4 f70175 4 8750 10478 = true := by decide +kernel
theorem part70176 : scan (.fork 48 deck) 1 6 4 f70176 4 9750 10479 = true := by decide +kernel
theorem part70179 : scan (.fork 48 deck) 1 6 4 f70179 4 12750 10482 = true := by decide +kernel
theorem part70180 : scan (.fork 48 deck) 1 6 4 f70180 4 13750 10483 = true := by decide +kernel
theorem part3693 : scan (.fork 48 deck) 1 6 5 f3693 3 750 1047 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70179
  · apply takeCell
    · decide +kernel
    · exact part70180
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part70189 : scan (.fork 48 deck) 1 6 4 f70189 4 3850 10483 = true := by decide +kernel
theorem part70190 : scan (.fork 48 deck) 1 6 4 f70190 4 4850 10484 = true := by decide +kernel
theorem part70191 : scan (.fork 48 deck) 1 6 4 f70191 4 5850 10485 = true := by decide +kernel
theorem part70192 : scan (.fork 48 deck) 1 6 4 f70192 4 6850 10486 = true := by decide +kernel
theorem part70194 : scan (.fork 48 deck) 1 6 4 f70194 4 8850 10488 = true := by decide +kernel
theorem part70196 : scan (.fork 48 deck) 1 6 4 f70196 4 10850 10490 = true := by decide +kernel
theorem part70197 : scan (.fork 48 deck) 1 6 4 f70197 4 11850 10491 = true := by decide +kernel
theorem part70198 : scan (.fork 48 deck) 1 6 4 f70198 4 12850 10492 = true := by decide +kernel
theorem part70200 : scan (.fork 48 deck) 1 6 4 f70200 4 14850 10494 = true := by decide +kernel
theorem part3694 : scan (.fork 48 deck) 1 6 5 f3694 3 850 1048 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70194
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70196
  · apply takeCell
    · decide +kernel
    · exact part70197
  · apply takeCell
    · decide +kernel
    · exact part70198
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70200
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3695 : scan (.fork 48 deck) 1 6 5 f3695 3 950 1049 = true := by decide +kernel
theorem part70228 : scan (.fork 48 deck) 1 6 4 f70228 4 5050 10504 = true := by decide +kernel
theorem part70229 : scan (.fork 48 deck) 1 6 4 f70229 4 6050 10505 = true := by decide +kernel
theorem part70230 : scan (.fork 48 deck) 1 6 4 f70230 4 7050 10506 = true := by decide +kernel
theorem part70231 : scan (.fork 48 deck) 1 6 4 f70231 4 8050 10507 = true := by decide +kernel
theorem part70233 : scan (.fork 48 deck) 1 6 4 f70233 4 10050 10509 = true := by decide +kernel
theorem part70234 : scan (.fork 48 deck) 1 6 4 f70234 4 11050 10510 = true := by decide +kernel
theorem part70236 : scan (.fork 48 deck) 1 6 4 f70236 4 13050 10512 = true := by decide +kernel
theorem part70237 : scan (.fork 48 deck) 1 6 4 f70237 4 14050 10513 = true := by decide +kernel
theorem part70238 : scan (.fork 48 deck) 1 6 4 f70238 4 15050 10514 = true := by decide +kernel
theorem part70239 : scan (.fork 48 deck) 1 6 4 f70239 4 16050 10515 = true := by decide +kernel
theorem part3696 : scan (.fork 48 deck) 1 6 5 f3696 3 1050 1050 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70233
  · apply takeCell
    · decide +kernel
    · exact part70234
  · decide +kernel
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

theorem part70250 : scan (.fork 48 deck) 1 6 4 f70250 4 8150 10517 = true := by decide +kernel
theorem part70251 : scan (.fork 48 deck) 1 6 4 f70251 4 9150 10518 = true := by decide +kernel
theorem part70252 : scan (.fork 48 deck) 1 6 4 f70252 4 10150 10519 = true := by decide +kernel
theorem part70255 : scan (.fork 48 deck) 1 6 4 f70255 4 13150 10522 = true := by decide +kernel
theorem part70256 : scan (.fork 48 deck) 1 6 4 f70256 4 14150 10523 = true := by decide +kernel
theorem part3697 : scan (.fork 48 deck) 1 6 5 f3697 3 1150 1051 = true := by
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
    · exact part70250
  · apply takeCell
    · decide +kernel
    · exact part70251
  · apply takeCell
    · decide +kernel
    · exact part70252
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70255
  · apply takeCell
    · decide +kernel
    · exact part70256
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3698 : scan (.fork 48 deck) 1 6 5 f3698 3 1250 1052 = true := by decide +kernel
theorem part3699 : scan (.fork 48 deck) 1 6 5 f3699 3 1350 1053 = true := by decide +kernel
theorem part70300 : scan (.fork 48 deck) 1 6 4 f70300 4 1450 10540 = true := by decide +kernel
theorem part70306 : scan (.fork 48 deck) 1 6 4 f70306 4 7450 10546 = true := by decide +kernel
theorem part70308 : scan (.fork 48 deck) 1 6 4 f70308 4 9450 10548 = true := by decide +kernel
theorem part70314 : scan (.fork 48 deck) 1 6 4 f70314 4 15450 10554 = true := by decide +kernel
theorem part70315 : scan (.fork 48 deck) 1 6 4 f70315 4 16450 10555 = true := by decide +kernel
theorem part70316 : scan (.fork 48 deck) 1 6 4 f70316 4 17450 10556 = true := by decide +kernel
theorem part70318 : scan (.fork 48 deck) 1 6 4 f70318 4 19450 10558 = true := by decide +kernel
theorem part3700 : scan (.fork 48 deck) 1 6 5 f3700 3 1450 1054 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part70300
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70306
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70308
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70314
  · apply takeCell
    · decide +kernel
    · exact part70315
  · apply takeCell
    · decide +kernel
    · exact part70316
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70318

theorem part3701 : scan (.fork 48 deck) 1 6 5 f3701 3 1550 1055 = true := by decide +kernel
theorem part70340 : scan (.fork 48 deck) 1 6 4 f70340 4 3650 10562 = true := by decide +kernel
theorem part70346 : scan (.fork 48 deck) 1 6 4 f70346 4 9650 10568 = true := by decide +kernel
theorem part70348 : scan (.fork 48 deck) 1 6 4 f70348 4 11650 10570 = true := by decide +kernel
theorem part70349 : scan (.fork 48 deck) 1 6 4 f70349 4 12650 10571 = true := by decide +kernel
theorem part70354 : scan (.fork 48 deck) 1 6 4 f70354 4 17650 10576 = true := by decide +kernel
theorem part70356 : scan (.fork 48 deck) 1 6 4 f70356 4 19650 10578 = true := by decide +kernel
theorem part3702 : scan (.fork 48 deck) 1 6 5 f3702 3 1650 1056 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70340
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70346
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70356

theorem part3703 : scan (.fork 48 deck) 1 6 5 f3703 3 1750 1057 = true := by decide +kernel
theorem part3704 : scan (.fork 48 deck) 1 6 5 f3704 3 1850 1058 = true := by decide +kernel
theorem part194 : scan (.fork 48 deck) 1 6 6 f194 2 50 104 = true := by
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

theorem part3705 : scan (.fork 48 deck) 1 6 5 f3705 3 60 1050 = true := by decide +kernel
theorem part3706 : scan (.fork 48 deck) 1 6 5 f3706 3 160 1051 = true := by decide +kernel
theorem part3707 : scan (.fork 48 deck) 1 6 5 f3707 3 260 1052 = true := by decide +kernel
theorem part3708 : scan (.fork 48 deck) 1 6 5 f3708 3 360 1053 = true := by decide +kernel
theorem part3709 : scan (.fork 48 deck) 1 6 5 f3709 3 460 1054 = true := by decide +kernel
theorem part3710 : scan (.fork 48 deck) 1 6 5 f3710 3 560 1055 = true := by decide +kernel
theorem part3711 : scan (.fork 48 deck) 1 6 5 f3711 3 660 1056 = true := by decide +kernel
theorem part3712 : scan (.fork 48 deck) 1 6 5 f3712 3 760 1057 = true := by decide +kernel
theorem part3713 : scan (.fork 48 deck) 1 6 5 f3713 3 860 1058 = true := by decide +kernel
theorem part70570 : scan (.fork 48 deck) 1 6 4 f70570 4 4960 10594 = true := by decide +kernel
theorem part70571 : scan (.fork 48 deck) 1 6 4 f70571 4 5960 10595 = true := by decide +kernel
theorem part70572 : scan (.fork 48 deck) 1 6 4 f70572 4 6960 10596 = true := by decide +kernel
theorem part70573 : scan (.fork 48 deck) 1 6 4 f70573 4 7960 10597 = true := by decide +kernel
theorem part70575 : scan (.fork 48 deck) 1 6 4 f70575 4 9960 10599 = true := by decide +kernel
theorem part70577 : scan (.fork 48 deck) 1 6 4 f70577 4 11960 10601 = true := by decide +kernel
theorem part70578 : scan (.fork 48 deck) 1 6 4 f70578 4 12960 10602 = true := by decide +kernel
theorem part70583 : scan (.fork 48 deck) 1 6 4 f70583 4 17960 10607 = true := by decide +kernel
theorem part3714 : scan (.fork 48 deck) 1 6 5 f3714 3 960 1059 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70575
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70577
  · apply takeCell
    · decide +kernel
    · exact part70578
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part70583
  · decide +kernel

theorem part3715 : scan (.fork 48 deck) 1 6 5 f3715 3 1060 1060 = true := by decide +kernel
theorem part3716 : scan (.fork 48 deck) 1 6 5 f3716 3 1160 1061 = true := by decide +kernel
theorem part3717 : scan (.fork 48 deck) 1 6 5 f3717 3 1260 1062 = true := by decide +kernel
theorem part3718 : scan (.fork 48 deck) 1 6 5 f3718 3 1360 1063 = true := by decide +kernel
theorem part3719 : scan (.fork 48 deck) 1 6 5 f3719 3 1460 1064 = true := by decide +kernel
theorem part3720 : scan (.fork 48 deck) 1 6 5 f3720 3 1560 1065 = true := by decide +kernel
theorem part195 : scan (.fork 48 deck) 1 6 6 f195 2 60 105 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3724 : scan (.fork 48 deck) 1 6 5 f3724 3 70 1060 = true := by decide +kernel
theorem part3732 : scan (.fork 48 deck) 1 6 5 f3732 3 870 1068 = true := by decide +kernel
theorem part3734 : scan (.fork 48 deck) 1 6 5 f3734 3 1070 1070 = true := by decide +kernel
theorem part3735 : scan (.fork 48 deck) 1 6 5 f3735 3 1170 1071 = true := by decide +kernel
theorem part3736 : scan (.fork 48 deck) 1 6 5 f3736 3 1270 1072 = true := by decide +kernel
theorem part3737 : scan (.fork 48 deck) 1 6 5 f3737 3 1370 1073 = true := by decide +kernel
theorem part3738 : scan (.fork 48 deck) 1 6 5 f3738 3 1470 1074 = true := by decide +kernel
theorem part3739 : scan (.fork 48 deck) 1 6 5 f3739 3 1570 1075 = true := by decide +kernel
theorem part196 : scan (.fork 48 deck) 1 6 6 f196 2 70 106 = true := by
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3732
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3752 : scan (.fork 48 deck) 1 6 5 f3752 3 980 1079 = true := by decide +kernel
theorem part3753 : scan (.fork 48 deck) 1 6 5 f3753 3 1080 1080 = true := by decide +kernel
theorem part3754 : scan (.fork 48 deck) 1 6 5 f3754 3 1180 1081 = true := by decide +kernel
theorem part3755 : scan (.fork 48 deck) 1 6 5 f3755 3 1280 1082 = true := by decide +kernel
theorem part3756 : scan (.fork 48 deck) 1 6 5 f3756 3 1380 1083 = true := by decide +kernel
theorem part3757 : scan (.fork 48 deck) 1 6 5 f3757 3 1480 1084 = true := by decide +kernel
theorem part3758 : scan (.fork 48 deck) 1 6 5 f3758 3 1580 1085 = true := by decide +kernel
theorem part3759 : scan (.fork 48 deck) 1 6 5 f3759 3 1680 1086 = true := by decide +kernel
theorem part3760 : scan (.fork 48 deck) 1 6 5 f3760 3 1780 1087 = true := by decide +kernel
theorem part197 : scan (.fork 48 deck) 1 6 6 f197 2 80 107 = true := by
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

theorem part3770 : scan (.fork 48 deck) 1 6 5 f3770 3 890 1088 = true := by decide +kernel
theorem part3772 : scan (.fork 48 deck) 1 6 5 f3772 3 1090 1090 = true := by decide +kernel
theorem part3773 : scan (.fork 48 deck) 1 6 5 f3773 3 1190 1091 = true := by decide +kernel
theorem part3774 : scan (.fork 48 deck) 1 6 5 f3774 3 1290 1092 = true := by decide +kernel
theorem part3775 : scan (.fork 48 deck) 1 6 5 f3775 3 1390 1093 = true := by decide +kernel
theorem part3776 : scan (.fork 48 deck) 1 6 5 f3776 3 1490 1094 = true := by decide +kernel
theorem part3777 : scan (.fork 48 deck) 1 6 5 f3777 3 1590 1095 = true := by decide +kernel
theorem part3778 : scan (.fork 48 deck) 1 6 5 f3778 3 1690 1096 = true := by decide +kernel
theorem part3779 : scan (.fork 48 deck) 1 6 5 f3779 3 1790 1097 = true := by decide +kernel
theorem part3780 : scan (.fork 48 deck) 1 6 5 f3780 3 1890 1098 = true := by decide +kernel
theorem part198 : scan (.fork 48 deck) 1 6 6 f198 2 90 108 = true := by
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
  · decide +kernel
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

theorem part3781 : scan (.fork 48 deck) 1 6 5 f3781 3 100 1090 = true := by decide +kernel
theorem part3786 : scan (.fork 48 deck) 1 6 5 f3786 3 600 1095 = true := by decide +kernel
theorem part3788 : scan (.fork 48 deck) 1 6 5 f3788 3 800 1097 = true := by decide +kernel
theorem part3789 : scan (.fork 48 deck) 1 6 5 f3789 3 900 1098 = true := by decide +kernel
theorem part3790 : scan (.fork 48 deck) 1 6 5 f3790 3 1000 1099 = true := by decide +kernel
theorem part199 : scan (.fork 48 deck) 1 6 6 f199 2 100 109 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3781
  · decide +kernel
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

theorem part3802 : scan (.fork 48 deck) 1 6 5 f3802 3 310 1102 = true := by decide +kernel
theorem part3803 : scan (.fork 48 deck) 1 6 5 f3803 3 410 1103 = true := by decide +kernel
theorem part3804 : scan (.fork 48 deck) 1 6 5 f3804 3 510 1104 = true := by decide +kernel
theorem part3806 : scan (.fork 48 deck) 1 6 5 f3806 3 710 1106 = true := by decide +kernel
theorem part3808 : scan (.fork 48 deck) 1 6 5 f3808 3 910 1108 = true := by decide +kernel
theorem part3810 : scan (.fork 48 deck) 1 6 5 f3810 3 1110 1110 = true := by decide +kernel
theorem part3811 : scan (.fork 48 deck) 1 6 5 f3811 3 1210 1111 = true := by decide +kernel
theorem part3812 : scan (.fork 48 deck) 1 6 5 f3812 3 1310 1112 = true := by decide +kernel
theorem part3813 : scan (.fork 48 deck) 1 6 5 f3813 3 1410 1113 = true := by decide +kernel
theorem part3814 : scan (.fork 48 deck) 1 6 5 f3814 3 1510 1114 = true := by decide +kernel
theorem part3816 : scan (.fork 48 deck) 1 6 5 f3816 3 1710 1116 = true := by decide +kernel
theorem part3818 : scan (.fork 48 deck) 1 6 5 f3818 3 1910 1118 = true := by decide +kernel
theorem part200 : scan (.fork 48 deck) 1 6 6 f200 2 110 110 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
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

theorem part3819 : scan (.fork 48 deck) 1 6 5 f3819 3 120 1110 = true := by decide +kernel
theorem part3820 : scan (.fork 48 deck) 1 6 5 f3820 3 220 1111 = true := by decide +kernel
theorem part3821 : scan (.fork 48 deck) 1 6 5 f3821 3 320 1112 = true := by decide +kernel
theorem part3822 : scan (.fork 48 deck) 1 6 5 f3822 3 420 1113 = true := by decide +kernel
theorem part3826 : scan (.fork 48 deck) 1 6 5 f3826 3 820 1117 = true := by decide +kernel
theorem part3827 : scan (.fork 48 deck) 1 6 5 f3827 3 920 1118 = true := by decide +kernel
theorem part72741 : scan (.fork 48 deck) 1 6 4 f72741 4 10020 11199 = true := by decide +kernel
theorem part72742 : scan (.fork 48 deck) 1 6 4 f72742 4 11020 11200 = true := by decide +kernel
theorem part72743 : scan (.fork 48 deck) 1 6 4 f72743 4 12020 11201 = true := by decide +kernel
theorem part72744 : scan (.fork 48 deck) 1 6 4 f72744 4 13020 11202 = true := by decide +kernel
theorem part72749 : scan (.fork 48 deck) 1 6 4 f72749 4 18020 11207 = true := by decide +kernel
theorem part3828 : scan (.fork 48 deck) 1 6 5 f3828 3 1020 1119 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part72749
  · decide +kernel

theorem part3829 : scan (.fork 48 deck) 1 6 5 f3829 3 1120 1120 = true := by decide +kernel
theorem part3830 : scan (.fork 48 deck) 1 6 5 f3830 3 1220 1121 = true := by decide +kernel
theorem part3834 : scan (.fork 48 deck) 1 6 5 f3834 3 1620 1125 = true := by decide +kernel
theorem part3835 : scan (.fork 48 deck) 1 6 5 f3835 3 1720 1126 = true := by decide +kernel
theorem part3836 : scan (.fork 48 deck) 1 6 5 f3836 3 1820 1127 = true := by decide +kernel
theorem part201 : scan (.fork 48 deck) 1 6 6 f201 2 120 111 = true := by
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
  · decide +kernel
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

theorem part3842 : scan (.fork 48 deck) 1 6 5 f3842 3 530 1124 = true := by decide +kernel
theorem part3843 : scan (.fork 48 deck) 1 6 5 f3843 3 630 1125 = true := by decide +kernel
theorem part3844 : scan (.fork 48 deck) 1 6 5 f3844 3 730 1126 = true := by decide +kernel
theorem part3845 : scan (.fork 48 deck) 1 6 5 f3845 3 830 1127 = true := by decide +kernel
theorem part3846 : scan (.fork 48 deck) 1 6 5 f3846 3 930 1128 = true := by decide +kernel
theorem part3847 : scan (.fork 48 deck) 1 6 5 f3847 3 1030 1129 = true := by decide +kernel
theorem part3848 : scan (.fork 48 deck) 1 6 5 f3848 3 1130 1130 = true := by decide +kernel
theorem part3850 : scan (.fork 48 deck) 1 6 5 f3850 3 1330 1132 = true := by decide +kernel
theorem part3851 : scan (.fork 48 deck) 1 6 5 f3851 3 1430 1133 = true := by decide +kernel
theorem part3852 : scan (.fork 48 deck) 1 6 5 f3852 3 1530 1134 = true := by decide +kernel
theorem part3853 : scan (.fork 48 deck) 1 6 5 f3853 3 1630 1135 = true := by decide +kernel
theorem part3854 : scan (.fork 48 deck) 1 6 5 f3854 3 1730 1136 = true := by decide +kernel
theorem part3855 : scan (.fork 48 deck) 1 6 5 f3855 3 1830 1137 = true := by decide +kernel
theorem part3856 : scan (.fork 48 deck) 1 6 5 f3856 3 1930 1138 = true := by decide +kernel
theorem part202 : scan (.fork 48 deck) 1 6 6 f202 2 130 112 = true := by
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
  · decide +kernel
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

theorem part3857 : scan (.fork 48 deck) 1 6 5 f3857 3 140 1130 = true := by decide +kernel
theorem part3858 : scan (.fork 48 deck) 1 6 5 f3858 3 240 1131 = true := by decide +kernel
theorem part3859 : scan (.fork 48 deck) 1 6 5 f3859 3 340 1132 = true := by decide +kernel
theorem part3860 : scan (.fork 48 deck) 1 6 5 f3860 3 440 1133 = true := by decide +kernel
theorem part3861 : scan (.fork 48 deck) 1 6 5 f3861 3 540 1134 = true := by decide +kernel
theorem part3862 : scan (.fork 48 deck) 1 6 5 f3862 3 640 1135 = true := by decide +kernel
theorem part3864 : scan (.fork 48 deck) 1 6 5 f3864 3 840 1137 = true := by decide +kernel
theorem part3866 : scan (.fork 48 deck) 1 6 5 f3866 3 1040 1139 = true := by decide +kernel
theorem part3867 : scan (.fork 48 deck) 1 6 5 f3867 3 1140 1140 = true := by decide +kernel
theorem part3868 : scan (.fork 48 deck) 1 6 5 f3868 3 1240 1141 = true := by decide +kernel
theorem part3869 : scan (.fork 48 deck) 1 6 5 f3869 3 1340 1142 = true := by decide +kernel
theorem part203 : scan (.fork 48 deck) 1 6 6 f203 2 140 113 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3876 : scan (.fork 48 deck) 1 6 5 f3876 3 150 1140 = true := by decide +kernel
theorem part3877 : scan (.fork 48 deck) 1 6 5 f3877 3 250 1141 = true := by decide +kernel
theorem part3878 : scan (.fork 48 deck) 1 6 5 f3878 3 350 1142 = true := by decide +kernel
theorem part3879 : scan (.fork 48 deck) 1 6 5 f3879 3 450 1143 = true := by decide +kernel
theorem part3880 : scan (.fork 48 deck) 1 6 5 f3880 3 550 1144 = true := by decide +kernel
theorem part3881 : scan (.fork 48 deck) 1 6 5 f3881 3 650 1145 = true := by decide +kernel
theorem part3882 : scan (.fork 48 deck) 1 6 5 f3882 3 750 1146 = true := by decide +kernel
theorem part3884 : scan (.fork 48 deck) 1 6 5 f3884 3 950 1148 = true := by decide +kernel
theorem part3885 : scan (.fork 48 deck) 1 6 5 f3885 3 1050 1149 = true := by decide +kernel
theorem part3886 : scan (.fork 48 deck) 1 6 5 f3886 3 1150 1150 = true := by decide +kernel
theorem part3887 : scan (.fork 48 deck) 1 6 5 f3887 3 1250 1151 = true := by decide +kernel
theorem part73882 : scan (.fork 48 deck) 1 6 4 f73882 4 11350 11530 = true := by decide +kernel
theorem part73886 : scan (.fork 48 deck) 1 6 4 f73886 4 15350 11534 = true := by decide +kernel
theorem part73888 : scan (.fork 48 deck) 1 6 4 f73888 4 17350 11536 = true := by decide +kernel
theorem part73890 : scan (.fork 48 deck) 1 6 4 f73890 4 19350 11538 = true := by decide +kernel
theorem part3888 : scan (.fork 48 deck) 1 6 5 f3888 3 1350 1152 = true := by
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
    · exact part73882
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73886
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73888
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part73890

theorem part3889 : scan (.fork 48 deck) 1 6 5 f3889 3 1450 1153 = true := by decide +kernel
theorem part3890 : scan (.fork 48 deck) 1 6 5 f3890 3 1550 1154 = true := by decide +kernel
theorem part3891 : scan (.fork 48 deck) 1 6 5 f3891 3 1650 1155 = true := by decide +kernel
theorem part3892 : scan (.fork 48 deck) 1 6 5 f3892 3 1750 1156 = true := by decide +kernel
theorem part3893 : scan (.fork 48 deck) 1 6 5 f3893 3 1850 1157 = true := by decide +kernel
theorem part3894 : scan (.fork 48 deck) 1 6 5 f3894 3 1950 1158 = true := by decide +kernel
theorem part204 : scan (.fork 48 deck) 1 6 6 f204 2 150 114 = true := by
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

theorem part3895 : scan (.fork 48 deck) 1 6 5 f3895 3 160 1150 = true := by decide +kernel
theorem part74024 : scan (.fork 48 deck) 1 6 4 f74024 4 260 11510 = true := by decide +kernel
theorem part74027 : scan (.fork 48 deck) 1 6 4 f74027 4 3260 11513 = true := by decide +kernel
theorem part74028 : scan (.fork 48 deck) 1 6 4 f74028 4 4260 11514 = true := by decide +kernel
theorem part74032 : scan (.fork 48 deck) 1 6 4 f74032 4 8260 11518 = true := by decide +kernel
theorem part74036 : scan (.fork 48 deck) 1 6 4 f74036 4 12260 11522 = true := by decide +kernel
theorem part74038 : scan (.fork 48 deck) 1 6 4 f74038 4 14260 11524 = true := by decide +kernel
theorem part3896 : scan (.fork 48 deck) 1 6 5 f3896 3 260 1151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part74024
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74027
  · apply takeCell
    · decide +kernel
    · exact part74028
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74032
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74036
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74038
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part74176 : scan (.fork 48 deck) 1 6 4 f74176 4 1060 11590 = true := by decide +kernel
theorem part74177 : scan (.fork 48 deck) 1 6 4 f74177 4 2060 11591 = true := by decide +kernel
theorem part74178 : scan (.fork 48 deck) 1 6 4 f74178 4 3060 11592 = true := by decide +kernel
theorem part74182 : scan (.fork 48 deck) 1 6 4 f74182 4 7060 11596 = true := by decide +kernel
theorem part74185 : scan (.fork 48 deck) 1 6 4 f74185 4 10060 11599 = true := by decide +kernel
theorem part74186 : scan (.fork 48 deck) 1 6 4 f74186 4 11060 11600 = true := by decide +kernel
theorem part74187 : scan (.fork 48 deck) 1 6 4 f74187 4 12060 11601 = true := by decide +kernel
theorem part74189 : scan (.fork 48 deck) 1 6 4 f74189 4 14060 11603 = true := by decide +kernel
theorem part3904 : scan (.fork 48 deck) 1 6 5 f3904 3 1060 1159 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part74182
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part205 : scan (.fork 48 deck) 1 6 6 f205 2 160 115 = true := by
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

theorem part3920 : scan (.fork 48 deck) 1 6 5 f3920 3 770 1166 = true := by decide +kernel
theorem part3926 : scan (.fork 48 deck) 1 6 5 f3926 3 1370 1172 = true := by decide +kernel
theorem part3927 : scan (.fork 48 deck) 1 6 5 f3927 3 1470 1173 = true := by decide +kernel
theorem part3928 : scan (.fork 48 deck) 1 6 5 f3928 3 1570 1174 = true := by decide +kernel
theorem part3929 : scan (.fork 48 deck) 1 6 5 f3929 3 1670 1175 = true := by decide +kernel
theorem part3930 : scan (.fork 48 deck) 1 6 5 f3930 3 1770 1176 = true := by decide +kernel
theorem part3931 : scan (.fork 48 deck) 1 6 5 f3931 3 1870 1177 = true := by decide +kernel
theorem part206 : scan (.fork 48 deck) 1 6 6 f206 2 170 116 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part207 : scan (.fork 48 deck) 1 6 6 f207 2 180 117 = true := by decide +kernel
theorem part3958 : scan (.fork 48 deck) 1 6 5 f3958 3 790 1186 = true := by decide +kernel
theorem part3959 : scan (.fork 48 deck) 1 6 5 f3959 3 890 1187 = true := by decide +kernel
theorem part3960 : scan (.fork 48 deck) 1 6 5 f3960 3 990 1188 = true := by decide +kernel
theorem part3961 : scan (.fork 48 deck) 1 6 5 f3961 3 1090 1189 = true := by decide +kernel
theorem part3962 : scan (.fork 48 deck) 1 6 5 f3962 3 1190 1190 = true := by decide +kernel
theorem part3963 : scan (.fork 48 deck) 1 6 5 f3963 3 1290 1191 = true := by decide +kernel
theorem part3964 : scan (.fork 48 deck) 1 6 5 f3964 3 1390 1192 = true := by decide +kernel
theorem part3965 : scan (.fork 48 deck) 1 6 5 f3965 3 1490 1193 = true := by decide +kernel
theorem part3966 : scan (.fork 48 deck) 1 6 5 f3966 3 1590 1194 = true := by decide +kernel
theorem part3968 : scan (.fork 48 deck) 1 6 5 f3968 3 1790 1196 = true := by decide +kernel
theorem part3969 : scan (.fork 48 deck) 1 6 5 f3969 3 1890 1197 = true := by decide +kernel
theorem part75432 : scan (.fork 48 deck) 1 6 4 f75432 4 3990 11982 = true := by decide +kernel
theorem part75434 : scan (.fork 48 deck) 1 6 4 f75434 4 5990 11984 = true := by decide +kernel
theorem part75436 : scan (.fork 48 deck) 1 6 4 f75436 4 7990 11986 = true := by decide +kernel
theorem part75440 : scan (.fork 48 deck) 1 6 4 f75440 4 11990 11990 = true := by decide +kernel
theorem part75441 : scan (.fork 48 deck) 1 6 4 f75441 4 12990 11991 = true := by decide +kernel
theorem part75448 : scan (.fork 48 deck) 1 6 4 f75448 4 19990 11998 = true := by decide +kernel
theorem part3970 : scan (.fork 48 deck) 1 6 5 f3970 3 1990 1198 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75440
  · apply takeCell
    · decide +kernel
    · exact part75441
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part75448

theorem part208 : scan (.fork 48 deck) 1 6 6 f208 2 190 118 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3968
  · apply takeCell
    · decide +kernel
    · exact part3969
  · apply takeCell
    · decide +kernel
    · exact part3970

theorem part10 : scan (.fork 48 deck) 1 6 7 f10 1 10 10 = true := by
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

theorem part3975 : scan (.fork 48 deck) 1 6 5 f3975 3 411 1104 = true := by decide +kernel
theorem part3976 : scan (.fork 48 deck) 1 6 5 f3976 3 511 1105 = true := by decide +kernel
theorem part3978 : scan (.fork 48 deck) 1 6 5 f3978 3 711 1107 = true := by decide +kernel
theorem part3980 : scan (.fork 48 deck) 1 6 5 f3980 3 911 1109 = true := by decide +kernel
theorem part3982 : scan (.fork 48 deck) 1 6 5 f3982 3 1111 1111 = true := by decide +kernel
theorem part3984 : scan (.fork 48 deck) 1 6 5 f3984 3 1311 1113 = true := by decide +kernel
theorem part3987 : scan (.fork 48 deck) 1 6 5 f3987 3 1611 1116 = true := by decide +kernel
theorem part3989 : scan (.fork 48 deck) 1 6 5 f3989 3 1811 1118 = true := by decide +kernel
theorem part209 : scan (.fork 48 deck) 1 6 6 f209 2 11 110 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3978
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3987
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3989

theorem part210 : scan (.fork 48 deck) 1 6 6 f210 2 21 111 = true := by decide +kernel
theorem part211 : scan (.fork 48 deck) 1 6 6 f211 2 31 112 = true := by decide +kernel
theorem part212 : scan (.fork 48 deck) 1 6 6 f212 2 41 113 = true := by decide +kernel
theorem part214 : scan (.fork 48 deck) 1 6 6 f214 2 61 115 = true := by decide +kernel
theorem part4111 : scan (.fork 48 deck) 1 6 5 f4111 3 781 1177 = true := by decide +kernel
theorem part4112 : scan (.fork 48 deck) 1 6 5 f4112 3 881 1178 = true := by decide +kernel
theorem part4114 : scan (.fork 48 deck) 1 6 5 f4114 3 1081 1180 = true := by decide +kernel
theorem part4120 : scan (.fork 48 deck) 1 6 5 f4120 3 1681 1186 = true := by decide +kernel
theorem part4121 : scan (.fork 48 deck) 1 6 5 f4121 3 1781 1187 = true := by decide +kernel
theorem part216 : scan (.fork 48 deck) 1 6 6 f216 2 81 117 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4114
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4120
  · apply takeCell
    · decide +kernel
    · exact part4121
  · decide +kernel

theorem part4127 : scan (.fork 48 deck) 1 6 5 f4127 3 491 1184 = true := by decide +kernel
theorem part4128 : scan (.fork 48 deck) 1 6 5 f4128 3 591 1185 = true := by decide +kernel
theorem part4129 : scan (.fork 48 deck) 1 6 5 f4129 3 691 1186 = true := by decide +kernel
theorem part4130 : scan (.fork 48 deck) 1 6 5 f4130 3 791 1187 = true := by decide +kernel
theorem part4132 : scan (.fork 48 deck) 1 6 5 f4132 3 991 1189 = true := by decide +kernel
theorem part78584 : scan (.fork 48 deck) 1 6 4 f78584 4 1391 11930 = true := by decide +kernel
theorem part78588 : scan (.fork 48 deck) 1 6 4 f78588 4 5391 11934 = true := by decide +kernel
theorem part78589 : scan (.fork 48 deck) 1 6 4 f78589 4 6391 11935 = true := by decide +kernel
theorem part78590 : scan (.fork 48 deck) 1 6 4 f78590 4 7391 11936 = true := by decide +kernel
theorem part78592 : scan (.fork 48 deck) 1 6 4 f78592 4 9391 11938 = true := by decide +kernel
theorem part78598 : scan (.fork 48 deck) 1 6 4 f78598 4 15391 11944 = true := by decide +kernel
theorem part4136 : scan (.fork 48 deck) 1 6 5 f4136 3 1391 1193 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78592
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78598
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4137 : scan (.fork 48 deck) 1 6 5 f4137 3 1491 1194 = true := by decide +kernel
theorem part4138 : scan (.fork 48 deck) 1 6 5 f4138 3 1591 1195 = true := by decide +kernel
theorem part4141 : scan (.fork 48 deck) 1 6 5 f4141 3 1891 1198 = true := by decide +kernel
theorem part217 : scan (.fork 48 deck) 1 6 6 f217 2 91 118 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4132
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part78698 : scan (.fork 48 deck) 1 6 4 f78698 4 101 11900 = true := by decide +kernel
theorem part78703 : scan (.fork 48 deck) 1 6 4 f78703 4 5101 11905 = true := by decide +kernel
theorem part78704 : scan (.fork 48 deck) 1 6 4 f78704 4 6101 11906 = true := by decide +kernel
theorem part78711 : scan (.fork 48 deck) 1 6 4 f78711 4 13101 11913 = true := by decide +kernel
theorem part78712 : scan (.fork 48 deck) 1 6 4 f78712 4 14101 11914 = true := by decide +kernel
theorem part78713 : scan (.fork 48 deck) 1 6 4 f78713 4 15101 11915 = true := by decide +kernel
theorem part4142 : scan (.fork 48 deck) 1 6 5 f4142 3 101 1190 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part78698
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part78703
  · apply takeCell
    · decide +kernel
    · exact part78704
  · decide +kernel
  · decide +kernel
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

theorem part4143 : scan (.fork 48 deck) 1 6 5 f4143 3 201 1191 = true := by decide +kernel
theorem part4144 : scan (.fork 48 deck) 1 6 5 f4144 3 301 1192 = true := by decide +kernel
theorem part4145 : scan (.fork 48 deck) 1 6 5 f4145 3 401 1193 = true := by decide +kernel
theorem part4146 : scan (.fork 48 deck) 1 6 5 f4146 3 501 1194 = true := by decide +kernel
theorem part4147 : scan (.fork 48 deck) 1 6 5 f4147 3 601 1195 = true := by decide +kernel
theorem part4148 : scan (.fork 48 deck) 1 6 5 f4148 3 701 1196 = true := by decide +kernel
theorem part4149 : scan (.fork 48 deck) 1 6 5 f4149 3 801 1197 = true := by decide +kernel
theorem part4150 : scan (.fork 48 deck) 1 6 5 f4150 3 901 1198 = true := by decide +kernel
theorem part78869 : scan (.fork 48 deck) 1 6 4 f78869 4 1001 11990 = true := by decide +kernel
theorem part78870 : scan (.fork 48 deck) 1 6 4 f78870 4 2001 11991 = true := by decide +kernel
theorem part78871 : scan (.fork 48 deck) 1 6 4 f78871 4 3001 11992 = true := by decide +kernel
theorem part78878 : scan (.fork 48 deck) 1 6 4 f78878 4 10001 11999 = true := by decide +kernel
theorem part78879 : scan (.fork 48 deck) 1 6 4 f78879 4 11001 12000 = true := by decide +kernel
theorem part78880 : scan (.fork 48 deck) 1 6 4 f78880 4 12001 12001 = true := by decide +kernel
theorem part4151 : scan (.fork 48 deck) 1 6 5 f4151 3 1001 1199 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4152 : scan (.fork 48 deck) 1 6 5 f4152 3 1101 1200 = true := by decide +kernel
theorem part4153 : scan (.fork 48 deck) 1 6 5 f4153 3 1201 1201 = true := by decide +kernel
theorem part4154 : scan (.fork 48 deck) 1 6 5 f4154 3 1301 1202 = true := by decide +kernel
theorem part4155 : scan (.fork 48 deck) 1 6 5 f4155 3 1401 1203 = true := by decide +kernel
theorem part4156 : scan (.fork 48 deck) 1 6 5 f4156 3 1501 1204 = true := by decide +kernel
theorem part4157 : scan (.fork 48 deck) 1 6 5 f4157 3 1601 1205 = true := by decide +kernel
theorem part4158 : scan (.fork 48 deck) 1 6 5 f4158 3 1701 1206 = true := by decide +kernel
theorem part4159 : scan (.fork 48 deck) 1 6 5 f4159 3 1801 1207 = true := by decide +kernel
theorem part4160 : scan (.fork 48 deck) 1 6 5 f4160 3 1901 1208 = true := by decide +kernel
theorem part218 : scan (.fork 48 deck) 1 6 6 f218 2 101 119 = true := by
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

theorem part219 : scan (.fork 48 deck) 1 6 6 f219 2 111 120 = true := by decide +kernel
theorem part220 : scan (.fork 48 deck) 1 6 6 f220 2 121 121 = true := by decide +kernel
theorem part4271 : scan (.fork 48 deck) 1 6 5 f4271 3 1661 1265 = true := by decide +kernel
theorem part4272 : scan (.fork 48 deck) 1 6 5 f4272 3 1761 1266 = true := by decide +kernel
theorem part4273 : scan (.fork 48 deck) 1 6 5 f4273 3 1861 1267 = true := by decide +kernel
theorem part4274 : scan (.fork 48 deck) 1 6 5 f4274 3 1961 1268 = true := by decide +kernel
theorem part224 : scan (.fork 48 deck) 1 6 6 f224 2 161 125 = true := by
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

theorem part11 : scan (.fork 48 deck) 1 6 7 f11 1 11 11 = true := by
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
  · decide +kernel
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

theorem part229 : scan (.fork 48 deck) 1 6 6 f229 2 22 121 = true := by decide +kernel
theorem part231 : scan (.fork 48 deck) 1 6 6 f231 2 42 123 = true := by decide +kernel
theorem part4413 : scan (.fork 48 deck) 1 6 5 f4413 3 552 1245 = true := by decide +kernel
theorem part4414 : scan (.fork 48 deck) 1 6 5 f4414 3 652 1246 = true := by decide +kernel
theorem part4416 : scan (.fork 48 deck) 1 6 5 f4416 3 852 1248 = true := by decide +kernel
theorem part4420 : scan (.fork 48 deck) 1 6 5 f4420 3 1252 1252 = true := by decide +kernel
theorem part4421 : scan (.fork 48 deck) 1 6 5 f4421 3 1352 1253 = true := by decide +kernel
theorem part4422 : scan (.fork 48 deck) 1 6 5 f4422 3 1452 1254 = true := by decide +kernel
theorem part4424 : scan (.fork 48 deck) 1 6 5 f4424 3 1652 1256 = true := by decide +kernel
theorem part232 : scan (.fork 48 deck) 1 6 6 f232 2 52 124 = true := by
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

theorem part233 : scan (.fork 48 deck) 1 6 6 f233 2 62 125 = true := by decide +kernel
theorem part4446 : scan (.fork 48 deck) 1 6 5 f4446 3 72 1260 = true := by decide +kernel
theorem part4447 : scan (.fork 48 deck) 1 6 5 f4447 3 172 1261 = true := by decide +kernel
theorem part4452 : scan (.fork 48 deck) 1 6 5 f4452 3 672 1266 = true := by decide +kernel
theorem part4453 : scan (.fork 48 deck) 1 6 5 f4453 3 772 1267 = true := by decide +kernel
theorem part4454 : scan (.fork 48 deck) 1 6 5 f4454 3 872 1268 = true := by decide +kernel
theorem part4456 : scan (.fork 48 deck) 1 6 5 f4456 3 1072 1270 = true := by decide +kernel
theorem part4459 : scan (.fork 48 deck) 1 6 5 f4459 3 1372 1273 = true := by decide +kernel
theorem part4461 : scan (.fork 48 deck) 1 6 5 f4461 3 1572 1275 = true := by decide +kernel
theorem part4462 : scan (.fork 48 deck) 1 6 5 f4462 3 1672 1276 = true := by decide +kernel
theorem part4464 : scan (.fork 48 deck) 1 6 5 f4464 3 1872 1278 = true := by decide +kernel
theorem part234 : scan (.fork 48 deck) 1 6 6 f234 2 72 126 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4446
  · apply takeCell
    · decide +kernel
    · exact part4447
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4452
  · apply takeCell
    · decide +kernel
    · exact part4453
  · apply takeCell
    · decide +kernel
    · exact part4454
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4456
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4459
  · decide +kernel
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

theorem part4468 : scan (.fork 48 deck) 1 6 5 f4468 3 382 1273 = true := by decide +kernel
theorem part4469 : scan (.fork 48 deck) 1 6 5 f4469 3 482 1274 = true := by decide +kernel
theorem part4470 : scan (.fork 48 deck) 1 6 5 f4470 3 582 1275 = true := by decide +kernel
theorem part4471 : scan (.fork 48 deck) 1 6 5 f4471 3 682 1276 = true := by decide +kernel
theorem part4474 : scan (.fork 48 deck) 1 6 5 f4474 3 982 1279 = true := by decide +kernel
theorem part4477 : scan (.fork 48 deck) 1 6 5 f4477 3 1282 1282 = true := by decide +kernel
theorem part4478 : scan (.fork 48 deck) 1 6 5 f4478 3 1382 1283 = true := by decide +kernel
theorem part4479 : scan (.fork 48 deck) 1 6 5 f4479 3 1482 1284 = true := by decide +kernel
theorem part4480 : scan (.fork 48 deck) 1 6 5 f4480 3 1582 1285 = true := by decide +kernel
theorem part235 : scan (.fork 48 deck) 1 6 6 f235 2 82 127 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part238 : scan (.fork 48 deck) 1 6 6 f238 2 112 130 = true := by decide +kernel
theorem part4541 : scan (.fork 48 deck) 1 6 5 f4541 3 122 1310 = true := by decide +kernel
theorem part4542 : scan (.fork 48 deck) 1 6 5 f4542 3 222 1311 = true := by decide +kernel
theorem part4543 : scan (.fork 48 deck) 1 6 5 f4543 3 322 1312 = true := by decide +kernel
theorem part4544 : scan (.fork 48 deck) 1 6 5 f4544 3 422 1313 = true := by decide +kernel
theorem part4545 : scan (.fork 48 deck) 1 6 5 f4545 3 522 1314 = true := by decide +kernel
theorem part4546 : scan (.fork 48 deck) 1 6 5 f4546 3 622 1315 = true := by decide +kernel
theorem part4547 : scan (.fork 48 deck) 1 6 5 f4547 3 722 1316 = true := by decide +kernel
theorem part4548 : scan (.fork 48 deck) 1 6 5 f4548 3 822 1317 = true := by decide +kernel
theorem part4549 : scan (.fork 48 deck) 1 6 5 f4549 3 922 1318 = true := by decide +kernel
theorem part4550 : scan (.fork 48 deck) 1 6 5 f4550 3 1022 1319 = true := by decide +kernel
theorem part4551 : scan (.fork 48 deck) 1 6 5 f4551 3 1122 1320 = true := by decide +kernel
theorem part4552 : scan (.fork 48 deck) 1 6 5 f4552 3 1222 1321 = true := by decide +kernel
theorem part4553 : scan (.fork 48 deck) 1 6 5 f4553 3 1322 1322 = true := by decide +kernel
theorem part4554 : scan (.fork 48 deck) 1 6 5 f4554 3 1422 1323 = true := by decide +kernel
theorem part4556 : scan (.fork 48 deck) 1 6 5 f4556 3 1622 1325 = true := by decide +kernel
theorem part4557 : scan (.fork 48 deck) 1 6 5 f4557 3 1722 1326 = true := by decide +kernel
theorem part4558 : scan (.fork 48 deck) 1 6 5 f4558 3 1822 1327 = true := by decide +kernel
theorem part239 : scan (.fork 48 deck) 1 6 6 f239 2 122 131 = true := by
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

theorem part4560 : scan (.fork 48 deck) 1 6 5 f4560 3 132 1320 = true := by decide +kernel
theorem part4562 : scan (.fork 48 deck) 1 6 5 f4562 3 332 1322 = true := by decide +kernel
theorem part4564 : scan (.fork 48 deck) 1 6 5 f4564 3 532 1324 = true := by decide +kernel
theorem part4565 : scan (.fork 48 deck) 1 6 5 f4565 3 632 1325 = true := by decide +kernel
theorem part86760 : scan (.fork 48 deck) 1 6 4 f86760 4 6732 13266 = true := by decide +kernel
theorem part86762 : scan (.fork 48 deck) 1 6 4 f86762 4 8732 13268 = true := by decide +kernel
theorem part86764 : scan (.fork 48 deck) 1 6 4 f86764 4 10732 13270 = true := by decide +kernel
theorem part86765 : scan (.fork 48 deck) 1 6 4 f86765 4 11732 13271 = true := by decide +kernel
theorem part86766 : scan (.fork 48 deck) 1 6 4 f86766 4 12732 13272 = true := by decide +kernel
theorem part86768 : scan (.fork 48 deck) 1 6 4 f86768 4 14732 13274 = true := by decide +kernel
theorem part86769 : scan (.fork 48 deck) 1 6 4 f86769 4 15732 13275 = true := by decide +kernel
theorem part86770 : scan (.fork 48 deck) 1 6 4 f86770 4 16732 13276 = true := by decide +kernel
theorem part86772 : scan (.fork 48 deck) 1 6 4 f86772 4 18732 13278 = true := by decide +kernel
theorem part4566 : scan (.fork 48 deck) 1 6 5 f4566 3 732 1326 = true := by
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
    · exact part86760
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86762
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86764
  · apply takeCell
    · decide +kernel
    · exact part86765
  · apply takeCell
    · decide +kernel
    · exact part86766
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86768
  · apply takeCell
    · decide +kernel
    · exact part86769
  · apply takeCell
    · decide +kernel
    · exact part86770
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part86772

theorem part4567 : scan (.fork 48 deck) 1 6 5 f4567 3 832 1327 = true := by decide +kernel
theorem part4568 : scan (.fork 48 deck) 1 6 5 f4568 3 932 1328 = true := by decide +kernel
theorem part4570 : scan (.fork 48 deck) 1 6 5 f4570 3 1132 1330 = true := by decide +kernel
theorem part4571 : scan (.fork 48 deck) 1 6 5 f4571 3 1232 1331 = true := by decide +kernel
theorem part4572 : scan (.fork 48 deck) 1 6 5 f4572 3 1332 1332 = true := by decide +kernel
theorem part4573 : scan (.fork 48 deck) 1 6 5 f4573 3 1432 1333 = true := by decide +kernel
theorem part4574 : scan (.fork 48 deck) 1 6 5 f4574 3 1532 1334 = true := by decide +kernel
theorem part4575 : scan (.fork 48 deck) 1 6 5 f4575 3 1632 1335 = true := by decide +kernel
theorem part240 : scan (.fork 48 deck) 1 6 6 f240 2 132 132 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part4560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4562
  · decide +kernel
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part241 : scan (.fork 48 deck) 1 6 6 f241 2 142 133 = true := by decide +kernel
theorem part4599 : scan (.fork 48 deck) 1 6 5 f4599 3 252 1341 = true := by decide +kernel
theorem part4600 : scan (.fork 48 deck) 1 6 5 f4600 3 352 1342 = true := by decide +kernel
theorem part4608 : scan (.fork 48 deck) 1 6 5 f4608 3 1152 1350 = true := by decide +kernel
theorem part4609 : scan (.fork 48 deck) 1 6 5 f4609 3 1252 1351 = true := by decide +kernel
theorem part4614 : scan (.fork 48 deck) 1 6 5 f4614 3 1752 1356 = true := by decide +kernel
theorem part4615 : scan (.fork 48 deck) 1 6 5 f4615 3 1852 1357 = true := by decide +kernel
theorem part4616 : scan (.fork 48 deck) 1 6 5 f4616 3 1952 1358 = true := by decide +kernel
theorem part242 : scan (.fork 48 deck) 1 6 6 f242 2 152 134 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4614
  · apply takeCell
    · decide +kernel
    · exact part4615
  · apply takeCell
    · decide +kernel
    · exact part4616

theorem part243 : scan (.fork 48 deck) 1 6 6 f243 2 162 135 = true := by decide +kernel
theorem part88160 : scan (.fork 48 deck) 1 6 4 f88160 4 572 13640 = true := by decide +kernel
theorem part88164 : scan (.fork 48 deck) 1 6 4 f88164 4 4572 13644 = true := by decide +kernel
theorem part88166 : scan (.fork 48 deck) 1 6 4 f88166 4 6572 13646 = true := by decide +kernel
theorem part88167 : scan (.fork 48 deck) 1 6 4 f88167 4 7572 13647 = true := by decide +kernel
theorem part88168 : scan (.fork 48 deck) 1 6 4 f88168 4 8572 13648 = true := by decide +kernel
theorem part88172 : scan (.fork 48 deck) 1 6 4 f88172 4 12572 13652 = true := by decide +kernel
theorem part88177 : scan (.fork 48 deck) 1 6 4 f88177 4 17572 13657 = true := by decide +kernel
theorem part4640 : scan (.fork 48 deck) 1 6 5 f4640 3 572 1364 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88172
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88177
  · decide +kernel

theorem part88200 : scan (.fork 48 deck) 1 6 4 f88200 4 2772 13662 = true := by decide +kernel
theorem part88202 : scan (.fork 48 deck) 1 6 4 f88202 4 4772 13664 = true := by decide +kernel
theorem part88204 : scan (.fork 48 deck) 1 6 4 f88204 4 6772 13666 = true := by decide +kernel
theorem part88206 : scan (.fork 48 deck) 1 6 4 f88206 4 8772 13668 = true := by decide +kernel
theorem part88208 : scan (.fork 48 deck) 1 6 4 f88208 4 10772 13670 = true := by decide +kernel
theorem part88210 : scan (.fork 48 deck) 1 6 4 f88210 4 12772 13672 = true := by decide +kernel
theorem part88212 : scan (.fork 48 deck) 1 6 4 f88212 4 14772 13674 = true := by decide +kernel
theorem part88213 : scan (.fork 48 deck) 1 6 4 f88213 4 15772 13675 = true := by decide +kernel
theorem part88214 : scan (.fork 48 deck) 1 6 4 f88214 4 16772 13676 = true := by decide +kernel
theorem part4642 : scan (.fork 48 deck) 1 6 5 f4642 3 772 1366 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88202
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88204
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88206
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88208
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88210
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88212
  · apply takeCell
    · decide +kernel
    · exact part88213
  · apply takeCell
    · decide +kernel
    · exact part88214
  · decide +kernel
  · decide +kernel

theorem part4643 : scan (.fork 48 deck) 1 6 5 f4643 3 872 1367 = true := by decide +kernel
theorem part4644 : scan (.fork 48 deck) 1 6 5 f4644 3 972 1368 = true := by decide +kernel
theorem part4646 : scan (.fork 48 deck) 1 6 5 f4646 3 1172 1370 = true := by decide +kernel
theorem part4647 : scan (.fork 48 deck) 1 6 5 f4647 3 1272 1371 = true := by decide +kernel
theorem part4648 : scan (.fork 48 deck) 1 6 5 f4648 3 1372 1372 = true := by decide +kernel
theorem part4650 : scan (.fork 48 deck) 1 6 5 f4650 3 1572 1374 = true := by decide +kernel
theorem part4651 : scan (.fork 48 deck) 1 6 5 f4651 3 1672 1375 = true := by decide +kernel
theorem part4652 : scan (.fork 48 deck) 1 6 5 f4652 3 1772 1376 = true := by decide +kernel
theorem part4653 : scan (.fork 48 deck) 1 6 5 f4653 3 1872 1377 = true := by decide +kernel
theorem part4654 : scan (.fork 48 deck) 1 6 5 f4654 3 1972 1378 = true := by decide +kernel
theorem part244 : scan (.fork 48 deck) 1 6 6 f244 2 172 136 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4640
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4642
  · apply takeCell
    · decide +kernel
    · exact part4643
  · apply takeCell
    · decide +kernel
    · exact part4644
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4646
  · apply takeCell
    · decide +kernel
    · exact part4647
  · apply takeCell
    · decide +kernel
    · exact part4648
  · decide +kernel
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

theorem part245 : scan (.fork 48 deck) 1 6 6 f245 2 182 137 = true := by decide +kernel
theorem part4679 : scan (.fork 48 deck) 1 6 5 f4679 3 692 1385 = true := by decide +kernel
theorem part88922 : scan (.fork 48 deck) 1 6 4 f88922 4 2792 13862 = true := by decide +kernel
theorem part88924 : scan (.fork 48 deck) 1 6 4 f88924 4 4792 13864 = true := by decide +kernel
theorem part88926 : scan (.fork 48 deck) 1 6 4 f88926 4 6792 13866 = true := by decide +kernel
theorem part88928 : scan (.fork 48 deck) 1 6 4 f88928 4 8792 13868 = true := by decide +kernel
theorem part88930 : scan (.fork 48 deck) 1 6 4 f88930 4 10792 13870 = true := by decide +kernel
theorem part88934 : scan (.fork 48 deck) 1 6 4 f88934 4 14792 13874 = true := by decide +kernel
theorem part88935 : scan (.fork 48 deck) 1 6 4 f88935 4 15792 13875 = true := by decide +kernel
theorem part88938 : scan (.fork 48 deck) 1 6 4 f88938 4 18792 13878 = true := by decide +kernel
theorem part4680 : scan (.fork 48 deck) 1 6 5 f4680 3 792 1386 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88922
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88924
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88934
  · apply takeCell
    · decide +kernel
    · exact part88935
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part88938

theorem part4681 : scan (.fork 48 deck) 1 6 5 f4681 3 892 1387 = true := by decide +kernel
theorem part4682 : scan (.fork 48 deck) 1 6 5 f4682 3 992 1388 = true := by decide +kernel
theorem part4684 : scan (.fork 48 deck) 1 6 5 f4684 3 1192 1390 = true := by decide +kernel
theorem part4686 : scan (.fork 48 deck) 1 6 5 f4686 3 1392 1392 = true := by decide +kernel
theorem part4687 : scan (.fork 48 deck) 1 6 5 f4687 3 1492 1393 = true := by decide +kernel
theorem part4688 : scan (.fork 48 deck) 1 6 5 f4688 3 1592 1394 = true := by decide +kernel
theorem part4689 : scan (.fork 48 deck) 1 6 5 f4689 3 1692 1395 = true := by decide +kernel
theorem part4691 : scan (.fork 48 deck) 1 6 5 f4691 3 1892 1397 = true := by decide +kernel
theorem part4692 : scan (.fork 48 deck) 1 6 5 f4692 3 1992 1398 = true := by decide +kernel
theorem part246 : scan (.fork 48 deck) 1 6 6 f246 2 192 138 = true := by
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
  · decide +kernel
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

theorem part12 : scan (.fork 48 deck) 1 6 7 f12 1 12 12 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part229
  · decide +kernel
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

theorem part4700 : scan (.fork 48 deck) 1 6 5 f4700 3 713 1307 = true := by decide +kernel
theorem part4701 : scan (.fork 48 deck) 1 6 5 f4701 3 813 1308 = true := by decide +kernel
theorem part89338 : scan (.fork 48 deck) 1 6 4 f89338 4 913 13090 = true := by decide +kernel
theorem part89342 : scan (.fork 48 deck) 1 6 4 f89342 4 4913 13094 = true := by decide +kernel
theorem part89343 : scan (.fork 48 deck) 1 6 4 f89343 4 5913 13095 = true := by decide +kernel
theorem part89348 : scan (.fork 48 deck) 1 6 4 f89348 4 10913 13100 = true := by decide +kernel
theorem part89349 : scan (.fork 48 deck) 1 6 4 f89349 4 11913 13101 = true := by decide +kernel
theorem part89351 : scan (.fork 48 deck) 1 6 4 f89351 4 13913 13103 = true := by decide +kernel
theorem part4702 : scan (.fork 48 deck) 1 6 5 f4702 3 913 1309 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89338
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89348
  · apply takeCell
    · decide +kernel
    · exact part89349
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89351
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4703 : scan (.fork 48 deck) 1 6 5 f4703 3 1013 1310 = true := by decide +kernel
theorem part4704 : scan (.fork 48 deck) 1 6 5 f4704 3 1113 1311 = true := by decide +kernel
theorem part4705 : scan (.fork 48 deck) 1 6 5 f4705 3 1213 1312 = true := by decide +kernel
theorem part4706 : scan (.fork 48 deck) 1 6 5 f4706 3 1313 1313 = true := by decide +kernel
theorem part4707 : scan (.fork 48 deck) 1 6 5 f4707 3 1413 1314 = true := by decide +kernel
theorem part89457 : scan (.fork 48 deck) 1 6 4 f89457 4 6513 13155 = true := by decide +kernel
theorem part89458 : scan (.fork 48 deck) 1 6 4 f89458 4 7513 13156 = true := by decide +kernel
theorem part89460 : scan (.fork 48 deck) 1 6 4 f89460 4 9513 13158 = true := by decide +kernel
theorem part89464 : scan (.fork 48 deck) 1 6 4 f89464 4 13513 13162 = true := by decide +kernel
theorem part89465 : scan (.fork 48 deck) 1 6 4 f89465 4 14513 13163 = true := by decide +kernel
theorem part89466 : scan (.fork 48 deck) 1 6 4 f89466 4 15513 13164 = true := by decide +kernel
theorem part89468 : scan (.fork 48 deck) 1 6 4 f89468 4 17513 13166 = true := by decide +kernel
theorem part89469 : scan (.fork 48 deck) 1 6 4 f89469 4 18513 13167 = true := by decide +kernel
theorem part89470 : scan (.fork 48 deck) 1 6 4 f89470 4 19513 13168 = true := by decide +kernel
theorem part4708 : scan (.fork 48 deck) 1 6 5 f4708 3 1513 1315 = true := by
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89464
  · apply takeCell
    · decide +kernel
    · exact part89465
  · apply takeCell
    · decide +kernel
    · exact part89466
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89468
  · apply takeCell
    · decide +kernel
    · exact part89469
  · apply takeCell
    · decide +kernel
    · exact part89470

theorem part4709 : scan (.fork 48 deck) 1 6 5 f4709 3 1613 1316 = true := by decide +kernel
theorem part4710 : scan (.fork 48 deck) 1 6 5 f4710 3 1713 1317 = true := by decide +kernel
theorem part4711 : scan (.fork 48 deck) 1 6 5 f4711 3 1813 1318 = true := by decide +kernel
theorem part247 : scan (.fork 48 deck) 1 6 6 f247 2 13 130 = true := by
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

theorem part4712 : scan (.fork 48 deck) 1 6 5 f4712 3 23 1310 = true := by decide +kernel
theorem part4713 : scan (.fork 48 deck) 1 6 5 f4713 3 123 1311 = true := by decide +kernel
theorem part4714 : scan (.fork 48 deck) 1 6 5 f4714 3 223 1312 = true := by decide +kernel
theorem part4715 : scan (.fork 48 deck) 1 6 5 f4715 3 323 1313 = true := by decide +kernel
theorem part89604 : scan (.fork 48 deck) 1 6 4 f89604 4 423 13140 = true := by decide +kernel
theorem part89605 : scan (.fork 48 deck) 1 6 4 f89605 4 1423 13141 = true := by decide +kernel
theorem part89607 : scan (.fork 48 deck) 1 6 4 f89607 4 3423 13143 = true := by decide +kernel
theorem part89608 : scan (.fork 48 deck) 1 6 4 f89608 4 4423 13144 = true := by decide +kernel
theorem part89612 : scan (.fork 48 deck) 1 6 4 f89612 4 8423 13148 = true := by decide +kernel
theorem part89614 : scan (.fork 48 deck) 1 6 4 f89614 4 10423 13150 = true := by decide +kernel
theorem part89616 : scan (.fork 48 deck) 1 6 4 f89616 4 12423 13152 = true := by decide +kernel
theorem part89618 : scan (.fork 48 deck) 1 6 4 f89618 4 14423 13154 = true := by decide +kernel
theorem part89619 : scan (.fork 48 deck) 1 6 4 f89619 4 15423 13155 = true := by decide +kernel
theorem part4716 : scan (.fork 48 deck) 1 6 5 f4716 3 423 1314 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part89604
  · apply takeCell
    · decide +kernel
    · exact part89605
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89607
  · apply takeCell
    · decide +kernel
    · exact part89608
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89612
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part89614
  · decide +kernel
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

theorem part4717 : scan (.fork 48 deck) 1 6 5 f4717 3 523 1315 = true := by decide +kernel
theorem part4718 : scan (.fork 48 deck) 1 6 5 f4718 3 623 1316 = true := by decide +kernel
theorem part4719 : scan (.fork 48 deck) 1 6 5 f4719 3 723 1317 = true := by decide +kernel
theorem part4720 : scan (.fork 48 deck) 1 6 5 f4720 3 823 1318 = true := by decide +kernel
theorem part4722 : scan (.fork 48 deck) 1 6 5 f4722 3 1023 1320 = true := by decide +kernel
theorem part4726 : scan (.fork 48 deck) 1 6 5 f4726 3 1423 1324 = true := by decide +kernel
theorem part4727 : scan (.fork 48 deck) 1 6 5 f4727 3 1523 1325 = true := by decide +kernel
theorem part4728 : scan (.fork 48 deck) 1 6 5 f4728 3 1623 1326 = true := by decide +kernel
theorem part4730 : scan (.fork 48 deck) 1 6 5 f4730 3 1823 1328 = true := by decide +kernel
theorem part248 : scan (.fork 48 deck) 1 6 6 f248 2 23 131 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4722
  · decide +kernel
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

theorem part249 : scan (.fork 48 deck) 1 6 6 f249 2 33 132 = true := by decide +kernel
theorem part250 : scan (.fork 48 deck) 1 6 6 f250 2 43 133 = true := by decide +kernel
theorem part251 : scan (.fork 48 deck) 1 6 6 f251 2 53 134 = true := by decide +kernel
theorem part4789 : scan (.fork 48 deck) 1 6 5 f4789 3 163 1351 = true := by decide +kernel
theorem part4790 : scan (.fork 48 deck) 1 6 5 f4790 3 263 1352 = true := by decide +kernel
theorem part4791 : scan (.fork 48 deck) 1 6 5 f4791 3 363 1353 = true := by decide +kernel
theorem part4793 : scan (.fork 48 deck) 1 6 5 f4793 3 563 1355 = true := by decide +kernel
theorem part4794 : scan (.fork 48 deck) 1 6 5 f4794 3 663 1356 = true := by decide +kernel
theorem part4795 : scan (.fork 48 deck) 1 6 5 f4795 3 763 1357 = true := by decide +kernel
theorem part4797 : scan (.fork 48 deck) 1 6 5 f4797 3 963 1359 = true := by decide +kernel
theorem part4798 : scan (.fork 48 deck) 1 6 5 f4798 3 1063 1360 = true := by decide +kernel
theorem part4800 : scan (.fork 48 deck) 1 6 5 f4800 3 1263 1362 = true := by decide +kernel
theorem part4801 : scan (.fork 48 deck) 1 6 5 f4801 3 1363 1363 = true := by decide +kernel
theorem part4802 : scan (.fork 48 deck) 1 6 5 f4802 3 1463 1364 = true := by decide +kernel
theorem part4803 : scan (.fork 48 deck) 1 6 5 f4803 3 1563 1365 = true := by decide +kernel
theorem part4804 : scan (.fork 48 deck) 1 6 5 f4804 3 1663 1366 = true := by decide +kernel
theorem part4806 : scan (.fork 48 deck) 1 6 5 f4806 3 1863 1368 = true := by decide +kernel
theorem part252 : scan (.fork 48 deck) 1 6 6 f252 2 63 135 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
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

theorem part4810 : scan (.fork 48 deck) 1 6 5 f4810 3 373 1363 = true := by decide +kernel
theorem part4811 : scan (.fork 48 deck) 1 6 5 f4811 3 473 1364 = true := by decide +kernel
theorem part4814 : scan (.fork 48 deck) 1 6 5 f4814 3 773 1367 = true := by decide +kernel
theorem part4815 : scan (.fork 48 deck) 1 6 5 f4815 3 873 1368 = true := by decide +kernel
theorem part4816 : scan (.fork 48 deck) 1 6 5 f4816 3 973 1369 = true := by decide +kernel
theorem part4822 : scan (.fork 48 deck) 1 6 5 f4822 3 1573 1375 = true := by decide +kernel
theorem part4824 : scan (.fork 48 deck) 1 6 5 f4824 3 1773 1377 = true := by decide +kernel
theorem part253 : scan (.fork 48 deck) 1 6 6 f253 2 73 136 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4810
  · apply takeCell
    · decide +kernel
    · exact part4811
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4822
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4824
  · decide +kernel

theorem part4826 : scan (.fork 48 deck) 1 6 5 f4826 3 83 1370 = true := by decide +kernel
theorem part4828 : scan (.fork 48 deck) 1 6 5 f4828 3 283 1372 = true := by decide +kernel
theorem part4829 : scan (.fork 48 deck) 1 6 5 f4829 3 383 1373 = true := by decide +kernel
theorem part4830 : scan (.fork 48 deck) 1 6 5 f4830 3 483 1374 = true := by decide +kernel
theorem part4831 : scan (.fork 48 deck) 1 6 5 f4831 3 583 1375 = true := by decide +kernel
theorem part4832 : scan (.fork 48 deck) 1 6 5 f4832 3 683 1376 = true := by decide +kernel
theorem part4838 : scan (.fork 48 deck) 1 6 5 f4838 3 1283 1382 = true := by decide +kernel
theorem part4841 : scan (.fork 48 deck) 1 6 5 f4841 3 1583 1385 = true := by decide +kernel
theorem part254 : scan (.fork 48 deck) 1 6 6 f254 2 83 137 = true := by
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4838
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4841
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part255 : scan (.fork 48 deck) 1 6 6 f255 2 93 138 = true := by decide +kernel
theorem part4873 : scan (.fork 48 deck) 1 6 5 f4873 3 1003 1399 = true := by decide +kernel
theorem part92607 : scan (.fork 48 deck) 1 6 4 f92607 4 2103 14001 = true := by decide +kernel
theorem part92608 : scan (.fork 48 deck) 1 6 4 f92608 4 3103 14002 = true := by decide +kernel
theorem part92611 : scan (.fork 48 deck) 1 6 4 f92611 4 6103 14005 = true := by decide +kernel
theorem part92612 : scan (.fork 48 deck) 1 6 4 f92612 4 7103 14006 = true := by decide +kernel
theorem part92614 : scan (.fork 48 deck) 1 6 4 f92614 4 9103 14008 = true := by decide +kernel
theorem part92616 : scan (.fork 48 deck) 1 6 4 f92616 4 11103 14010 = true := by decide +kernel
theorem part4874 : scan (.fork 48 deck) 1 6 5 f4874 3 1103 1400 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92607
  · apply takeCell
    · decide +kernel
    · exact part92608
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92611
  · apply takeCell
    · decide +kernel
    · exact part92612
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92614
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part92616
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part4875 : scan (.fork 48 deck) 1 6 5 f4875 3 1203 1401 = true := by decide +kernel
theorem part4877 : scan (.fork 48 deck) 1 6 5 f4877 3 1403 1403 = true := by decide +kernel
theorem part4878 : scan (.fork 48 deck) 1 6 5 f4878 3 1503 1404 = true := by decide +kernel
theorem part4879 : scan (.fork 48 deck) 1 6 5 f4879 3 1603 1405 = true := by decide +kernel
theorem part4880 : scan (.fork 48 deck) 1 6 5 f4880 3 1703 1406 = true := by decide +kernel
theorem part4881 : scan (.fork 48 deck) 1 6 5 f4881 3 1803 1407 = true := by decide +kernel
theorem part4882 : scan (.fork 48 deck) 1 6 5 f4882 3 1903 1408 = true := by decide +kernel
theorem part256 : scan (.fork 48 deck) 1 6 6 f256 2 103 139 = true := by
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

theorem part4885 : scan (.fork 48 deck) 1 6 5 f4885 3 313 1402 = true := by decide +kernel
theorem part4886 : scan (.fork 48 deck) 1 6 5 f4886 3 413 1403 = true := by decide +kernel
theorem part4887 : scan (.fork 48 deck) 1 6 5 f4887 3 513 1404 = true := by decide +kernel
theorem part4889 : scan (.fork 48 deck) 1 6 5 f4889 3 713 1406 = true := by decide +kernel
theorem part4890 : scan (.fork 48 deck) 1 6 5 f4890 3 813 1407 = true := by decide +kernel
theorem part4892 : scan (.fork 48 deck) 1 6 5 f4892 3 1013 1409 = true := by decide +kernel
theorem part4894 : scan (.fork 48 deck) 1 6 5 f4894 3 1213 1411 = true := by decide +kernel
theorem part257 : scan (.fork 48 deck) 1 6 6 f257 2 113 140 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4892
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part4894
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part258 : scan (.fork 48 deck) 1 6 6 f258 2 123 141 = true := by decide +kernel
theorem part260 : scan (.fork 48 deck) 1 6 6 f260 2 143 143 = true := by decide +kernel
theorem part261 : scan (.fork 48 deck) 1 6 6 f261 2 153 144 = true := by decide +kernel
theorem part262 : scan (.fork 48 deck) 1 6 6 f262 2 163 145 = true := by decide +kernel
theorem part4999 : scan (.fork 48 deck) 1 6 5 f4999 3 373 1462 = true := by decide +kernel
theorem part5000 : scan (.fork 48 deck) 1 6 5 f5000 3 473 1463 = true := by decide +kernel
theorem part5001 : scan (.fork 48 deck) 1 6 5 f5001 3 573 1464 = true := by decide +kernel
theorem part5002 : scan (.fork 48 deck) 1 6 5 f5002 3 673 1465 = true := by decide +kernel
theorem part5006 : scan (.fork 48 deck) 1 6 5 f5006 3 1073 1469 = true := by decide +kernel
theorem part5007 : scan (.fork 48 deck) 1 6 5 f5007 3 1173 1470 = true := by decide +kernel
theorem part5008 : scan (.fork 48 deck) 1 6 5 f5008 3 1273 1471 = true := by decide +kernel
theorem part5009 : scan (.fork 48 deck) 1 6 5 f5009 3 1373 1472 = true := by decide +kernel
theorem part5010 : scan (.fork 48 deck) 1 6 5 f5010 3 1473 1473 = true := by decide +kernel
theorem part263 : scan (.fork 48 deck) 1 6 6 f263 2 173 146 = true := by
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

theorem part5017 : scan (.fork 48 deck) 1 6 5 f5017 3 283 1471 = true := by decide +kernel
theorem part5018 : scan (.fork 48 deck) 1 6 5 f5018 3 383 1472 = true := by decide +kernel
theorem part5019 : scan (.fork 48 deck) 1 6 5 f5019 3 483 1473 = true := by decide +kernel
theorem part5020 : scan (.fork 48 deck) 1 6 5 f5020 3 583 1474 = true := by decide +kernel
theorem part5021 : scan (.fork 48 deck) 1 6 5 f5021 3 683 1475 = true := by decide +kernel
theorem part5023 : scan (.fork 48 deck) 1 6 5 f5023 3 883 1477 = true := by decide +kernel
theorem part5024 : scan (.fork 48 deck) 1 6 5 f5024 3 983 1478 = true := by decide +kernel
theorem part5025 : scan (.fork 48 deck) 1 6 5 f5025 3 1083 1479 = true := by decide +kernel
theorem part5026 : scan (.fork 48 deck) 1 6 5 f5026 3 1183 1480 = true := by decide +kernel
theorem part5030 : scan (.fork 48 deck) 1 6 5 f5030 3 1583 1484 = true := by decide +kernel
theorem part5031 : scan (.fork 48 deck) 1 6 5 f5031 3 1683 1485 = true := by decide +kernel
theorem part5032 : scan (.fork 48 deck) 1 6 5 f5032 3 1783 1486 = true := by decide +kernel
theorem part5033 : scan (.fork 48 deck) 1 6 5 f5033 3 1883 1487 = true := by decide +kernel
theorem part5034 : scan (.fork 48 deck) 1 6 5 f5034 3 1983 1488 = true := by decide +kernel
theorem part264 : scan (.fork 48 deck) 1 6 6 f264 2 183 147 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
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
  · decide +kernel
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

theorem part13 : scan (.fork 48 deck) 1 6 7 f13 1 13 13 = true := by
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

theorem part266 : scan (.fork 48 deck) 1 6 6 f266 2 14 140 = true := by decide +kernel
theorem part5082 : scan (.fork 48 deck) 1 6 5 f5082 3 924 1419 = true := by decide +kernel
theorem part5087 : scan (.fork 48 deck) 1 6 5 f5087 3 1424 1424 = true := by decide +kernel
theorem part5088 : scan (.fork 48 deck) 1 6 5 f5088 3 1524 1425 = true := by decide +kernel
theorem part5089 : scan (.fork 48 deck) 1 6 5 f5089 3 1624 1426 = true := by decide +kernel
theorem part5090 : scan (.fork 48 deck) 1 6 5 f5090 3 1724 1427 = true := by decide +kernel
theorem part267 : scan (.fork 48 deck) 1 6 6 f267 2 24 141 = true := by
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
    · exact part5082
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5087
  · apply takeCell
    · decide +kernel
    · exact part5088
  · apply takeCell
    · decide +kernel
    · exact part5089
  · apply takeCell
    · decide +kernel
    · exact part5090
  · decide +kernel

theorem part5094 : scan (.fork 48 deck) 1 6 5 f5094 3 234 1422 = true := by decide +kernel
theorem part5095 : scan (.fork 48 deck) 1 6 5 f5095 3 334 1423 = true := by decide +kernel
theorem part5096 : scan (.fork 48 deck) 1 6 5 f5096 3 434 1424 = true := by decide +kernel
theorem part5098 : scan (.fork 48 deck) 1 6 5 f5098 3 634 1426 = true := by decide +kernel
theorem part5099 : scan (.fork 48 deck) 1 6 5 f5099 3 734 1427 = true := by decide +kernel
theorem part5100 : scan (.fork 48 deck) 1 6 5 f5100 3 834 1428 = true := by decide +kernel
theorem part5103 : scan (.fork 48 deck) 1 6 5 f5103 3 1134 1431 = true := by decide +kernel
theorem part5104 : scan (.fork 48 deck) 1 6 5 f5104 3 1234 1432 = true := by decide +kernel
theorem part5105 : scan (.fork 48 deck) 1 6 5 f5105 3 1334 1433 = true := by decide +kernel
theorem part5106 : scan (.fork 48 deck) 1 6 5 f5106 3 1434 1434 = true := by decide +kernel
theorem part5107 : scan (.fork 48 deck) 1 6 5 f5107 3 1534 1435 = true := by decide +kernel
theorem part97052 : scan (.fork 48 deck) 1 6 4 f97052 4 1634 14360 = true := by decide +kernel
theorem part97055 : scan (.fork 48 deck) 1 6 4 f97055 4 4634 14363 = true := by decide +kernel
theorem part97056 : scan (.fork 48 deck) 1 6 4 f97056 4 5634 14364 = true := by decide +kernel
theorem part97059 : scan (.fork 48 deck) 1 6 4 f97059 4 8634 14367 = true := by decide +kernel
theorem part97060 : scan (.fork 48 deck) 1 6 4 f97060 4 9634 14368 = true := by decide +kernel
theorem part97063 : scan (.fork 48 deck) 1 6 4 f97063 4 12634 14371 = true := by decide +kernel
theorem part97064 : scan (.fork 48 deck) 1 6 4 f97064 4 13634 14372 = true := by decide +kernel
theorem part97068 : scan (.fork 48 deck) 1 6 4 f97068 4 17634 14376 = true := by decide +kernel
theorem part97069 : scan (.fork 48 deck) 1 6 4 f97069 4 18634 14377 = true := by decide +kernel
theorem part97070 : scan (.fork 48 deck) 1 6 4 f97070 4 19634 14378 = true := by decide +kernel
theorem part5108 : scan (.fork 48 deck) 1 6 5 f5108 3 1634 1436 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part97052
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97055
  · apply takeCell
    · decide +kernel
    · exact part97056
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97059
  · apply takeCell
    · decide +kernel
    · exact part97060
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97063
  · apply takeCell
    · decide +kernel
    · exact part97064
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part97068
  · apply takeCell
    · decide +kernel
    · exact part97069
  · apply takeCell
    · decide +kernel
    · exact part97070

theorem part5109 : scan (.fork 48 deck) 1 6 5 f5109 3 1734 1437 = true := by decide +kernel
theorem part268 : scan (.fork 48 deck) 1 6 6 f268 2 34 142 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5094
  · apply takeCell
    · decide +kernel
    · exact part5095
  · apply takeCell
    · decide +kernel
    · exact part5096
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5098
  · apply takeCell
    · decide +kernel
    · exact part5099
  · apply takeCell
    · decide +kernel
    · exact part5100
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5103
  · apply takeCell
    · decide +kernel
    · exact part5104
  · apply takeCell
    · decide +kernel
    · exact part5105
  · apply takeCell
    · decide +kernel
    · exact part5106
  · apply takeCell
    · decide +kernel
    · exact part5107
  · apply takeCell
    · decide +kernel
    · exact part5108
  · apply takeCell
    · decide +kernel
    · exact part5109
  · decide +kernel

theorem part5111 : scan (.fork 48 deck) 1 6 5 f5111 3 44 1430 = true := by decide +kernel
theorem part5112 : scan (.fork 48 deck) 1 6 5 f5112 3 144 1431 = true := by decide +kernel
theorem part5114 : scan (.fork 48 deck) 1 6 5 f5114 3 344 1433 = true := by decide +kernel
theorem part5115 : scan (.fork 48 deck) 1 6 5 f5115 3 444 1434 = true := by decide +kernel
theorem part5116 : scan (.fork 48 deck) 1 6 5 f5116 3 544 1435 = true := by decide +kernel
theorem part5119 : scan (.fork 48 deck) 1 6 5 f5119 3 844 1438 = true := by decide +kernel
theorem part269 : scan (.fork 48 deck) 1 6 6 f269 2 44 143 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5111
  · apply takeCell
    · decide +kernel
    · exact part5112
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5114
  · apply takeCell
    · decide +kernel
    · exact part5115
  · apply takeCell
    · decide +kernel
    · exact part5116
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5119
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part271 : scan (.fork 48 deck) 1 6 6 f271 2 64 145 = true := by decide +kernel
theorem part272 : scan (.fork 48 deck) 1 6 6 f272 2 74 146 = true := by decide +kernel
theorem part273 : scan (.fork 48 deck) 1 6 6 f273 2 84 147 = true := by decide +kernel
theorem part276 : scan (.fork 48 deck) 1 6 6 f276 2 114 150 = true := by decide +kernel
theorem part5263 : scan (.fork 48 deck) 1 6 5 f5263 3 124 1510 = true := by decide +kernel
theorem part5264 : scan (.fork 48 deck) 1 6 5 f5264 3 224 1511 = true := by decide +kernel
theorem part5266 : scan (.fork 48 deck) 1 6 5 f5266 3 424 1513 = true := by decide +kernel
theorem part5267 : scan (.fork 48 deck) 1 6 5 f5267 3 524 1514 = true := by decide +kernel
theorem part5268 : scan (.fork 48 deck) 1 6 5 f5268 3 624 1515 = true := by decide +kernel
theorem part5272 : scan (.fork 48 deck) 1 6 5 f5272 3 1024 1519 = true := by decide +kernel
theorem part5274 : scan (.fork 48 deck) 1 6 5 f5274 3 1224 1521 = true := by decide +kernel
theorem part5275 : scan (.fork 48 deck) 1 6 5 f5275 3 1324 1522 = true := by decide +kernel
theorem part5276 : scan (.fork 48 deck) 1 6 5 f5276 3 1424 1523 = true := by decide +kernel
theorem part5279 : scan (.fork 48 deck) 1 6 5 f5279 3 1724 1526 = true := by decide +kernel
theorem part5280 : scan (.fork 48 deck) 1 6 5 f5280 3 1824 1527 = true := by decide +kernel
theorem part277 : scan (.fork 48 deck) 1 6 6 f277 2 124 151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5263
  · apply takeCell
    · decide +kernel
    · exact part5264
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5266
  · apply takeCell
    · decide +kernel
    · exact part5267
  · apply takeCell
    · decide +kernel
    · exact part5268
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5272
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5274
  · apply takeCell
    · decide +kernel
    · exact part5275
  · apply takeCell
    · decide +kernel
    · exact part5276
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5279
  · apply takeCell
    · decide +kernel
    · exact part5280
  · decide +kernel

theorem part280 : scan (.fork 48 deck) 1 6 6 f280 2 154 154 = true := by decide +kernel
theorem part282 : scan (.fork 48 deck) 1 6 6 f282 2 174 156 = true := by decide +kernel
theorem part5396 : scan (.fork 48 deck) 1 6 5 f5396 3 194 1580 = true := by decide +kernel
theorem part5398 : scan (.fork 48 deck) 1 6 5 f5398 3 394 1582 = true := by decide +kernel
theorem part5401 : scan (.fork 48 deck) 1 6 5 f5401 3 694 1585 = true := by decide +kernel
theorem part5402 : scan (.fork 48 deck) 1 6 5 f5402 3 794 1586 = true := by decide +kernel
theorem part5406 : scan (.fork 48 deck) 1 6 5 f5406 3 1194 1590 = true := by decide +kernel
theorem part5408 : scan (.fork 48 deck) 1 6 5 f5408 3 1394 1592 = true := by decide +kernel
theorem part5410 : scan (.fork 48 deck) 1 6 5 f5410 3 1594 1594 = true := by decide +kernel
theorem part5411 : scan (.fork 48 deck) 1 6 5 f5411 3 1694 1595 = true := by decide +kernel
theorem part5412 : scan (.fork 48 deck) 1 6 5 f5412 3 1794 1596 = true := by decide +kernel
theorem part5413 : scan (.fork 48 deck) 1 6 5 f5413 3 1894 1597 = true := by decide +kernel
theorem part5414 : scan (.fork 48 deck) 1 6 5 f5414 3 1994 1598 = true := by decide +kernel
theorem part284 : scan (.fork 48 deck) 1 6 6 f284 2 194 158 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5396
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5398
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5401
  · apply takeCell
    · decide +kernel
    · exact part5402
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5406
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5408
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5410
  · apply takeCell
    · decide +kernel
    · exact part5411
  · apply takeCell
    · decide +kernel
    · exact part5412
  · apply takeCell
    · decide +kernel
    · exact part5413
  · apply takeCell
    · decide +kernel
    · exact part5414

theorem part14 : scan (.fork 48 deck) 1 6 7 f14 1 14 14 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part266
  · apply takeCell
    · decide +kernel
    · exact part267
  · apply takeCell
    · decide +kernel
    · exact part268
  · apply takeCell
    · decide +kernel
    · exact part269
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part271
  · apply takeCell
    · decide +kernel
    · exact part272
  · apply takeCell
    · decide +kernel
    · exact part273
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part276
  · apply takeCell
    · decide +kernel
    · exact part277
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part284

theorem part5421 : scan (.fork 48 deck) 1 6 5 f5421 3 615 1506 = true := by decide +kernel
theorem part5422 : scan (.fork 48 deck) 1 6 5 f5422 3 715 1507 = true := by decide +kernel
theorem part5424 : scan (.fork 48 deck) 1 6 5 f5424 3 915 1509 = true := by decide +kernel
theorem part5425 : scan (.fork 48 deck) 1 6 5 f5425 3 1015 1510 = true := by decide +kernel
theorem part5426 : scan (.fork 48 deck) 1 6 5 f5426 3 1115 1511 = true := by decide +kernel
theorem part5427 : scan (.fork 48 deck) 1 6 5 f5427 3 1215 1512 = true := by decide +kernel
theorem part5428 : scan (.fork 48 deck) 1 6 5 f5428 3 1315 1513 = true := by decide +kernel
theorem part5429 : scan (.fork 48 deck) 1 6 5 f5429 3 1415 1514 = true := by decide +kernel
theorem part5430 : scan (.fork 48 deck) 1 6 5 f5430 3 1515 1515 = true := by decide +kernel
theorem part285 : scan (.fork 48 deck) 1 6 6 f285 2 15 150 = true := by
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
    · exact part5421
  · apply takeCell
    · decide +kernel
    · exact part5422
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5424
  · apply takeCell
    · decide +kernel
    · exact part5425
  · apply takeCell
    · decide +kernel
    · exact part5426
  · apply takeCell
    · decide +kernel
    · exact part5427
  · apply takeCell
    · decide +kernel
    · exact part5428
  · apply takeCell
    · decide +kernel
    · exact part5429
  · apply takeCell
    · decide +kernel
    · exact part5430
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part286 : scan (.fork 48 deck) 1 6 6 f286 2 25 151 = true := by decide +kernel
theorem part287 : scan (.fork 48 deck) 1 6 6 f287 2 35 152 = true := by decide +kernel
theorem part5472 : scan (.fork 48 deck) 1 6 5 f5472 3 45 1530 = true := by decide +kernel
theorem part5474 : scan (.fork 48 deck) 1 6 5 f5474 3 245 1532 = true := by decide +kernel
theorem part5475 : scan (.fork 48 deck) 1 6 5 f5475 3 345 1533 = true := by decide +kernel
theorem part5476 : scan (.fork 48 deck) 1 6 5 f5476 3 445 1534 = true := by decide +kernel
theorem part5477 : scan (.fork 48 deck) 1 6 5 f5477 3 545 1535 = true := by decide +kernel
theorem part5478 : scan (.fork 48 deck) 1 6 5 f5478 3 645 1536 = true := by decide +kernel
theorem part288 : scan (.fork 48 deck) 1 6 6 f288 2 45 153 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5472
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5474
  · apply takeCell
    · decide +kernel
    · exact part5475
  · apply takeCell
    · decide +kernel
    · exact part5476
  · apply takeCell
    · decide +kernel
    · exact part5477
  · apply takeCell
    · decide +kernel
    · exact part5478
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part289 : scan (.fork 48 deck) 1 6 6 f289 2 55 154 = true := by decide +kernel
theorem part290 : scan (.fork 48 deck) 1 6 6 f290 2 65 155 = true := by decide +kernel
theorem part291 : scan (.fork 48 deck) 1 6 6 f291 2 75 156 = true := by decide +kernel
theorem part5548 : scan (.fork 48 deck) 1 6 5 f5548 3 85 1570 = true := by decide +kernel
theorem part5550 : scan (.fork 48 deck) 1 6 5 f5550 3 285 1572 = true := by decide +kernel
theorem part5551 : scan (.fork 48 deck) 1 6 5 f5551 3 385 1573 = true := by decide +kernel
theorem part5552 : scan (.fork 48 deck) 1 6 5 f5552 3 485 1574 = true := by decide +kernel
theorem part5553 : scan (.fork 48 deck) 1 6 5 f5553 3 585 1575 = true := by decide +kernel
theorem part5556 : scan (.fork 48 deck) 1 6 5 f5556 3 885 1578 = true := by decide +kernel
theorem part5557 : scan (.fork 48 deck) 1 6 5 f5557 3 985 1579 = true := by decide +kernel
theorem part5558 : scan (.fork 48 deck) 1 6 5 f5558 3 1085 1580 = true := by decide +kernel
theorem part292 : scan (.fork 48 deck) 1 6 6 f292 2 85 157 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5548
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5550
  · apply takeCell
    · decide +kernel
    · exact part5551
  · apply takeCell
    · decide +kernel
    · exact part5552
  · apply takeCell
    · decide +kernel
    · exact part5553
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5556
  · apply takeCell
    · decide +kernel
    · exact part5557
  · apply takeCell
    · decide +kernel
    · exact part5558
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5576 : scan (.fork 48 deck) 1 6 5 f5576 3 995 1589 = true := by decide +kernel
theorem part106058 : scan (.fork 48 deck) 1 6 4 f106058 4 1595 15950 = true := by decide +kernel
theorem part106060 : scan (.fork 48 deck) 1 6 4 f106060 4 3595 15952 = true := by decide +kernel
theorem part106062 : scan (.fork 48 deck) 1 6 4 f106062 4 5595 15954 = true := by decide +kernel
theorem part106066 : scan (.fork 48 deck) 1 6 4 f106066 4 9595 15958 = true := by decide +kernel
theorem part106073 : scan (.fork 48 deck) 1 6 4 f106073 4 16595 15965 = true := by decide +kernel
theorem part106075 : scan (.fork 48 deck) 1 6 4 f106075 4 18595 15967 = true := by decide +kernel
theorem part5582 : scan (.fork 48 deck) 1 6 5 f5582 3 1595 1595 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106058
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106060
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106062
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106066
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106073
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106075
  · decide +kernel

theorem part5583 : scan (.fork 48 deck) 1 6 5 f5583 3 1695 1596 = true := by decide +kernel
theorem part5584 : scan (.fork 48 deck) 1 6 5 f5584 3 1795 1597 = true := by decide +kernel
theorem part5585 : scan (.fork 48 deck) 1 6 5 f5585 3 1895 1598 = true := by decide +kernel
theorem part293 : scan (.fork 48 deck) 1 6 6 f293 2 95 158 = true := by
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
    · exact part5576
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5582
  · apply takeCell
    · decide +kernel
    · exact part5583
  · apply takeCell
    · decide +kernel
    · exact part5584
  · apply takeCell
    · decide +kernel
    · exact part5585

theorem part5586 : scan (.fork 48 deck) 1 6 5 f5586 3 105 1590 = true := by decide +kernel
theorem part5587 : scan (.fork 48 deck) 1 6 5 f5587 3 205 1591 = true := by decide +kernel
theorem part5588 : scan (.fork 48 deck) 1 6 5 f5588 3 305 1592 = true := by decide +kernel
theorem part5589 : scan (.fork 48 deck) 1 6 5 f5589 3 405 1593 = true := by decide +kernel
theorem part5590 : scan (.fork 48 deck) 1 6 5 f5590 3 505 1594 = true := by decide +kernel
theorem part5591 : scan (.fork 48 deck) 1 6 5 f5591 3 605 1595 = true := by decide +kernel
theorem part5592 : scan (.fork 48 deck) 1 6 5 f5592 3 705 1596 = true := by decide +kernel
theorem part5593 : scan (.fork 48 deck) 1 6 5 f5593 3 805 1597 = true := by decide +kernel
theorem part5594 : scan (.fork 48 deck) 1 6 5 f5594 3 905 1598 = true := by decide +kernel
theorem part5595 : scan (.fork 48 deck) 1 6 5 f5595 3 1005 1599 = true := by decide +kernel
theorem part5596 : scan (.fork 48 deck) 1 6 5 f5596 3 1105 1600 = true := by decide +kernel
theorem part5597 : scan (.fork 48 deck) 1 6 5 f5597 3 1205 1601 = true := by decide +kernel
theorem part106362 : scan (.fork 48 deck) 1 6 4 f106362 4 1305 16020 = true := by decide +kernel
theorem part106363 : scan (.fork 48 deck) 1 6 4 f106363 4 2305 16021 = true := by decide +kernel
theorem part106364 : scan (.fork 48 deck) 1 6 4 f106364 4 3305 16022 = true := by decide +kernel
theorem part106365 : scan (.fork 48 deck) 1 6 4 f106365 4 4305 16023 = true := by decide +kernel
theorem part106366 : scan (.fork 48 deck) 1 6 4 f106366 4 5305 16024 = true := by decide +kernel
theorem part106368 : scan (.fork 48 deck) 1 6 4 f106368 4 7305 16026 = true := by decide +kernel
theorem part106370 : scan (.fork 48 deck) 1 6 4 f106370 4 9305 16028 = true := by decide +kernel
theorem part106372 : scan (.fork 48 deck) 1 6 4 f106372 4 11305 16030 = true := by decide +kernel
theorem part106373 : scan (.fork 48 deck) 1 6 4 f106373 4 12305 16031 = true := by decide +kernel
theorem part106374 : scan (.fork 48 deck) 1 6 4 f106374 4 13305 16032 = true := by decide +kernel
theorem part106375 : scan (.fork 48 deck) 1 6 4 f106375 4 14305 16033 = true := by decide +kernel
theorem part5598 : scan (.fork 48 deck) 1 6 5 f5598 3 1305 1602 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106362
  · apply takeCell
    · decide +kernel
    · exact part106363
  · apply takeCell
    · decide +kernel
    · exact part106364
  · apply takeCell
    · decide +kernel
    · exact part106365
  · apply takeCell
    · decide +kernel
    · exact part106366
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106368
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106370
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106372
  · apply takeCell
    · decide +kernel
    · exact part106373
  · apply takeCell
    · decide +kernel
    · exact part106374
  · apply takeCell
    · decide +kernel
    · exact part106375
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5600 : scan (.fork 48 deck) 1 6 5 f5600 3 1505 1604 = true := by decide +kernel
theorem part294 : scan (.fork 48 deck) 1 6 6 f294 2 105 159 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5586
  · apply takeCell
    · decide +kernel
    · exact part5587
  · apply takeCell
    · decide +kernel
    · exact part5588
  · apply takeCell
    · decide +kernel
    · exact part5589
  · apply takeCell
    · decide +kernel
    · exact part5590
  · apply takeCell
    · decide +kernel
    · exact part5591
  · apply takeCell
    · decide +kernel
    · exact part5592
  · apply takeCell
    · decide +kernel
    · exact part5593
  · apply takeCell
    · decide +kernel
    · exact part5594
  · apply takeCell
    · decide +kernel
    · exact part5595
  · apply takeCell
    · decide +kernel
    · exact part5596
  · apply takeCell
    · decide +kernel
    · exact part5597
  · apply takeCell
    · decide +kernel
    · exact part5598
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5600
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5614 : scan (.fork 48 deck) 1 6 5 f5614 3 1015 1609 = true := by decide +kernel
theorem part5621 : scan (.fork 48 deck) 1 6 5 f5621 3 1715 1616 = true := by decide +kernel
theorem part106818 : scan (.fork 48 deck) 1 6 4 f106818 4 1815 16170 = true := by decide +kernel
theorem part106825 : scan (.fork 48 deck) 1 6 4 f106825 4 8815 16177 = true := by decide +kernel
theorem part106826 : scan (.fork 48 deck) 1 6 4 f106826 4 9815 16178 = true := by decide +kernel
theorem part106828 : scan (.fork 48 deck) 1 6 4 f106828 4 11815 16180 = true := by decide +kernel
theorem part106831 : scan (.fork 48 deck) 1 6 4 f106831 4 14815 16183 = true := by decide +kernel
theorem part106833 : scan (.fork 48 deck) 1 6 4 f106833 4 16815 16185 = true := by decide +kernel
theorem part106835 : scan (.fork 48 deck) 1 6 4 f106835 4 18815 16187 = true := by decide +kernel
theorem part5622 : scan (.fork 48 deck) 1 6 5 f5622 3 1815 1617 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106818
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106825
  · apply takeCell
    · decide +kernel
    · exact part106826
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106828
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106831
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106833
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106835
  · decide +kernel

theorem part5623 : scan (.fork 48 deck) 1 6 5 f5623 3 1915 1618 = true := by decide +kernel
theorem part295 : scan (.fork 48 deck) 1 6 6 f295 2 115 160 = true := by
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
    · exact part5614
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5621
  · apply takeCell
    · decide +kernel
    · exact part5622
  · apply takeCell
    · decide +kernel
    · exact part5623

theorem part5624 : scan (.fork 48 deck) 1 6 5 f5624 3 125 1610 = true := by decide +kernel
theorem part5625 : scan (.fork 48 deck) 1 6 5 f5625 3 225 1611 = true := by decide +kernel
theorem part5626 : scan (.fork 48 deck) 1 6 5 f5626 3 325 1612 = true := by decide +kernel
theorem part5627 : scan (.fork 48 deck) 1 6 5 f5627 3 425 1613 = true := by decide +kernel
theorem part5629 : scan (.fork 48 deck) 1 6 5 f5629 3 625 1615 = true := by decide +kernel
theorem part5630 : scan (.fork 48 deck) 1 6 5 f5630 3 725 1616 = true := by decide +kernel
theorem part5631 : scan (.fork 48 deck) 1 6 5 f5631 3 825 1617 = true := by decide +kernel
theorem part5632 : scan (.fork 48 deck) 1 6 5 f5632 3 925 1618 = true := by decide +kernel
theorem part5633 : scan (.fork 48 deck) 1 6 5 f5633 3 1025 1619 = true := by decide +kernel
theorem part107048 : scan (.fork 48 deck) 1 6 4 f107048 4 3125 16202 = true := by decide +kernel
theorem part107049 : scan (.fork 48 deck) 1 6 4 f107049 4 4125 16203 = true := by decide +kernel
theorem part107050 : scan (.fork 48 deck) 1 6 4 f107050 4 5125 16204 = true := by decide +kernel
theorem part107051 : scan (.fork 48 deck) 1 6 4 f107051 4 6125 16205 = true := by decide +kernel
theorem part107052 : scan (.fork 48 deck) 1 6 4 f107052 4 7125 16206 = true := by decide +kernel
theorem part107056 : scan (.fork 48 deck) 1 6 4 f107056 4 11125 16210 = true := by decide +kernel
theorem part107058 : scan (.fork 48 deck) 1 6 4 f107058 4 13125 16212 = true := by decide +kernel
theorem part107059 : scan (.fork 48 deck) 1 6 4 f107059 4 14125 16213 = true := by decide +kernel
theorem part5634 : scan (.fork 48 deck) 1 6 5 f5634 3 1125 1620 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107048
  · apply takeCell
    · decide +kernel
    · exact part107049
  · apply takeCell
    · decide +kernel
    · exact part107050
  · apply takeCell
    · decide +kernel
    · exact part107051
  · apply takeCell
    · decide +kernel
    · exact part107052
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107058
  · apply takeCell
    · decide +kernel
    · exact part107059
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5635 : scan (.fork 48 deck) 1 6 5 f5635 3 1225 1621 = true := by decide +kernel
theorem part5636 : scan (.fork 48 deck) 1 6 5 f5636 3 1325 1622 = true := by decide +kernel
theorem part5637 : scan (.fork 48 deck) 1 6 5 f5637 3 1425 1623 = true := by decide +kernel
theorem part5638 : scan (.fork 48 deck) 1 6 5 f5638 3 1525 1624 = true := by decide +kernel
theorem part296 : scan (.fork 48 deck) 1 6 6 f296 2 125 161 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5624
  · apply takeCell
    · decide +kernel
    · exact part5625
  · apply takeCell
    · decide +kernel
    · exact part5626
  · apply takeCell
    · decide +kernel
    · exact part5627
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5629
  · apply takeCell
    · decide +kernel
    · exact part5630
  · apply takeCell
    · decide +kernel
    · exact part5631
  · apply takeCell
    · decide +kernel
    · exact part5632
  · apply takeCell
    · decide +kernel
    · exact part5633
  · apply takeCell
    · decide +kernel
    · exact part5634
  · apply takeCell
    · decide +kernel
    · exact part5635
  · apply takeCell
    · decide +kernel
    · exact part5636
  · apply takeCell
    · decide +kernel
    · exact part5637
  · apply takeCell
    · decide +kernel
    · exact part5638
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107393 : scan (.fork 48 deck) 1 6 4 f107393 4 6035 16295 = true := by decide +kernel
theorem part107394 : scan (.fork 48 deck) 1 6 4 f107394 4 7035 16296 = true := by decide +kernel
theorem part107398 : scan (.fork 48 deck) 1 6 4 f107398 4 11035 16300 = true := by decide +kernel
theorem part107400 : scan (.fork 48 deck) 1 6 4 f107400 4 13035 16302 = true := by decide +kernel
theorem part107401 : scan (.fork 48 deck) 1 6 4 f107401 4 14035 16303 = true := by decide +kernel
theorem part107402 : scan (.fork 48 deck) 1 6 4 f107402 4 15035 16304 = true := by decide +kernel
theorem part107404 : scan (.fork 48 deck) 1 6 4 f107404 4 17035 16306 = true := by decide +kernel
theorem part107406 : scan (.fork 48 deck) 1 6 4 f107406 4 19035 16308 = true := by decide +kernel
theorem part5652 : scan (.fork 48 deck) 1 6 5 f5652 3 1035 1629 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107393
  · apply takeCell
    · decide +kernel
    · exact part107394
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107398
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107400
  · apply takeCell
    · decide +kernel
    · exact part107401
  · apply takeCell
    · decide +kernel
    · exact part107402
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107406

theorem part297 : scan (.fork 48 deck) 1 6 6 f297 2 135 162 = true := by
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
    · exact part5652
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5663 : scan (.fork 48 deck) 1 6 5 f5663 3 245 1631 = true := by decide +kernel
theorem part5664 : scan (.fork 48 deck) 1 6 5 f5664 3 345 1632 = true := by decide +kernel
theorem part5665 : scan (.fork 48 deck) 1 6 5 f5665 3 445 1633 = true := by decide +kernel
theorem part5666 : scan (.fork 48 deck) 1 6 5 f5666 3 545 1634 = true := by decide +kernel
theorem part5667 : scan (.fork 48 deck) 1 6 5 f5667 3 645 1635 = true := by decide +kernel
theorem part5668 : scan (.fork 48 deck) 1 6 5 f5668 3 745 1636 = true := by decide +kernel
theorem part5669 : scan (.fork 48 deck) 1 6 5 f5669 3 845 1637 = true := by decide +kernel
theorem part5670 : scan (.fork 48 deck) 1 6 5 f5670 3 945 1638 = true := by decide +kernel
theorem part5671 : scan (.fork 48 deck) 1 6 5 f5671 3 1045 1639 = true := by decide +kernel
theorem part5672 : scan (.fork 48 deck) 1 6 5 f5672 3 1145 1640 = true := by decide +kernel
theorem part5673 : scan (.fork 48 deck) 1 6 5 f5673 3 1245 1641 = true := by decide +kernel
theorem part5674 : scan (.fork 48 deck) 1 6 5 f5674 3 1345 1642 = true := by decide +kernel
theorem part5676 : scan (.fork 48 deck) 1 6 5 f5676 3 1545 1644 = true := by decide +kernel
theorem part5677 : scan (.fork 48 deck) 1 6 5 f5677 3 1645 1645 = true := by decide +kernel
theorem part5678 : scan (.fork 48 deck) 1 6 5 f5678 3 1745 1646 = true := by decide +kernel
theorem part5680 : scan (.fork 48 deck) 1 6 5 f5680 3 1945 1648 = true := by decide +kernel
theorem part298 : scan (.fork 48 deck) 1 6 6 f298 2 145 163 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5663
  · apply takeCell
    · decide +kernel
    · exact part5664
  · apply takeCell
    · decide +kernel
    · exact part5665
  · apply takeCell
    · decide +kernel
    · exact part5666
  · apply takeCell
    · decide +kernel
    · exact part5667
  · apply takeCell
    · decide +kernel
    · exact part5668
  · apply takeCell
    · decide +kernel
    · exact part5669
  · apply takeCell
    · decide +kernel
    · exact part5670
  · apply takeCell
    · decide +kernel
    · exact part5671
  · apply takeCell
    · decide +kernel
    · exact part5672
  · apply takeCell
    · decide +kernel
    · exact part5673
  · apply takeCell
    · decide +kernel
    · exact part5674
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5676
  · apply takeCell
    · decide +kernel
    · exact part5677
  · apply takeCell
    · decide +kernel
    · exact part5678
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5680

theorem part15 : scan (.fork 48 deck) 1 6 7 f15 1 15 15 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part285
  · apply takeCell
    · decide +kernel
    · exact part286
  · apply takeCell
    · decide +kernel
    · exact part287
  · apply takeCell
    · decide +kernel
    · exact part288
  · apply takeCell
    · decide +kernel
    · exact part289
  · apply takeCell
    · decide +kernel
    · exact part290
  · apply takeCell
    · decide +kernel
    · exact part291
  · apply takeCell
    · decide +kernel
    · exact part292
  · apply takeCell
    · decide +kernel
    · exact part293
  · apply takeCell
    · decide +kernel
    · exact part294
  · apply takeCell
    · decide +kernel
    · exact part295
  · apply takeCell
    · decide +kernel
    · exact part296
  · apply takeCell
    · decide +kernel
    · exact part297
  · apply takeCell
    · decide +kernel
    · exact part298
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part312 : scan (.fork 48 deck) 1 6 6 f312 2 96 168 = true := by decide +kernel
theorem part313 : scan (.fork 48 deck) 1 6 6 f313 2 106 169 = true := by decide +kernel
theorem part314 : scan (.fork 48 deck) 1 6 6 f314 2 116 170 = true := by decide +kernel
theorem part315 : scan (.fork 48 deck) 1 6 6 f315 2 126 171 = true := by decide +kernel
theorem part6004 : scan (.fork 48 deck) 1 6 5 f6004 3 136 1720 = true := by decide +kernel
theorem part6006 : scan (.fork 48 deck) 1 6 5 f6006 3 336 1722 = true := by decide +kernel
theorem part6008 : scan (.fork 48 deck) 1 6 5 f6008 3 536 1724 = true := by decide +kernel
theorem part6012 : scan (.fork 48 deck) 1 6 5 f6012 3 936 1728 = true := by decide +kernel
theorem part6013 : scan (.fork 48 deck) 1 6 5 f6013 3 1036 1729 = true := by decide +kernel
theorem part6014 : scan (.fork 48 deck) 1 6 5 f6014 3 1136 1730 = true := by decide +kernel
theorem part6016 : scan (.fork 48 deck) 1 6 5 f6016 3 1336 1732 = true := by decide +kernel
theorem part6021 : scan (.fork 48 deck) 1 6 5 f6021 3 1836 1737 = true := by decide +kernel
theorem part316 : scan (.fork 48 deck) 1 6 6 f316 2 136 172 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6004
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6008
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6012
  · apply takeCell
    · decide +kernel
    · exact part6013
  · apply takeCell
    · decide +kernel
    · exact part6014
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6016
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6021
  · decide +kernel

theorem part6023 : scan (.fork 48 deck) 1 6 5 f6023 3 146 1730 = true := by decide +kernel
theorem part6028 : scan (.fork 48 deck) 1 6 5 f6028 3 646 1735 = true := by decide +kernel
theorem part6029 : scan (.fork 48 deck) 1 6 5 f6029 3 746 1736 = true := by decide +kernel
theorem part6030 : scan (.fork 48 deck) 1 6 5 f6030 3 846 1737 = true := by decide +kernel
theorem part6031 : scan (.fork 48 deck) 1 6 5 f6031 3 946 1738 = true := by decide +kernel
theorem part6032 : scan (.fork 48 deck) 1 6 5 f6032 3 1046 1739 = true := by decide +kernel
theorem part6037 : scan (.fork 48 deck) 1 6 5 f6037 3 1546 1744 = true := by decide +kernel
theorem part6038 : scan (.fork 48 deck) 1 6 5 f6038 3 1646 1745 = true := by decide +kernel
theorem part6039 : scan (.fork 48 deck) 1 6 5 f6039 3 1746 1746 = true := by decide +kernel
theorem part6040 : scan (.fork 48 deck) 1 6 5 f6040 3 1846 1747 = true := by decide +kernel
theorem part317 : scan (.fork 48 deck) 1 6 6 f317 2 146 173 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6023
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6028
  · apply takeCell
    · decide +kernel
    · exact part6029
  · apply takeCell
    · decide +kernel
    · exact part6030
  · apply takeCell
    · decide +kernel
    · exact part6031
  · apply takeCell
    · decide +kernel
    · exact part6032
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6037
  · apply takeCell
    · decide +kernel
    · exact part6038
  · apply takeCell
    · decide +kernel
    · exact part6039
  · apply takeCell
    · decide +kernel
    · exact part6040
  · decide +kernel

theorem part318 : scan (.fork 48 deck) 1 6 6 f318 2 156 174 = true := by decide +kernel
theorem part6064 : scan (.fork 48 deck) 1 6 5 f6064 3 466 1753 = true := by decide +kernel
theorem part6065 : scan (.fork 48 deck) 1 6 5 f6065 3 566 1754 = true := by decide +kernel
theorem part6066 : scan (.fork 48 deck) 1 6 5 f6066 3 666 1755 = true := by decide +kernel
theorem part6067 : scan (.fork 48 deck) 1 6 5 f6067 3 766 1756 = true := by decide +kernel
theorem part6071 : scan (.fork 48 deck) 1 6 5 f6071 3 1166 1760 = true := by decide +kernel
theorem part6073 : scan (.fork 48 deck) 1 6 5 f6073 3 1366 1762 = true := by decide +kernel
theorem part6075 : scan (.fork 48 deck) 1 6 5 f6075 3 1566 1764 = true := by decide +kernel
theorem part6076 : scan (.fork 48 deck) 1 6 5 f6076 3 1666 1765 = true := by decide +kernel
theorem part6078 : scan (.fork 48 deck) 1 6 5 f6078 3 1866 1767 = true := by decide +kernel
theorem part319 : scan (.fork 48 deck) 1 6 6 f319 2 166 175 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6064
  · apply takeCell
    · decide +kernel
    · exact part6065
  · apply takeCell
    · decide +kernel
    · exact part6066
  · apply takeCell
    · decide +kernel
    · exact part6067
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6071
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6073
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6075
  · apply takeCell
    · decide +kernel
    · exact part6076
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6078
  · decide +kernel

theorem part115520 : scan (.fork 48 deck) 1 6 4 f115520 4 176 17600 = true := by decide +kernel
theorem part115522 : scan (.fork 48 deck) 1 6 4 f115522 4 2176 17602 = true := by decide +kernel
theorem part115524 : scan (.fork 48 deck) 1 6 4 f115524 4 4176 17604 = true := by decide +kernel
theorem part115534 : scan (.fork 48 deck) 1 6 4 f115534 4 14176 17614 = true := by decide +kernel
theorem part115536 : scan (.fork 48 deck) 1 6 4 f115536 4 16176 17616 = true := by decide +kernel
theorem part115537 : scan (.fork 48 deck) 1 6 4 f115537 4 17176 17617 = true := by decide +kernel
theorem part115538 : scan (.fork 48 deck) 1 6 4 f115538 4 18176 17618 = true := by decide +kernel
theorem part6080 : scan (.fork 48 deck) 1 6 5 f6080 3 176 1760 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part115520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115524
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
    · exact part115534
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115536
  · apply takeCell
    · decide +kernel
    · exact part115537
  · apply takeCell
    · decide +kernel
    · exact part115538

theorem part6081 : scan (.fork 48 deck) 1 6 5 f6081 3 276 1761 = true := by decide +kernel
theorem part6082 : scan (.fork 48 deck) 1 6 5 f6082 3 376 1762 = true := by decide +kernel
theorem part6083 : scan (.fork 48 deck) 1 6 5 f6083 3 476 1763 = true := by decide +kernel
theorem part6084 : scan (.fork 48 deck) 1 6 5 f6084 3 576 1764 = true := by decide +kernel
theorem part6085 : scan (.fork 48 deck) 1 6 5 f6085 3 676 1765 = true := by decide +kernel
theorem part6086 : scan (.fork 48 deck) 1 6 5 f6086 3 776 1766 = true := by decide +kernel
theorem part6087 : scan (.fork 48 deck) 1 6 5 f6087 3 876 1767 = true := by decide +kernel
theorem part115674 : scan (.fork 48 deck) 1 6 4 f115674 4 2976 17682 = true := by decide +kernel
theorem part115676 : scan (.fork 48 deck) 1 6 4 f115676 4 4976 17684 = true := by decide +kernel
theorem part115679 : scan (.fork 48 deck) 1 6 4 f115679 4 7976 17687 = true := by decide +kernel
theorem part115680 : scan (.fork 48 deck) 1 6 4 f115680 4 8976 17688 = true := by decide +kernel
theorem part115684 : scan (.fork 48 deck) 1 6 4 f115684 4 12976 17692 = true := by decide +kernel
theorem part115686 : scan (.fork 48 deck) 1 6 4 f115686 4 14976 17694 = true := by decide +kernel
theorem part115688 : scan (.fork 48 deck) 1 6 4 f115688 4 16976 17696 = true := by decide +kernel
theorem part115689 : scan (.fork 48 deck) 1 6 4 f115689 4 17976 17697 = true := by decide +kernel
theorem part6088 : scan (.fork 48 deck) 1 6 5 f6088 3 976 1768 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115674
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115676
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115679
  · apply takeCell
    · decide +kernel
    · exact part115680
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115686
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115688
  · apply takeCell
    · decide +kernel
    · exact part115689
  · decide +kernel

theorem part6089 : scan (.fork 48 deck) 1 6 5 f6089 3 1076 1769 = true := by decide +kernel
theorem part6090 : scan (.fork 48 deck) 1 6 5 f6090 3 1176 1770 = true := by decide +kernel
theorem part6091 : scan (.fork 48 deck) 1 6 5 f6091 3 1276 1771 = true := by decide +kernel
theorem part6092 : scan (.fork 48 deck) 1 6 5 f6092 3 1376 1772 = true := by decide +kernel
theorem part6093 : scan (.fork 48 deck) 1 6 5 f6093 3 1476 1773 = true := by decide +kernel
theorem part6094 : scan (.fork 48 deck) 1 6 5 f6094 3 1576 1774 = true := by decide +kernel
theorem part6095 : scan (.fork 48 deck) 1 6 5 f6095 3 1676 1775 = true := by decide +kernel
theorem part6096 : scan (.fork 48 deck) 1 6 5 f6096 3 1776 1776 = true := by decide +kernel
theorem part115845 : scan (.fork 48 deck) 1 6 4 f115845 4 3876 17772 = true := by decide +kernel
theorem part115847 : scan (.fork 48 deck) 1 6 4 f115847 4 5876 17774 = true := by decide +kernel
theorem part115849 : scan (.fork 48 deck) 1 6 4 f115849 4 7876 17776 = true := by decide +kernel
theorem part115850 : scan (.fork 48 deck) 1 6 4 f115850 4 8876 17777 = true := by decide +kernel
theorem part115854 : scan (.fork 48 deck) 1 6 4 f115854 4 12876 17781 = true := by decide +kernel
theorem part115855 : scan (.fork 48 deck) 1 6 4 f115855 4 13876 17782 = true := by decide +kernel
theorem part115856 : scan (.fork 48 deck) 1 6 4 f115856 4 14876 17783 = true := by decide +kernel
theorem part115859 : scan (.fork 48 deck) 1 6 4 f115859 4 17876 17786 = true := by decide +kernel
theorem part6097 : scan (.fork 48 deck) 1 6 5 f6097 3 1876 1777 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115845
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115847
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115849
  · apply takeCell
    · decide +kernel
    · exact part115850
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115854
  · apply takeCell
    · decide +kernel
    · exact part115855
  · apply takeCell
    · decide +kernel
    · exact part115856
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part115859
  · decide +kernel
  · decide +kernel

theorem part6098 : scan (.fork 48 deck) 1 6 5 f6098 3 1976 1778 = true := by decide +kernel
theorem part320 : scan (.fork 48 deck) 1 6 6 f320 2 176 176 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6080
  · apply takeCell
    · decide +kernel
    · exact part6081
  · apply takeCell
    · decide +kernel
    · exact part6082
  · apply takeCell
    · decide +kernel
    · exact part6083
  · apply takeCell
    · decide +kernel
    · exact part6084
  · apply takeCell
    · decide +kernel
    · exact part6085
  · apply takeCell
    · decide +kernel
    · exact part6086
  · apply takeCell
    · decide +kernel
    · exact part6087
  · apply takeCell
    · decide +kernel
    · exact part6088
  · apply takeCell
    · decide +kernel
    · exact part6089
  · apply takeCell
    · decide +kernel
    · exact part6090
  · apply takeCell
    · decide +kernel
    · exact part6091
  · apply takeCell
    · decide +kernel
    · exact part6092
  · apply takeCell
    · decide +kernel
    · exact part6093
  · apply takeCell
    · decide +kernel
    · exact part6094
  · apply takeCell
    · decide +kernel
    · exact part6095
  · apply takeCell
    · decide +kernel
    · exact part6096
  · apply takeCell
    · decide +kernel
    · exact part6097
  · apply takeCell
    · decide +kernel
    · exact part6098

theorem part6099 : scan (.fork 48 deck) 1 6 5 f6099 3 186 1770 = true := by decide +kernel
theorem part6100 : scan (.fork 48 deck) 1 6 5 f6100 3 286 1771 = true := by decide +kernel
theorem part6101 : scan (.fork 48 deck) 1 6 5 f6101 3 386 1772 = true := by decide +kernel
theorem part6102 : scan (.fork 48 deck) 1 6 5 f6102 3 486 1773 = true := by decide +kernel
theorem part6103 : scan (.fork 48 deck) 1 6 5 f6103 3 586 1774 = true := by decide +kernel
theorem part6104 : scan (.fork 48 deck) 1 6 5 f6104 3 686 1775 = true := by decide +kernel
theorem part6105 : scan (.fork 48 deck) 1 6 5 f6105 3 786 1776 = true := by decide +kernel
theorem part6106 : scan (.fork 48 deck) 1 6 5 f6106 3 886 1777 = true := by decide +kernel
theorem part6107 : scan (.fork 48 deck) 1 6 5 f6107 3 986 1778 = true := by decide +kernel
theorem part6108 : scan (.fork 48 deck) 1 6 5 f6108 3 1086 1779 = true := by decide +kernel
theorem part6109 : scan (.fork 48 deck) 1 6 5 f6109 3 1186 1780 = true := by decide +kernel
theorem part6110 : scan (.fork 48 deck) 1 6 5 f6110 3 1286 1781 = true := by decide +kernel
theorem part6112 : scan (.fork 48 deck) 1 6 5 f6112 3 1486 1783 = true := by decide +kernel
theorem part6113 : scan (.fork 48 deck) 1 6 5 f6113 3 1586 1784 = true := by decide +kernel
theorem part116166 : scan (.fork 48 deck) 1 6 4 f116166 4 1686 17850 = true := by decide +kernel
theorem part116169 : scan (.fork 48 deck) 1 6 4 f116169 4 4686 17853 = true := by decide +kernel
theorem part116170 : scan (.fork 48 deck) 1 6 4 f116170 4 5686 17854 = true := by decide +kernel
theorem part116171 : scan (.fork 48 deck) 1 6 4 f116171 4 6686 17855 = true := by decide +kernel
theorem part116172 : scan (.fork 48 deck) 1 6 4 f116172 4 7686 17856 = true := by decide +kernel
theorem part116174 : scan (.fork 48 deck) 1 6 4 f116174 4 9686 17858 = true := by decide +kernel
theorem part116175 : scan (.fork 48 deck) 1 6 4 f116175 4 10686 17859 = true := by decide +kernel
theorem part116178 : scan (.fork 48 deck) 1 6 4 f116178 4 13686 17862 = true := by decide +kernel
theorem part116180 : scan (.fork 48 deck) 1 6 4 f116180 4 15686 17864 = true := by decide +kernel
theorem part6114 : scan (.fork 48 deck) 1 6 5 f6114 3 1686 1785 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116166
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116169
  · apply takeCell
    · decide +kernel
    · exact part116170
  · apply takeCell
    · decide +kernel
    · exact part116171
  · apply takeCell
    · decide +kernel
    · exact part116172
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116174
  · apply takeCell
    · decide +kernel
    · exact part116175
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116178
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116180
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6115 : scan (.fork 48 deck) 1 6 5 f6115 3 1786 1786 = true := by decide +kernel
theorem part6116 : scan (.fork 48 deck) 1 6 5 f6116 3 1886 1787 = true := by decide +kernel
theorem part321 : scan (.fork 48 deck) 1 6 6 f321 2 186 177 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6099
  · apply takeCell
    · decide +kernel
    · exact part6100
  · apply takeCell
    · decide +kernel
    · exact part6101
  · apply takeCell
    · decide +kernel
    · exact part6102
  · apply takeCell
    · decide +kernel
    · exact part6103
  · apply takeCell
    · decide +kernel
    · exact part6104
  · apply takeCell
    · decide +kernel
    · exact part6105
  · apply takeCell
    · decide +kernel
    · exact part6106
  · apply takeCell
    · decide +kernel
    · exact part6107
  · apply takeCell
    · decide +kernel
    · exact part6108
  · apply takeCell
    · decide +kernel
    · exact part6109
  · apply takeCell
    · decide +kernel
    · exact part6110
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6112
  · apply takeCell
    · decide +kernel
    · exact part6113
  · apply takeCell
    · decide +kernel
    · exact part6114
  · apply takeCell
    · decide +kernel
    · exact part6115
  · apply takeCell
    · decide +kernel
    · exact part6116
  · decide +kernel

theorem part116244 : scan (.fork 48 deck) 1 6 4 f116244 4 2196 17802 = true := by decide +kernel
theorem part116247 : scan (.fork 48 deck) 1 6 4 f116247 4 5196 17805 = true := by decide +kernel
theorem part116248 : scan (.fork 48 deck) 1 6 4 f116248 4 6196 17806 = true := by decide +kernel
theorem part116250 : scan (.fork 48 deck) 1 6 4 f116250 4 8196 17808 = true := by decide +kernel
theorem part116252 : scan (.fork 48 deck) 1 6 4 f116252 4 10196 17810 = true := by decide +kernel
theorem part116255 : scan (.fork 48 deck) 1 6 4 f116255 4 13196 17813 = true := by decide +kernel
theorem part116256 : scan (.fork 48 deck) 1 6 4 f116256 4 14196 17814 = true := by decide +kernel
theorem part116257 : scan (.fork 48 deck) 1 6 4 f116257 4 15196 17815 = true := by decide +kernel
theorem part116258 : scan (.fork 48 deck) 1 6 4 f116258 4 16196 17816 = true := by decide +kernel
theorem part6118 : scan (.fork 48 deck) 1 6 5 f6118 3 196 1780 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116244
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116247
  · apply takeCell
    · decide +kernel
    · exact part116248
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116250
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116252
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116255
  · apply takeCell
    · decide +kernel
    · exact part116256
  · apply takeCell
    · decide +kernel
    · exact part116257
  · apply takeCell
    · decide +kernel
    · exact part116258
  · decide +kernel
  · decide +kernel

theorem part6119 : scan (.fork 48 deck) 1 6 5 f6119 3 296 1781 = true := by decide +kernel
theorem part6120 : scan (.fork 48 deck) 1 6 5 f6120 3 396 1782 = true := by decide +kernel
theorem part6121 : scan (.fork 48 deck) 1 6 5 f6121 3 496 1783 = true := by decide +kernel
theorem part6122 : scan (.fork 48 deck) 1 6 5 f6122 3 596 1784 = true := by decide +kernel
theorem part6123 : scan (.fork 48 deck) 1 6 5 f6123 3 696 1785 = true := by decide +kernel
theorem part6124 : scan (.fork 48 deck) 1 6 5 f6124 3 796 1786 = true := by decide +kernel
theorem part6125 : scan (.fork 48 deck) 1 6 5 f6125 3 896 1787 = true := by decide +kernel
theorem part6126 : scan (.fork 48 deck) 1 6 5 f6126 3 996 1788 = true := by decide +kernel
theorem part6127 : scan (.fork 48 deck) 1 6 5 f6127 3 1096 1789 = true := by decide +kernel
theorem part6128 : scan (.fork 48 deck) 1 6 5 f6128 3 1196 1790 = true := by decide +kernel
theorem part6129 : scan (.fork 48 deck) 1 6 5 f6129 3 1296 1791 = true := by decide +kernel
theorem part6130 : scan (.fork 48 deck) 1 6 5 f6130 3 1396 1792 = true := by decide +kernel
theorem part6131 : scan (.fork 48 deck) 1 6 5 f6131 3 1496 1793 = true := by decide +kernel
theorem part6132 : scan (.fork 48 deck) 1 6 5 f6132 3 1596 1794 = true := by decide +kernel
theorem part6133 : scan (.fork 48 deck) 1 6 5 f6133 3 1696 1795 = true := by decide +kernel
theorem part6134 : scan (.fork 48 deck) 1 6 5 f6134 3 1796 1796 = true := by decide +kernel
theorem part6135 : scan (.fork 48 deck) 1 6 5 f6135 3 1896 1797 = true := by decide +kernel
theorem part6136 : scan (.fork 48 deck) 1 6 5 f6136 3 1996 1798 = true := by decide +kernel
theorem part322 : scan (.fork 48 deck) 1 6 6 f322 2 196 178 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6118
  · apply takeCell
    · decide +kernel
    · exact part6119
  · apply takeCell
    · decide +kernel
    · exact part6120
  · apply takeCell
    · decide +kernel
    · exact part6121
  · apply takeCell
    · decide +kernel
    · exact part6122
  · apply takeCell
    · decide +kernel
    · exact part6123
  · apply takeCell
    · decide +kernel
    · exact part6124
  · apply takeCell
    · decide +kernel
    · exact part6125
  · apply takeCell
    · decide +kernel
    · exact part6126
  · apply takeCell
    · decide +kernel
    · exact part6127
  · apply takeCell
    · decide +kernel
    · exact part6128
  · apply takeCell
    · decide +kernel
    · exact part6129
  · apply takeCell
    · decide +kernel
    · exact part6130
  · apply takeCell
    · decide +kernel
    · exact part6131
  · apply takeCell
    · decide +kernel
    · exact part6132
  · apply takeCell
    · decide +kernel
    · exact part6133
  · apply takeCell
    · decide +kernel
    · exact part6134
  · apply takeCell
    · decide +kernel
    · exact part6135
  · apply takeCell
    · decide +kernel
    · exact part6136

theorem part16 : scan (.fork 48 deck) 1 6 7 f16 1 16 16 = true := by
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
    · exact part312
  · apply takeCell
    · decide +kernel
    · exact part313
  · apply takeCell
    · decide +kernel
    · exact part314
  · apply takeCell
    · decide +kernel
    · exact part315
  · apply takeCell
    · decide +kernel
    · exact part316
  · apply takeCell
    · decide +kernel
    · exact part317
  · apply takeCell
    · decide +kernel
    · exact part318
  · apply takeCell
    · decide +kernel
    · exact part319
  · apply takeCell
    · decide +kernel
    · exact part320
  · apply takeCell
    · decide +kernel
    · exact part321
  · apply takeCell
    · decide +kernel
    · exact part322

theorem part6138 : scan (.fork 48 deck) 1 6 5 f6138 3 117 1701 = true := by decide +kernel
theorem part6139 : scan (.fork 48 deck) 1 6 5 f6139 3 217 1702 = true := by decide +kernel
theorem part6140 : scan (.fork 48 deck) 1 6 5 f6140 3 317 1703 = true := by decide +kernel
theorem part6141 : scan (.fork 48 deck) 1 6 5 f6141 3 417 1704 = true := by decide +kernel
theorem part6142 : scan (.fork 48 deck) 1 6 5 f6142 3 517 1705 = true := by decide +kernel
theorem part6143 : scan (.fork 48 deck) 1 6 5 f6143 3 617 1706 = true := by decide +kernel
theorem part6144 : scan (.fork 48 deck) 1 6 5 f6144 3 717 1707 = true := by decide +kernel
theorem part6145 : scan (.fork 48 deck) 1 6 5 f6145 3 817 1708 = true := by decide +kernel
theorem part6146 : scan (.fork 48 deck) 1 6 5 f6146 3 917 1709 = true := by decide +kernel
theorem part116793 : scan (.fork 48 deck) 1 6 4 f116793 4 1017 17100 = true := by decide +kernel
theorem part116794 : scan (.fork 48 deck) 1 6 4 f116794 4 2017 17101 = true := by decide +kernel
theorem part116796 : scan (.fork 48 deck) 1 6 4 f116796 4 4017 17103 = true := by decide +kernel
theorem part116802 : scan (.fork 48 deck) 1 6 4 f116802 4 10017 17109 = true := by decide +kernel
theorem part116805 : scan (.fork 48 deck) 1 6 4 f116805 4 13017 17112 = true := by decide +kernel
theorem part6147 : scan (.fork 48 deck) 1 6 5 f6147 3 1017 1710 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part116793
  · apply takeCell
    · decide +kernel
    · exact part116794
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116796
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116802
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part116805
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6148 : scan (.fork 48 deck) 1 6 5 f6148 3 1117 1711 = true := by decide +kernel
theorem part6149 : scan (.fork 48 deck) 1 6 5 f6149 3 1217 1712 = true := by decide +kernel
theorem part6150 : scan (.fork 48 deck) 1 6 5 f6150 3 1317 1713 = true := by decide +kernel
theorem part6151 : scan (.fork 48 deck) 1 6 5 f6151 3 1417 1714 = true := by decide +kernel
theorem part6152 : scan (.fork 48 deck) 1 6 5 f6152 3 1517 1715 = true := by decide +kernel
theorem part6153 : scan (.fork 48 deck) 1 6 5 f6153 3 1617 1716 = true := by decide +kernel
theorem part6154 : scan (.fork 48 deck) 1 6 5 f6154 3 1717 1717 = true := by decide +kernel
theorem part6155 : scan (.fork 48 deck) 1 6 5 f6155 3 1817 1718 = true := by decide +kernel
theorem part323 : scan (.fork 48 deck) 1 6 6 f323 2 17 170 = true := by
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

theorem part6156 : scan (.fork 48 deck) 1 6 5 f6156 3 27 1710 = true := by decide +kernel
theorem part6157 : scan (.fork 48 deck) 1 6 5 f6157 3 127 1711 = true := by decide +kernel
theorem part6158 : scan (.fork 48 deck) 1 6 5 f6158 3 227 1712 = true := by decide +kernel
theorem part6159 : scan (.fork 48 deck) 1 6 5 f6159 3 327 1713 = true := by decide +kernel
theorem part6160 : scan (.fork 48 deck) 1 6 5 f6160 3 427 1714 = true := by decide +kernel
theorem part6161 : scan (.fork 48 deck) 1 6 5 f6161 3 527 1715 = true := by decide +kernel
theorem part6162 : scan (.fork 48 deck) 1 6 5 f6162 3 627 1716 = true := by decide +kernel
theorem part6163 : scan (.fork 48 deck) 1 6 5 f6163 3 727 1717 = true := by decide +kernel
theorem part6166 : scan (.fork 48 deck) 1 6 5 f6166 3 1027 1720 = true := by decide +kernel
theorem part6167 : scan (.fork 48 deck) 1 6 5 f6167 3 1127 1721 = true := by decide +kernel
theorem part6168 : scan (.fork 48 deck) 1 6 5 f6168 3 1227 1722 = true := by decide +kernel
theorem part6170 : scan (.fork 48 deck) 1 6 5 f6170 3 1427 1724 = true := by decide +kernel
theorem part6171 : scan (.fork 48 deck) 1 6 5 f6171 3 1527 1725 = true := by decide +kernel
theorem part6172 : scan (.fork 48 deck) 1 6 5 f6172 3 1627 1726 = true := by decide +kernel
theorem part6173 : scan (.fork 48 deck) 1 6 5 f6173 3 1727 1727 = true := by decide +kernel
theorem part324 : scan (.fork 48 deck) 1 6 6 f324 2 27 171 = true := by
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
  · decide +kernel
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
  · decide +kernel

theorem part6176 : scan (.fork 48 deck) 1 6 5 f6176 3 137 1721 = true := by decide +kernel
theorem part6177 : scan (.fork 48 deck) 1 6 5 f6177 3 237 1722 = true := by decide +kernel
theorem part6178 : scan (.fork 48 deck) 1 6 5 f6178 3 337 1723 = true := by decide +kernel
theorem part6179 : scan (.fork 48 deck) 1 6 5 f6179 3 437 1724 = true := by decide +kernel
theorem part6181 : scan (.fork 48 deck) 1 6 5 f6181 3 637 1726 = true := by decide +kernel
theorem part6182 : scan (.fork 48 deck) 1 6 5 f6182 3 737 1727 = true := by decide +kernel
theorem part6184 : scan (.fork 48 deck) 1 6 5 f6184 3 937 1729 = true := by decide +kernel
theorem part6189 : scan (.fork 48 deck) 1 6 5 f6189 3 1437 1734 = true := by decide +kernel
theorem part6190 : scan (.fork 48 deck) 1 6 5 f6190 3 1537 1735 = true := by decide +kernel
theorem part6191 : scan (.fork 48 deck) 1 6 5 f6191 3 1637 1736 = true := by decide +kernel
theorem part6193 : scan (.fork 48 deck) 1 6 5 f6193 3 1837 1738 = true := by decide +kernel
theorem part325 : scan (.fork 48 deck) 1 6 6 f325 2 37 172 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6184
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6189
  · apply takeCell
    · decide +kernel
    · exact part6190
  · apply takeCell
    · decide +kernel
    · exact part6191
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6193

theorem part6194 : scan (.fork 48 deck) 1 6 5 f6194 3 47 1730 = true := by decide +kernel
theorem part6195 : scan (.fork 48 deck) 1 6 5 f6195 3 147 1731 = true := by decide +kernel
theorem part6197 : scan (.fork 48 deck) 1 6 5 f6197 3 347 1733 = true := by decide +kernel
theorem part6198 : scan (.fork 48 deck) 1 6 5 f6198 3 447 1734 = true := by decide +kernel
theorem part6199 : scan (.fork 48 deck) 1 6 5 f6199 3 547 1735 = true := by decide +kernel
theorem part6200 : scan (.fork 48 deck) 1 6 5 f6200 3 647 1736 = true := by decide +kernel
theorem part326 : scan (.fork 48 deck) 1 6 6 f326 2 47 173 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6194
  · apply takeCell
    · decide +kernel
    · exact part6195
  · decide +kernel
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

theorem part6222 : scan (.fork 48 deck) 1 6 5 f6222 3 957 1749 = true := by decide +kernel
theorem part6224 : scan (.fork 48 deck) 1 6 5 f6224 3 1157 1751 = true := by decide +kernel
theorem part6226 : scan (.fork 48 deck) 1 6 5 f6226 3 1357 1753 = true := by decide +kernel
theorem part6229 : scan (.fork 48 deck) 1 6 5 f6229 3 1657 1756 = true := by decide +kernel
theorem part6230 : scan (.fork 48 deck) 1 6 5 f6230 3 1757 1757 = true := by decide +kernel
theorem part6231 : scan (.fork 48 deck) 1 6 5 f6231 3 1857 1758 = true := by decide +kernel
theorem part327 : scan (.fork 48 deck) 1 6 6 f327 2 57 174 = true := by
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
    · exact part6222
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6224
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6226
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6229
  · apply takeCell
    · decide +kernel
    · exact part6230
  · apply takeCell
    · decide +kernel
    · exact part6231

theorem part6232 : scan (.fork 48 deck) 1 6 5 f6232 3 67 1750 = true := by decide +kernel
theorem part6233 : scan (.fork 48 deck) 1 6 5 f6233 3 167 1751 = true := by decide +kernel
theorem part6234 : scan (.fork 48 deck) 1 6 5 f6234 3 267 1752 = true := by decide +kernel
theorem part6235 : scan (.fork 48 deck) 1 6 5 f6235 3 367 1753 = true := by decide +kernel
theorem part6236 : scan (.fork 48 deck) 1 6 5 f6236 3 467 1754 = true := by decide +kernel
theorem part6237 : scan (.fork 48 deck) 1 6 5 f6237 3 567 1755 = true := by decide +kernel
theorem part6238 : scan (.fork 48 deck) 1 6 5 f6238 3 667 1756 = true := by decide +kernel
theorem part6240 : scan (.fork 48 deck) 1 6 5 f6240 3 867 1758 = true := by decide +kernel
theorem part6241 : scan (.fork 48 deck) 1 6 5 f6241 3 967 1759 = true := by decide +kernel
theorem part6242 : scan (.fork 48 deck) 1 6 5 f6242 3 1067 1760 = true := by decide +kernel
theorem part328 : scan (.fork 48 deck) 1 6 6 f328 2 67 175 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6259 : scan (.fork 48 deck) 1 6 5 f6259 3 877 1768 = true := by decide +kernel
theorem part6260 : scan (.fork 48 deck) 1 6 5 f6260 3 977 1769 = true := by decide +kernel
theorem part6262 : scan (.fork 48 deck) 1 6 5 f6262 3 1177 1771 = true := by decide +kernel
theorem part6264 : scan (.fork 48 deck) 1 6 5 f6264 3 1377 1773 = true := by decide +kernel
theorem part6265 : scan (.fork 48 deck) 1 6 5 f6265 3 1477 1774 = true := by decide +kernel
theorem part6266 : scan (.fork 48 deck) 1 6 5 f6266 3 1577 1775 = true := by decide +kernel
theorem part6267 : scan (.fork 48 deck) 1 6 5 f6267 3 1677 1776 = true := by decide +kernel
theorem part6268 : scan (.fork 48 deck) 1 6 5 f6268 3 1777 1777 = true := by decide +kernel
theorem part6269 : scan (.fork 48 deck) 1 6 5 f6269 3 1877 1778 = true := by decide +kernel
theorem part329 : scan (.fork 48 deck) 1 6 6 f329 2 77 176 = true := by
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
    · exact part6259
  · apply takeCell
    · decide +kernel
    · exact part6260
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6262
  · decide +kernel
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

theorem part6270 : scan (.fork 48 deck) 1 6 5 f6270 3 87 1770 = true := by decide +kernel
theorem part6271 : scan (.fork 48 deck) 1 6 5 f6271 3 187 1771 = true := by decide +kernel
theorem part6272 : scan (.fork 48 deck) 1 6 5 f6272 3 287 1772 = true := by decide +kernel
theorem part6273 : scan (.fork 48 deck) 1 6 5 f6273 3 387 1773 = true := by decide +kernel
theorem part6274 : scan (.fork 48 deck) 1 6 5 f6274 3 487 1774 = true := by decide +kernel
theorem part6275 : scan (.fork 48 deck) 1 6 5 f6275 3 587 1775 = true := by decide +kernel
theorem part6276 : scan (.fork 48 deck) 1 6 5 f6276 3 687 1776 = true := by decide +kernel
theorem part6278 : scan (.fork 48 deck) 1 6 5 f6278 3 887 1778 = true := by decide +kernel
theorem part6280 : scan (.fork 48 deck) 1 6 5 f6280 3 1087 1780 = true := by decide +kernel
theorem part6281 : scan (.fork 48 deck) 1 6 5 f6281 3 1187 1781 = true := by decide +kernel
theorem part330 : scan (.fork 48 deck) 1 6 6 f330 2 87 177 = true := by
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part331 : scan (.fork 48 deck) 1 6 6 f331 2 97 178 = true := by decide +kernel
theorem part6309 : scan (.fork 48 deck) 1 6 5 f6309 3 207 1791 = true := by decide +kernel
theorem part6310 : scan (.fork 48 deck) 1 6 5 f6310 3 307 1792 = true := by decide +kernel
theorem part6311 : scan (.fork 48 deck) 1 6 5 f6311 3 407 1793 = true := by decide +kernel
theorem part6314 : scan (.fork 48 deck) 1 6 5 f6314 3 707 1796 = true := by decide +kernel
theorem part6315 : scan (.fork 48 deck) 1 6 5 f6315 3 807 1797 = true := by decide +kernel
theorem part6316 : scan (.fork 48 deck) 1 6 5 f6316 3 907 1798 = true := by decide +kernel
theorem part6317 : scan (.fork 48 deck) 1 6 5 f6317 3 1007 1799 = true := by decide +kernel
theorem part6318 : scan (.fork 48 deck) 1 6 5 f6318 3 1107 1800 = true := by decide +kernel
theorem part6319 : scan (.fork 48 deck) 1 6 5 f6319 3 1207 1801 = true := by decide +kernel
theorem part6320 : scan (.fork 48 deck) 1 6 5 f6320 3 1307 1802 = true := by decide +kernel
theorem part6321 : scan (.fork 48 deck) 1 6 5 f6321 3 1407 1803 = true := by decide +kernel
theorem part6325 : scan (.fork 48 deck) 1 6 5 f6325 3 1807 1807 = true := by decide +kernel
theorem part332 : scan (.fork 48 deck) 1 6 6 f332 2 107 179 = true := by
  apply attach
  apply all19
  · decide +kernel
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6325
  · decide +kernel

theorem part6336 : scan (.fork 48 deck) 1 6 5 f6336 3 1017 1809 = true := by decide +kernel
theorem part6342 : scan (.fork 48 deck) 1 6 5 f6342 3 1617 1815 = true := by decide +kernel
theorem part6343 : scan (.fork 48 deck) 1 6 5 f6343 3 1717 1816 = true := by decide +kernel
theorem part6344 : scan (.fork 48 deck) 1 6 5 f6344 3 1817 1817 = true := by decide +kernel
theorem part333 : scan (.fork 48 deck) 1 6 6 f333 2 117 180 = true := by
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
    · exact part6336
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6342
  · apply takeCell
    · decide +kernel
    · exact part6343
  · apply takeCell
    · decide +kernel
    · exact part6344
  · decide +kernel

theorem part6346 : scan (.fork 48 deck) 1 6 5 f6346 3 127 1810 = true := by decide +kernel
theorem part6348 : scan (.fork 48 deck) 1 6 5 f6348 3 327 1812 = true := by decide +kernel
theorem part6349 : scan (.fork 48 deck) 1 6 5 f6349 3 427 1813 = true := by decide +kernel
theorem part6350 : scan (.fork 48 deck) 1 6 5 f6350 3 527 1814 = true := by decide +kernel
theorem part6352 : scan (.fork 48 deck) 1 6 5 f6352 3 727 1816 = true := by decide +kernel
theorem part6354 : scan (.fork 48 deck) 1 6 5 f6354 3 927 1818 = true := by decide +kernel
theorem part6355 : scan (.fork 48 deck) 1 6 5 f6355 3 1027 1819 = true := by decide +kernel
theorem part6358 : scan (.fork 48 deck) 1 6 5 f6358 3 1327 1822 = true := by decide +kernel
theorem part334 : scan (.fork 48 deck) 1 6 6 f334 2 127 181 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6346
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6348
  · apply takeCell
    · decide +kernel
    · exact part6349
  · apply takeCell
    · decide +kernel
    · exact part6350
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6352
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6354
  · apply takeCell
    · decide +kernel
    · exact part6355
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6358
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part6374 : scan (.fork 48 deck) 1 6 5 f6374 3 1037 1829 = true := by decide +kernel
theorem part6381 : scan (.fork 48 deck) 1 6 5 f6381 3 1737 1836 = true := by decide +kernel
theorem part6382 : scan (.fork 48 deck) 1 6 5 f6382 3 1837 1837 = true := by decide +kernel
theorem part6383 : scan (.fork 48 deck) 1 6 5 f6383 3 1937 1838 = true := by decide +kernel
theorem part335 : scan (.fork 48 deck) 1 6 6 f335 2 137 182 = true := by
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

theorem part6385 : scan (.fork 48 deck) 1 6 5 f6385 3 247 1831 = true := by decide +kernel
theorem part6386 : scan (.fork 48 deck) 1 6 5 f6386 3 347 1832 = true := by decide +kernel
theorem part6387 : scan (.fork 48 deck) 1 6 5 f6387 3 447 1833 = true := by decide +kernel
theorem part6391 : scan (.fork 48 deck) 1 6 5 f6391 3 847 1837 = true := by decide +kernel
theorem part6392 : scan (.fork 48 deck) 1 6 5 f6392 3 947 1838 = true := by decide +kernel
theorem part6393 : scan (.fork 48 deck) 1 6 5 f6393 3 1047 1839 = true := by decide +kernel
theorem part6397 : scan (.fork 48 deck) 1 6 5 f6397 3 1447 1843 = true := by decide +kernel
theorem part6398 : scan (.fork 48 deck) 1 6 5 f6398 3 1547 1844 = true := by decide +kernel
theorem part6400 : scan (.fork 48 deck) 1 6 5 f6400 3 1747 1846 = true := by decide +kernel
theorem part6402 : scan (.fork 48 deck) 1 6 5 f6402 3 1947 1848 = true := by decide +kernel
theorem part336 : scan (.fork 48 deck) 1 6 6 f336 2 147 183 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6385
  · apply takeCell
    · decide +kernel
    · exact part6386
  · apply takeCell
    · decide +kernel
    · exact part6387
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6391
  · apply takeCell
    · decide +kernel
    · exact part6392
  · apply takeCell
    · decide +kernel
    · exact part6393
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6397
  · apply takeCell
    · decide +kernel
    · exact part6398
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6400
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6402

theorem part6404 : scan (.fork 48 deck) 1 6 5 f6404 3 257 1841 = true := by decide +kernel
theorem part6406 : scan (.fork 48 deck) 1 6 5 f6406 3 457 1843 = true := by decide +kernel
theorem part6407 : scan (.fork 48 deck) 1 6 5 f6407 3 557 1844 = true := by decide +kernel
theorem part6413 : scan (.fork 48 deck) 1 6 5 f6413 3 1157 1850 = true := by decide +kernel
theorem part6414 : scan (.fork 48 deck) 1 6 5 f6414 3 1257 1851 = true := by decide +kernel
theorem part6415 : scan (.fork 48 deck) 1 6 5 f6415 3 1357 1852 = true := by decide +kernel
theorem part6416 : scan (.fork 48 deck) 1 6 5 f6416 3 1457 1853 = true := by decide +kernel
theorem part6417 : scan (.fork 48 deck) 1 6 5 f6417 3 1557 1854 = true := by decide +kernel
theorem part6418 : scan (.fork 48 deck) 1 6 5 f6418 3 1657 1855 = true := by decide +kernel
theorem part6419 : scan (.fork 48 deck) 1 6 5 f6419 3 1757 1856 = true := by decide +kernel
theorem part337 : scan (.fork 48 deck) 1 6 6 f337 2 157 184 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6406
  · apply takeCell
    · decide +kernel
    · exact part6407
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · decide +kernel

theorem part338 : scan (.fork 48 deck) 1 6 6 f338 2 167 185 = true := by decide +kernel
theorem part339 : scan (.fork 48 deck) 1 6 6 f339 2 177 186 = true := by decide +kernel
theorem part6461 : scan (.fork 48 deck) 1 6 5 f6461 3 287 1871 = true := by decide +kernel
theorem part6462 : scan (.fork 48 deck) 1 6 5 f6462 3 387 1872 = true := by decide +kernel
theorem part6465 : scan (.fork 48 deck) 1 6 5 f6465 3 687 1875 = true := by decide +kernel
theorem part6466 : scan (.fork 48 deck) 1 6 5 f6466 3 787 1876 = true := by decide +kernel
theorem part6469 : scan (.fork 48 deck) 1 6 5 f6469 3 1087 1879 = true := by decide +kernel
theorem part6470 : scan (.fork 48 deck) 1 6 5 f6470 3 1187 1880 = true := by decide +kernel
theorem part6474 : scan (.fork 48 deck) 1 6 5 f6474 3 1587 1884 = true := by decide +kernel
theorem part6478 : scan (.fork 48 deck) 1 6 5 f6478 3 1987 1888 = true := by decide +kernel
theorem part340 : scan (.fork 48 deck) 1 6 6 f340 2 187 187 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6461
  · apply takeCell
    · decide +kernel
    · exact part6462
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6465
  · apply takeCell
    · decide +kernel
    · exact part6466
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6469
  · apply takeCell
    · decide +kernel
    · exact part6470
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6474
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6478

theorem part17 : scan (.fork 48 deck) 1 6 7 f17 1 17 17 = true := by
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

theorem part342 : scan (.fork 48 deck) 1 6 6 f342 2 18 180 = true := by decide +kernel
theorem part343 : scan (.fork 48 deck) 1 6 6 f343 2 28 181 = true := by decide +kernel
theorem part344 : scan (.fork 48 deck) 1 6 6 f344 2 38 182 = true := by decide +kernel
theorem part6555 : scan (.fork 48 deck) 1 6 5 f6555 3 48 1830 = true := by decide +kernel
theorem part6560 : scan (.fork 48 deck) 1 6 5 f6560 3 548 1835 = true := by decide +kernel
theorem part6561 : scan (.fork 48 deck) 1 6 5 f6561 3 648 1836 = true := by decide +kernel
theorem part6562 : scan (.fork 48 deck) 1 6 5 f6562 3 748 1837 = true := by decide +kernel
theorem part6569 : scan (.fork 48 deck) 1 6 5 f6569 3 1448 1844 = true := by decide +kernel
theorem part6570 : scan (.fork 48 deck) 1 6 5 f6570 3 1548 1845 = true := by decide +kernel
theorem part6572 : scan (.fork 48 deck) 1 6 5 f6572 3 1748 1847 = true := by decide +kernel
theorem part345 : scan (.fork 48 deck) 1 6 6 f345 2 48 183 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6555
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6572
  · decide +kernel

theorem part346 : scan (.fork 48 deck) 1 6 6 f346 2 58 184 = true := by decide +kernel
theorem part347 : scan (.fork 48 deck) 1 6 6 f347 2 68 185 = true := by decide +kernel
theorem part6612 : scan (.fork 48 deck) 1 6 5 f6612 3 78 1860 = true := by decide +kernel
theorem part6614 : scan (.fork 48 deck) 1 6 5 f6614 3 278 1862 = true := by decide +kernel
theorem part6616 : scan (.fork 48 deck) 1 6 5 f6616 3 478 1864 = true := by decide +kernel
theorem part6618 : scan (.fork 48 deck) 1 6 5 f6618 3 678 1866 = true := by decide +kernel
theorem part6619 : scan (.fork 48 deck) 1 6 5 f6619 3 778 1867 = true := by decide +kernel
theorem part6620 : scan (.fork 48 deck) 1 6 5 f6620 3 878 1868 = true := by decide +kernel
theorem part6623 : scan (.fork 48 deck) 1 6 5 f6623 3 1178 1871 = true := by decide +kernel
theorem part6624 : scan (.fork 48 deck) 1 6 5 f6624 3 1278 1872 = true := by decide +kernel
theorem part6625 : scan (.fork 48 deck) 1 6 5 f6625 3 1378 1873 = true := by decide +kernel
theorem part6627 : scan (.fork 48 deck) 1 6 5 f6627 3 1578 1875 = true := by decide +kernel
theorem part6628 : scan (.fork 48 deck) 1 6 5 f6628 3 1678 1876 = true := by decide +kernel
theorem part6629 : scan (.fork 48 deck) 1 6 5 f6629 3 1778 1877 = true := by decide +kernel
theorem part348 : scan (.fork 48 deck) 1 6 6 f348 2 78 186 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6612
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6614
  · decide +kernel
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

theorem part349 : scan (.fork 48 deck) 1 6 6 f349 2 88 187 = true := by decide +kernel
theorem part350 : scan (.fork 48 deck) 1 6 6 f350 2 98 188 = true := by decide +kernel
theorem part6675 : scan (.fork 48 deck) 1 6 5 f6675 3 708 1896 = true := by decide +kernel
theorem part6678 : scan (.fork 48 deck) 1 6 5 f6678 3 1008 1899 = true := by decide +kernel
theorem part6681 : scan (.fork 48 deck) 1 6 5 f6681 3 1308 1902 = true := by decide +kernel
theorem part6682 : scan (.fork 48 deck) 1 6 5 f6682 3 1408 1903 = true := by decide +kernel
theorem part6683 : scan (.fork 48 deck) 1 6 5 f6683 3 1508 1904 = true := by decide +kernel
theorem part6684 : scan (.fork 48 deck) 1 6 5 f6684 3 1608 1905 = true := by decide +kernel
theorem part6685 : scan (.fork 48 deck) 1 6 5 f6685 3 1708 1906 = true := by decide +kernel
theorem part6686 : scan (.fork 48 deck) 1 6 5 f6686 3 1808 1907 = true := by decide +kernel
theorem part351 : scan (.fork 48 deck) 1 6 6 f351 2 108 189 = true := by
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6678
  · decide +kernel
  · decide +kernel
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

theorem part6688 : scan (.fork 48 deck) 1 6 5 f6688 3 118 1900 = true := by decide +kernel
theorem part6691 : scan (.fork 48 deck) 1 6 5 f6691 3 418 1903 = true := by decide +kernel
theorem part6692 : scan (.fork 48 deck) 1 6 5 f6692 3 518 1904 = true := by decide +kernel
theorem part6696 : scan (.fork 48 deck) 1 6 5 f6696 3 918 1908 = true := by decide +kernel
theorem part6698 : scan (.fork 48 deck) 1 6 5 f6698 3 1118 1910 = true := by decide +kernel
theorem part6699 : scan (.fork 48 deck) 1 6 5 f6699 3 1218 1911 = true := by decide +kernel
theorem part6700 : scan (.fork 48 deck) 1 6 5 f6700 3 1318 1912 = true := by decide +kernel
theorem part6702 : scan (.fork 48 deck) 1 6 5 f6702 3 1518 1914 = true := by decide +kernel
theorem part6705 : scan (.fork 48 deck) 1 6 5 f6705 3 1818 1917 = true := by decide +kernel
theorem part6706 : scan (.fork 48 deck) 1 6 5 f6706 3 1918 1918 = true := by decide +kernel
theorem part352 : scan (.fork 48 deck) 1 6 6 f352 2 118 190 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part6688
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6691
  · apply takeCell
    · decide +kernel
    · exact part6692
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6702
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6705
  · apply takeCell
    · decide +kernel
    · exact part6706

theorem part6710 : scan (.fork 48 deck) 1 6 5 f6710 3 428 1913 = true := by decide +kernel
theorem part6711 : scan (.fork 48 deck) 1 6 5 f6711 3 528 1914 = true := by decide +kernel
theorem part6712 : scan (.fork 48 deck) 1 6 5 f6712 3 628 1915 = true := by decide +kernel
theorem part6714 : scan (.fork 48 deck) 1 6 5 f6714 3 828 1917 = true := by decide +kernel
theorem part6715 : scan (.fork 48 deck) 1 6 5 f6715 3 928 1918 = true := by decide +kernel
theorem part6716 : scan (.fork 48 deck) 1 6 5 f6716 3 1028 1919 = true := by decide +kernel
theorem part6718 : scan (.fork 48 deck) 1 6 5 f6718 3 1228 1921 = true := by decide +kernel
theorem part6719 : scan (.fork 48 deck) 1 6 5 f6719 3 1328 1922 = true := by decide +kernel
theorem part6720 : scan (.fork 48 deck) 1 6 5 f6720 3 1428 1923 = true := by decide +kernel
theorem part6721 : scan (.fork 48 deck) 1 6 5 f6721 3 1528 1924 = true := by decide +kernel
theorem part6722 : scan (.fork 48 deck) 1 6 5 f6722 3 1628 1925 = true := by decide +kernel
theorem part353 : scan (.fork 48 deck) 1 6 6 f353 2 128 191 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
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
  · decide +kernel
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
  · decide +kernel
  · decide +kernel

theorem part6730 : scan (.fork 48 deck) 1 6 5 f6730 3 538 1924 = true := by decide +kernel
theorem part6732 : scan (.fork 48 deck) 1 6 5 f6732 3 738 1926 = true := by decide +kernel
theorem part6733 : scan (.fork 48 deck) 1 6 5 f6733 3 838 1927 = true := by decide +kernel
theorem part6734 : scan (.fork 48 deck) 1 6 5 f6734 3 938 1928 = true := by decide +kernel
theorem part6735 : scan (.fork 48 deck) 1 6 5 f6735 3 1038 1929 = true := by decide +kernel
theorem part6736 : scan (.fork 48 deck) 1 6 5 f6736 3 1138 1930 = true := by decide +kernel
theorem part6737 : scan (.fork 48 deck) 1 6 5 f6737 3 1238 1931 = true := by decide +kernel
theorem part6738 : scan (.fork 48 deck) 1 6 5 f6738 3 1338 1932 = true := by decide +kernel
theorem part6744 : scan (.fork 48 deck) 1 6 5 f6744 3 1938 1938 = true := by decide +kernel
theorem part354 : scan (.fork 48 deck) 1 6 6 f354 2 138 192 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6730
  · decide +kernel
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6744

theorem part6746 : scan (.fork 48 deck) 1 6 5 f6746 3 248 1931 = true := by decide +kernel
theorem part6749 : scan (.fork 48 deck) 1 6 5 f6749 3 548 1934 = true := by decide +kernel
theorem part6750 : scan (.fork 48 deck) 1 6 5 f6750 3 648 1935 = true := by decide +kernel
theorem part6754 : scan (.fork 48 deck) 1 6 5 f6754 3 1048 1939 = true := by decide +kernel
theorem part355 : scan (.fork 48 deck) 1 6 6 f355 2 148 193 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6746
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6749
  · apply takeCell
    · decide +kernel
    · exact part6750
  · decide +kernel
  · decide +kernel
  · decide +kernel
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

theorem part6764 : scan (.fork 48 deck) 1 6 5 f6764 3 158 1940 = true := by decide +kernel
theorem part6765 : scan (.fork 48 deck) 1 6 5 f6765 3 258 1941 = true := by decide +kernel
theorem part6766 : scan (.fork 48 deck) 1 6 5 f6766 3 358 1942 = true := by decide +kernel
theorem part6767 : scan (.fork 48 deck) 1 6 5 f6767 3 458 1943 = true := by decide +kernel
theorem part6768 : scan (.fork 48 deck) 1 6 5 f6768 3 558 1944 = true := by decide +kernel
theorem part6769 : scan (.fork 48 deck) 1 6 5 f6769 3 658 1945 = true := by decide +kernel
theorem part6770 : scan (.fork 48 deck) 1 6 5 f6770 3 758 1946 = true := by decide +kernel
theorem part6778 : scan (.fork 48 deck) 1 6 5 f6778 3 1558 1954 = true := by decide +kernel
theorem part6779 : scan (.fork 48 deck) 1 6 5 f6779 3 1658 1955 = true := by decide +kernel
theorem part6780 : scan (.fork 48 deck) 1 6 5 f6780 3 1758 1956 = true := by decide +kernel
theorem part6781 : scan (.fork 48 deck) 1 6 5 f6781 3 1858 1957 = true := by decide +kernel
theorem part6782 : scan (.fork 48 deck) 1 6 5 f6782 3 1958 1958 = true := by decide +kernel
theorem part356 : scan (.fork 48 deck) 1 6 6 f356 2 158 194 = true := by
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

theorem part357 : scan (.fork 48 deck) 1 6 6 f357 2 168 195 = true := by decide +kernel
theorem part358 : scan (.fork 48 deck) 1 6 6 f358 2 178 196 = true := by decide +kernel
theorem part359 : scan (.fork 48 deck) 1 6 6 f359 2 188 197 = true := by decide +kernel
theorem part6840 : scan (.fork 48 deck) 1 6 5 f6840 3 198 1980 = true := by decide +kernel
theorem part6841 : scan (.fork 48 deck) 1 6 5 f6841 3 298 1981 = true := by decide +kernel
theorem part6842 : scan (.fork 48 deck) 1 6 5 f6842 3 398 1982 = true := by decide +kernel
theorem part6843 : scan (.fork 48 deck) 1 6 5 f6843 3 498 1983 = true := by decide +kernel
theorem part6844 : scan (.fork 48 deck) 1 6 5 f6844 3 598 1984 = true := by decide +kernel
theorem part6846 : scan (.fork 48 deck) 1 6 5 f6846 3 798 1986 = true := by decide +kernel
theorem part6848 : scan (.fork 48 deck) 1 6 5 f6848 3 998 1988 = true := by decide +kernel
theorem part6849 : scan (.fork 48 deck) 1 6 5 f6849 3 1098 1989 = true := by decide +kernel
theorem part6850 : scan (.fork 48 deck) 1 6 5 f6850 3 1198 1990 = true := by decide +kernel
theorem part6851 : scan (.fork 48 deck) 1 6 5 f6851 3 1298 1991 = true := by decide +kernel
theorem part6852 : scan (.fork 48 deck) 1 6 5 f6852 3 1398 1992 = true := by decide +kernel
theorem part6853 : scan (.fork 48 deck) 1 6 5 f6853 3 1498 1993 = true := by decide +kernel
theorem part6854 : scan (.fork 48 deck) 1 6 5 f6854 3 1598 1994 = true := by decide +kernel
theorem part6855 : scan (.fork 48 deck) 1 6 5 f6855 3 1698 1995 = true := by decide +kernel
theorem part6856 : scan (.fork 48 deck) 1 6 5 f6856 3 1798 1996 = true := by decide +kernel
theorem part6857 : scan (.fork 48 deck) 1 6 5 f6857 3 1898 1997 = true := by decide +kernel
theorem part6858 : scan (.fork 48 deck) 1 6 5 f6858 3 1998 1998 = true := by decide +kernel
theorem part360 : scan (.fork 48 deck) 1 6 6 f360 2 198 198 = true := by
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part6846
  · decide +kernel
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

theorem part18 : scan (.fork 48 deck) 1 6 7 f18 1 18 18 = true := by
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


theorem checked : Valid 1 6 7 48 deck := by
  apply all18
  · apply takeCell
    · decide +kernel
    · exact part1
  · apply takeCell
    · decide +kernel
    · exact part2
  · apply takeCell
    · decide +kernel
    · exact part3
  · apply takeCell
    · decide +kernel
    · exact part4
  · apply takeCell
    · decide +kernel
    · exact part5
  · apply takeCell
    · decide +kernel
    · exact part6
  · apply takeCell
    · decide +kernel
    · exact part7
  · apply takeCell
    · decide +kernel
    · exact part8
  · apply takeCell
    · decide +kernel
    · exact part9
  · apply takeCell
    · decide +kernel
    · exact part10
  · apply takeCell
    · decide +kernel
    · exact part11
  · apply takeCell
    · decide +kernel
    · exact part12
  · apply takeCell
    · decide +kernel
    · exact part13
  · apply takeCell
    · decide +kernel
    · exact part14
  · apply takeCell
    · decide +kernel
    · exact part15
  · apply takeCell
    · decide +kernel
    · exact part16
  · apply takeCell
    · decide +kernel
    · exact part17
  · apply takeCell
    · decide +kernel
    · exact part18

#print axioms FourPhase.Prefix.Numeric.CardsSix.checked
end FourPhase.Prefix.Numeric.CardsSix
