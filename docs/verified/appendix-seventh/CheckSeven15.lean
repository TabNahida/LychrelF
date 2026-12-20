import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part102999 : scan (.fork 59 deck) 1 7 5 f102999 4 615 15060 = true := by decide +kernel
theorem part103000 : scan (.fork 59 deck) 1 7 5 f103000 4 1615 15061 = true := by decide +kernel
theorem part103001 : scan (.fork 59 deck) 1 7 5 f103001 4 2615 15062 = true := by decide +kernel
theorem part103002 : scan (.fork 59 deck) 1 7 5 f103002 4 3615 15063 = true := by decide +kernel
theorem part103007 : scan (.fork 59 deck) 1 7 5 f103007 4 8615 15068 = true := by decide +kernel
theorem part103008 : scan (.fork 59 deck) 1 7 5 f103008 4 9615 15069 = true := by decide +kernel
theorem part103010 : scan (.fork 59 deck) 1 7 5 f103010 4 11615 15071 = true := by decide +kernel
theorem part103016 : scan (.fork 59 deck) 1 7 5 f103016 4 17615 15077 = true := by decide +kernel
theorem part5421 : scan (.fork 59 deck) 1 7 6 f5421 3 615 1506 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part102999
  · apply takeCell
    · decide +kernel
    · exact part103000
  · apply takeCell
    · decide +kernel
    · exact part103001
  · apply takeCell
    · decide +kernel
    · exact part103002
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103007
  · apply takeCell
    · decide +kernel
    · exact part103008
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103010
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103016
  · decide +kernel

theorem part103018 : scan (.fork 59 deck) 1 7 5 f103018 4 715 15070 = true := by decide +kernel
theorem part103024 : scan (.fork 59 deck) 1 7 5 f103024 4 6715 15076 = true := by decide +kernel
theorem part103025 : scan (.fork 59 deck) 1 7 5 f103025 4 7715 15077 = true := by decide +kernel
theorem part103026 : scan (.fork 59 deck) 1 7 5 f103026 4 8715 15078 = true := by decide +kernel
theorem part103027 : scan (.fork 59 deck) 1 7 5 f103027 4 9715 15079 = true := by decide +kernel
theorem part103030 : scan (.fork 59 deck) 1 7 5 f103030 4 12715 15082 = true := by decide +kernel
theorem part103031 : scan (.fork 59 deck) 1 7 5 f103031 4 13715 15083 = true := by decide +kernel
theorem part103034 : scan (.fork 59 deck) 1 7 5 f103034 4 16715 15086 = true := by decide +kernel
theorem part103035 : scan (.fork 59 deck) 1 7 5 f103035 4 17715 15087 = true := by decide +kernel
theorem part5422 : scan (.fork 59 deck) 1 7 6 f5422 3 715 1507 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part103018
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103024
  · apply takeCell
    · decide +kernel
    · exact part103025
  · apply takeCell
    · decide +kernel
    · exact part103026
  · apply takeCell
    · decide +kernel
    · exact part103027
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103030
  · apply takeCell
    · decide +kernel
    · exact part103031
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103034
  · apply takeCell
    · decide +kernel
    · exact part103035
  · decide +kernel

theorem part5423 : scan (.fork 59 deck) 1 7 6 f5423 3 815 1508 = true := by decide +kernel
theorem part5424 : scan (.fork 59 deck) 1 7 6 f5424 3 915 1509 = true := by decide +kernel
theorem part5425 : scan (.fork 59 deck) 1 7 6 f5425 3 1015 1510 = true := by decide +kernel
theorem part103098 : scan (.fork 59 deck) 1 7 5 f103098 4 5115 15114 = true := by decide +kernel
theorem part103102 : scan (.fork 59 deck) 1 7 5 f103102 4 9115 15118 = true := by decide +kernel
theorem part103110 : scan (.fork 59 deck) 1 7 5 f103110 4 17115 15126 = true := by decide +kernel
theorem part103111 : scan (.fork 59 deck) 1 7 5 f103111 4 18115 15127 = true := by decide +kernel
theorem part5426 : scan (.fork 59 deck) 1 7 6 f5426 3 1115 1511 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103098
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103102
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103110
  · apply takeCell
    · decide +kernel
    · exact part103111
  · decide +kernel

theorem part103113 : scan (.fork 59 deck) 1 7 5 f103113 4 1215 15120 = true := by decide +kernel
theorem part103114 : scan (.fork 59 deck) 1 7 5 f103114 4 2215 15121 = true := by decide +kernel
theorem part103115 : scan (.fork 59 deck) 1 7 5 f103115 4 3215 15122 = true := by decide +kernel
theorem part103116 : scan (.fork 59 deck) 1 7 5 f103116 4 4215 15123 = true := by decide +kernel
theorem part103117 : scan (.fork 59 deck) 1 7 5 f103117 4 5215 15124 = true := by decide +kernel
theorem part103122 : scan (.fork 59 deck) 1 7 5 f103122 4 10215 15129 = true := by decide +kernel
theorem part5427 : scan (.fork 59 deck) 1 7 6 f5427 3 1215 1512 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part103113
  · apply takeCell
    · decide +kernel
    · exact part103114
  · apply takeCell
    · decide +kernel
    · exact part103115
  · apply takeCell
    · decide +kernel
    · exact part103116
  · apply takeCell
    · decide +kernel
    · exact part103117
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103122
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5428 : scan (.fork 59 deck) 1 7 6 f5428 3 1315 1513 = true := by decide +kernel
theorem part5429 : scan (.fork 59 deck) 1 7 6 f5429 3 1415 1514 = true := by decide +kernel
theorem part5430 : scan (.fork 59 deck) 1 7 6 f5430 3 1515 1515 = true := by decide +kernel
theorem part5431 : scan (.fork 59 deck) 1 7 6 f5431 3 1615 1516 = true := by decide +kernel
theorem part285 : scan (.fork 59 deck) 1 7 7 f285 2 15 150 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part5423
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
  · apply takeCell
    · decide +kernel
    · exact part5431
  · decide +kernel
  · decide +kernel

theorem part5436 : scan (.fork 59 deck) 1 7 6 f5436 3 225 1512 = true := by decide +kernel
theorem part5437 : scan (.fork 59 deck) 1 7 6 f5437 3 325 1513 = true := by decide +kernel
theorem part5438 : scan (.fork 59 deck) 1 7 6 f5438 3 425 1514 = true := by decide +kernel
theorem part5440 : scan (.fork 59 deck) 1 7 6 f5440 3 625 1516 = true := by decide +kernel
theorem part286 : scan (.fork 59 deck) 1 7 7 f286 2 25 151 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5436
  · apply takeCell
    · decide +kernel
    · exact part5437
  · apply takeCell
    · decide +kernel
    · exact part5438
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5440
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5462 : scan (.fork 59 deck) 1 7 6 f5462 3 935 1529 = true := by decide +kernel
theorem part5463 : scan (.fork 59 deck) 1 7 6 f5463 3 1035 1530 = true := by decide +kernel
theorem part5464 : scan (.fork 59 deck) 1 7 6 f5464 3 1135 1531 = true := by decide +kernel
theorem part5471 : scan (.fork 59 deck) 1 7 6 f5471 3 1835 1538 = true := by decide +kernel
theorem part287 : scan (.fork 59 deck) 1 7 7 f287 2 35 152 = true := by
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
    · exact part5462
  · apply takeCell
    · decide +kernel
    · exact part5463
  · apply takeCell
    · decide +kernel
    · exact part5464
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5471

theorem part103970 : scan (.fork 59 deck) 1 7 5 f103970 4 2045 15302 = true := by decide +kernel
theorem part103972 : scan (.fork 59 deck) 1 7 5 f103972 4 4045 15304 = true := by decide +kernel
theorem part103978 : scan (.fork 59 deck) 1 7 5 f103978 4 10045 15310 = true := by decide +kernel
theorem part103979 : scan (.fork 59 deck) 1 7 5 f103979 4 11045 15311 = true := by decide +kernel
theorem part5472 : scan (.fork 59 deck) 1 7 6 f5472 3 45 1530 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103970
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103972
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part103978
  · apply takeCell
    · decide +kernel
    · exact part103979
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5473 : scan (.fork 59 deck) 1 7 6 f5473 3 145 1531 = true := by decide +kernel
theorem part104008 : scan (.fork 59 deck) 1 7 5 f104008 4 2245 15322 = true := by decide +kernel
theorem part104012 : scan (.fork 59 deck) 1 7 5 f104012 4 6245 15326 = true := by decide +kernel
theorem part104014 : scan (.fork 59 deck) 1 7 5 f104014 4 8245 15328 = true := by decide +kernel
theorem part104016 : scan (.fork 59 deck) 1 7 5 f104016 4 10245 15330 = true := by decide +kernel
theorem part104018 : scan (.fork 59 deck) 1 7 5 f104018 4 12245 15332 = true := by decide +kernel
theorem part104019 : scan (.fork 59 deck) 1 7 5 f104019 4 13245 15333 = true := by decide +kernel
theorem part5474 : scan (.fork 59 deck) 1 7 6 f5474 3 245 1532 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104008
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104012
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104014
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104016
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104018
  · apply takeCell
    · decide +kernel
    · exact part104019
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part104034 : scan (.fork 59 deck) 1 7 5 f104034 4 9345 15339 = true := by decide +kernel
theorem part104039 : scan (.fork 59 deck) 1 7 5 f104039 4 14345 15344 = true := by decide +kernel
theorem part104040 : scan (.fork 59 deck) 1 7 5 f104040 4 15345 15345 = true := by decide +kernel
theorem part104042 : scan (.fork 59 deck) 1 7 5 f104042 4 17345 15347 = true := by decide +kernel
theorem part104043 : scan (.fork 59 deck) 1 7 5 f104043 4 18345 15348 = true := by decide +kernel
theorem part5475 : scan (.fork 59 deck) 1 7 6 f5475 3 345 1533 = true := by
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
    · exact part104034
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104039
  · apply takeCell
    · decide +kernel
    · exact part104040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104042
  · apply takeCell
    · decide +kernel
    · exact part104043

theorem part104044 : scan (.fork 59 deck) 1 7 5 f104044 4 445 15340 = true := by decide +kernel
theorem part104045 : scan (.fork 59 deck) 1 7 5 f104045 4 1445 15341 = true := by decide +kernel
theorem part104046 : scan (.fork 59 deck) 1 7 5 f104046 4 2445 15342 = true := by decide +kernel
theorem part104047 : scan (.fork 59 deck) 1 7 5 f104047 4 3445 15343 = true := by decide +kernel
theorem part104048 : scan (.fork 59 deck) 1 7 5 f104048 4 4445 15344 = true := by decide +kernel
theorem part104049 : scan (.fork 59 deck) 1 7 5 f104049 4 5445 15345 = true := by decide +kernel
theorem part104050 : scan (.fork 59 deck) 1 7 5 f104050 4 6445 15346 = true := by decide +kernel
theorem part104054 : scan (.fork 59 deck) 1 7 5 f104054 4 10445 15350 = true := by decide +kernel
theorem part104055 : scan (.fork 59 deck) 1 7 5 f104055 4 11445 15351 = true := by decide +kernel
theorem part104056 : scan (.fork 59 deck) 1 7 5 f104056 4 12445 15352 = true := by decide +kernel
theorem part104057 : scan (.fork 59 deck) 1 7 5 f104057 4 13445 15353 = true := by decide +kernel
theorem part104058 : scan (.fork 59 deck) 1 7 5 f104058 4 14445 15354 = true := by decide +kernel
theorem part5476 : scan (.fork 59 deck) 1 7 6 f5476 3 445 1534 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part104044
  · apply takeCell
    · decide +kernel
    · exact part104045
  · apply takeCell
    · decide +kernel
    · exact part104046
  · apply takeCell
    · decide +kernel
    · exact part104047
  · apply takeCell
    · decide +kernel
    · exact part104048
  · apply takeCell
    · decide +kernel
    · exact part104049
  · apply takeCell
    · decide +kernel
    · exact part104050
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104054
  · apply takeCell
    · decide +kernel
    · exact part104055
  · apply takeCell
    · decide +kernel
    · exact part104056
  · apply takeCell
    · decide +kernel
    · exact part104057
  · apply takeCell
    · decide +kernel
    · exact part104058
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5477 : scan (.fork 59 deck) 1 7 6 f5477 3 545 1535 = true := by decide +kernel
theorem part104082 : scan (.fork 59 deck) 1 7 5 f104082 4 645 15360 = true := by decide +kernel
theorem part104083 : scan (.fork 59 deck) 1 7 5 f104083 4 1645 15361 = true := by decide +kernel
theorem part104084 : scan (.fork 59 deck) 1 7 5 f104084 4 2645 15362 = true := by decide +kernel
theorem part104085 : scan (.fork 59 deck) 1 7 5 f104085 4 3645 15363 = true := by decide +kernel
theorem part104090 : scan (.fork 59 deck) 1 7 5 f104090 4 8645 15368 = true := by decide +kernel
theorem part104091 : scan (.fork 59 deck) 1 7 5 f104091 4 9645 15369 = true := by decide +kernel
theorem part104092 : scan (.fork 59 deck) 1 7 5 f104092 4 10645 15370 = true := by decide +kernel
theorem part104094 : scan (.fork 59 deck) 1 7 5 f104094 4 12645 15372 = true := by decide +kernel
theorem part104096 : scan (.fork 59 deck) 1 7 5 f104096 4 14645 15374 = true := by decide +kernel
theorem part5478 : scan (.fork 59 deck) 1 7 6 f5478 3 645 1536 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part104082
  · apply takeCell
    · decide +kernel
    · exact part104083
  · apply takeCell
    · decide +kernel
    · exact part104084
  · apply takeCell
    · decide +kernel
    · exact part104085
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104090
  · apply takeCell
    · decide +kernel
    · exact part104091
  · apply takeCell
    · decide +kernel
    · exact part104092
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104094
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104096
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part288 : scan (.fork 59 deck) 1 7 7 f288 2 45 153 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5472
  · apply takeCell
    · decide +kernel
    · exact part5473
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

theorem part5500 : scan (.fork 59 deck) 1 7 6 f5500 3 955 1549 = true := by decide +kernel
theorem part5502 : scan (.fork 59 deck) 1 7 6 f5502 3 1155 1551 = true := by decide +kernel
theorem part5503 : scan (.fork 59 deck) 1 7 6 f5503 3 1255 1552 = true := by decide +kernel
theorem part5504 : scan (.fork 59 deck) 1 7 6 f5504 3 1355 1553 = true := by decide +kernel
theorem part5505 : scan (.fork 59 deck) 1 7 6 f5505 3 1455 1554 = true := by decide +kernel
theorem part5506 : scan (.fork 59 deck) 1 7 6 f5506 3 1555 1555 = true := by decide +kernel
theorem part5507 : scan (.fork 59 deck) 1 7 6 f5507 3 1655 1556 = true := by decide +kernel
theorem part5508 : scan (.fork 59 deck) 1 7 6 f5508 3 1755 1557 = true := by decide +kernel
theorem part5509 : scan (.fork 59 deck) 1 7 6 f5509 3 1855 1558 = true := by decide +kernel
theorem part289 : scan (.fork 59 deck) 1 7 7 f289 2 55 154 = true := by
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
    · exact part5500
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5502
  · apply takeCell
    · decide +kernel
    · exact part5503
  · apply takeCell
    · decide +kernel
    · exact part5504
  · apply takeCell
    · decide +kernel
    · exact part5505
  · apply takeCell
    · decide +kernel
    · exact part5506
  · apply takeCell
    · decide +kernel
    · exact part5507
  · apply takeCell
    · decide +kernel
    · exact part5508
  · apply takeCell
    · decide +kernel
    · exact part5509

theorem part5511 : scan (.fork 59 deck) 1 7 6 f5511 3 165 1551 = true := by decide +kernel
theorem part5512 : scan (.fork 59 deck) 1 7 6 f5512 3 265 1552 = true := by decide +kernel
theorem part5514 : scan (.fork 59 deck) 1 7 6 f5514 3 465 1554 = true := by decide +kernel
theorem part5516 : scan (.fork 59 deck) 1 7 6 f5516 3 665 1556 = true := by decide +kernel
theorem part5517 : scan (.fork 59 deck) 1 7 6 f5517 3 765 1557 = true := by decide +kernel
theorem part5519 : scan (.fork 59 deck) 1 7 6 f5519 3 965 1559 = true := by decide +kernel
theorem part104881 : scan (.fork 59 deck) 1 7 5 f104881 4 2065 15601 = true := by decide +kernel
theorem part104885 : scan (.fork 59 deck) 1 7 5 f104885 4 6065 15605 = true := by decide +kernel
theorem part104892 : scan (.fork 59 deck) 1 7 5 f104892 4 13065 15612 = true := by decide +kernel
theorem part104894 : scan (.fork 59 deck) 1 7 5 f104894 4 15065 15614 = true := by decide +kernel
theorem part104898 : scan (.fork 59 deck) 1 7 5 f104898 4 19065 15618 = true := by decide +kernel
theorem part5520 : scan (.fork 59 deck) 1 7 6 f5520 3 1065 1560 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104881
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104885
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104892
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104894
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part104898

theorem part290 : scan (.fork 59 deck) 1 7 7 f290 2 65 155 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5511
  · apply takeCell
    · decide +kernel
    · exact part5512
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5514
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5516
  · apply takeCell
    · decide +kernel
    · exact part5517
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5519
  · apply takeCell
    · decide +kernel
    · exact part5520
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5538 : scan (.fork 59 deck) 1 7 6 f5538 3 975 1569 = true := by decide +kernel
theorem part5541 : scan (.fork 59 deck) 1 7 6 f5541 3 1275 1572 = true := by decide +kernel
theorem part5542 : scan (.fork 59 deck) 1 7 6 f5542 3 1375 1573 = true := by decide +kernel
theorem part105338 : scan (.fork 59 deck) 1 7 5 f105338 4 3575 15752 = true := by decide +kernel
theorem part105340 : scan (.fork 59 deck) 1 7 5 f105340 4 5575 15754 = true := by decide +kernel
theorem part105347 : scan (.fork 59 deck) 1 7 5 f105347 4 12575 15761 = true := by decide +kernel
theorem part105348 : scan (.fork 59 deck) 1 7 5 f105348 4 13575 15762 = true := by decide +kernel
theorem part5544 : scan (.fork 59 deck) 1 7 6 f5544 3 1575 1575 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105338
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105340
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105347
  · apply takeCell
    · decide +kernel
    · exact part105348
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5545 : scan (.fork 59 deck) 1 7 6 f5545 3 1675 1576 = true := by decide +kernel
theorem part5546 : scan (.fork 59 deck) 1 7 6 f5546 3 1775 1577 = true := by decide +kernel
theorem part5547 : scan (.fork 59 deck) 1 7 6 f5547 3 1875 1578 = true := by decide +kernel
theorem part291 : scan (.fork 59 deck) 1 7 7 f291 2 75 156 = true := by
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
    · exact part5538
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5541
  · apply takeCell
    · decide +kernel
    · exact part5542
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part5544
  · apply takeCell
    · decide +kernel
    · exact part5545
  · apply takeCell
    · decide +kernel
    · exact part5546
  · apply takeCell
    · decide +kernel
    · exact part5547

theorem part5548 : scan (.fork 59 deck) 1 7 6 f5548 3 85 1570 = true := by decide +kernel
theorem part5549 : scan (.fork 59 deck) 1 7 6 f5549 3 185 1571 = true := by decide +kernel
theorem part105450 : scan (.fork 59 deck) 1 7 5 f105450 4 285 15720 = true := by decide +kernel
theorem part105453 : scan (.fork 59 deck) 1 7 5 f105453 4 3285 15723 = true := by decide +kernel
theorem part105454 : scan (.fork 59 deck) 1 7 5 f105454 4 4285 15724 = true := by decide +kernel
theorem part105456 : scan (.fork 59 deck) 1 7 5 f105456 4 6285 15726 = true := by decide +kernel
theorem part105457 : scan (.fork 59 deck) 1 7 5 f105457 4 7285 15727 = true := by decide +kernel
theorem part105458 : scan (.fork 59 deck) 1 7 5 f105458 4 8285 15728 = true := by decide +kernel
theorem part105459 : scan (.fork 59 deck) 1 7 5 f105459 4 9285 15729 = true := by decide +kernel
theorem part5550 : scan (.fork 59 deck) 1 7 6 f5550 3 285 1572 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part105450
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105453
  · apply takeCell
    · decide +kernel
    · exact part105454
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105456
  · apply takeCell
    · decide +kernel
    · exact part105457
  · apply takeCell
    · decide +kernel
    · exact part105458
  · apply takeCell
    · decide +kernel
    · exact part105459
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5551 : scan (.fork 59 deck) 1 7 6 f5551 3 385 1573 = true := by decide +kernel
theorem part5552 : scan (.fork 59 deck) 1 7 6 f5552 3 485 1574 = true := by decide +kernel
theorem part105516 : scan (.fork 59 deck) 1 7 5 f105516 4 9585 15759 = true := by decide +kernel
theorem part105522 : scan (.fork 59 deck) 1 7 5 f105522 4 15585 15765 = true := by decide +kernel
theorem part105524 : scan (.fork 59 deck) 1 7 5 f105524 4 17585 15767 = true := by decide +kernel
theorem part5553 : scan (.fork 59 deck) 1 7 6 f5553 3 585 1575 = true := by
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
    · exact part105516
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105524
  · decide +kernel

theorem part5554 : scan (.fork 59 deck) 1 7 6 f5554 3 685 1576 = true := by decide +kernel
theorem part5556 : scan (.fork 59 deck) 1 7 6 f5556 3 885 1578 = true := by decide +kernel
theorem part5557 : scan (.fork 59 deck) 1 7 6 f5557 3 985 1579 = true := by decide +kernel
theorem part5558 : scan (.fork 59 deck) 1 7 6 f5558 3 1085 1580 = true := by decide +kernel
theorem part292 : scan (.fork 59 deck) 1 7 7 f292 2 85 157 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5548
  · apply takeCell
    · decide +kernel
    · exact part5549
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
  · apply takeCell
    · decide +kernel
    · exact part5554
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

theorem part105948 : scan (.fork 59 deck) 1 7 5 f105948 4 4995 15894 = true := by decide +kernel
theorem part105949 : scan (.fork 59 deck) 1 7 5 f105949 4 5995 15895 = true := by decide +kernel
theorem part105950 : scan (.fork 59 deck) 1 7 5 f105950 4 6995 15896 = true := by decide +kernel
theorem part105952 : scan (.fork 59 deck) 1 7 5 f105952 4 8995 15898 = true := by decide +kernel
theorem part105953 : scan (.fork 59 deck) 1 7 5 f105953 4 9995 15899 = true := by decide +kernel
theorem part105954 : scan (.fork 59 deck) 1 7 5 f105954 4 10995 15900 = true := by decide +kernel
theorem part105955 : scan (.fork 59 deck) 1 7 5 f105955 4 11995 15901 = true := by decide +kernel
theorem part105956 : scan (.fork 59 deck) 1 7 5 f105956 4 12995 15902 = true := by decide +kernel
theorem part105957 : scan (.fork 59 deck) 1 7 5 f105957 4 13995 15903 = true := by decide +kernel
theorem part2013202 : scan (.fork 59 deck) 1 7 4 f2013202 5 14995 159040 = true := by decide +kernel
theorem part2013203 : scan (.fork 59 deck) 1 7 4 f2013203 5 24995 159041 = true := by decide +kernel
theorem part2013205 : scan (.fork 59 deck) 1 7 4 f2013205 5 44995 159043 = true := by decide +kernel
theorem part2013207 : scan (.fork 59 deck) 1 7 4 f2013207 5 64995 159045 = true := by decide +kernel
theorem part2013211 : scan (.fork 59 deck) 1 7 4 f2013211 5 104995 159049 = true := by decide +kernel
theorem part105958 : scan (.fork 59 deck) 1 7 5 f105958 4 14995 15904 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2013202
  · apply takeCell
    · decide +kernel
    · exact part2013203
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2013205
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2013207
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2013211
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part105961 : scan (.fork 59 deck) 1 7 5 f105961 4 17995 15907 = true := by decide +kernel
theorem part105962 : scan (.fork 59 deck) 1 7 5 f105962 4 18995 15908 = true := by decide +kernel
theorem part5576 : scan (.fork 59 deck) 1 7 6 f5576 3 995 1589 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105948
  · apply takeCell
    · decide +kernel
    · exact part105949
  · apply takeCell
    · decide +kernel
    · exact part105950
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105952
  · apply takeCell
    · decide +kernel
    · exact part105953
  · apply takeCell
    · decide +kernel
    · exact part105954
  · apply takeCell
    · decide +kernel
    · exact part105955
  · apply takeCell
    · decide +kernel
    · exact part105956
  · apply takeCell
    · decide +kernel
    · exact part105957
  · apply takeCell
    · decide +kernel
    · exact part105958
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part105961
  · apply takeCell
    · decide +kernel
    · exact part105962

theorem part5581 : scan (.fork 59 deck) 1 7 6 f5581 3 1495 1594 = true := by decide +kernel
theorem part2015102 : scan (.fork 59 deck) 1 7 4 f2015102 5 1595 159500 = true := by decide +kernel
theorem part2015104 : scan (.fork 59 deck) 1 7 4 f2015104 5 21595 159502 = true := by decide +kernel
theorem part2015106 : scan (.fork 59 deck) 1 7 4 f2015106 5 41595 159504 = true := by decide +kernel
theorem part2015112 : scan (.fork 59 deck) 1 7 4 f2015112 5 101595 159510 = true := by decide +kernel
theorem part2015117 : scan (.fork 59 deck) 1 7 4 f2015117 5 151595 159515 = true := by decide +kernel
theorem part2015118 : scan (.fork 59 deck) 1 7 4 f2015118 5 161595 159516 = true := by decide +kernel
theorem part2015119 : scan (.fork 59 deck) 1 7 4 f2015119 5 171595 159517 = true := by decide +kernel
theorem part106058 : scan (.fork 59 deck) 1 7 5 f106058 4 1595 15950 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2015102
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015104
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015106
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015112
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015117
  · apply takeCell
    · decide +kernel
    · exact part2015118
  · apply takeCell
    · decide +kernel
    · exact part2015119
  · decide +kernel

theorem part106059 : scan (.fork 59 deck) 1 7 5 f106059 4 2595 15951 = true := by decide +kernel
theorem part106060 : scan (.fork 59 deck) 1 7 5 f106060 4 3595 15952 = true := by decide +kernel
theorem part106061 : scan (.fork 59 deck) 1 7 5 f106061 4 4595 15953 = true := by decide +kernel
theorem part106062 : scan (.fork 59 deck) 1 7 5 f106062 4 5595 15954 = true := by decide +kernel
theorem part106063 : scan (.fork 59 deck) 1 7 5 f106063 4 6595 15955 = true := by decide +kernel
theorem part106064 : scan (.fork 59 deck) 1 7 5 f106064 4 7595 15956 = true := by decide +kernel
theorem part106065 : scan (.fork 59 deck) 1 7 5 f106065 4 8595 15957 = true := by decide +kernel
theorem part106066 : scan (.fork 59 deck) 1 7 5 f106066 4 9595 15958 = true := by decide +kernel
theorem part106067 : scan (.fork 59 deck) 1 7 5 f106067 4 10595 15959 = true := by decide +kernel
theorem part106068 : scan (.fork 59 deck) 1 7 5 f106068 4 11595 15960 = true := by decide +kernel
theorem part106069 : scan (.fork 59 deck) 1 7 5 f106069 4 12595 15961 = true := by decide +kernel
theorem part106070 : scan (.fork 59 deck) 1 7 5 f106070 4 13595 15962 = true := by decide +kernel
theorem part106071 : scan (.fork 59 deck) 1 7 5 f106071 4 14595 15963 = true := by decide +kernel
theorem part106073 : scan (.fork 59 deck) 1 7 5 f106073 4 16595 15965 = true := by decide +kernel
theorem part106074 : scan (.fork 59 deck) 1 7 5 f106074 4 17595 15966 = true := by decide +kernel
theorem part2015427 : scan (.fork 59 deck) 1 7 4 f2015427 5 38595 159672 = true := by decide +kernel
theorem part2015428 : scan (.fork 59 deck) 1 7 4 f2015428 5 48595 159673 = true := by decide +kernel
theorem part2015429 : scan (.fork 59 deck) 1 7 4 f2015429 5 58595 159674 = true := by decide +kernel
theorem part2015430 : scan (.fork 59 deck) 1 7 4 f2015430 5 68595 159675 = true := by decide +kernel
theorem part2015432 : scan (.fork 59 deck) 1 7 4 f2015432 5 88595 159677 = true := by decide +kernel
theorem part2015436 : scan (.fork 59 deck) 1 7 4 f2015436 5 128595 159681 = true := by decide +kernel
theorem part2015438 : scan (.fork 59 deck) 1 7 4 f2015438 5 148595 159683 = true := by decide +kernel
theorem part2015440 : scan (.fork 59 deck) 1 7 4 f2015440 5 168595 159685 = true := by decide +kernel
theorem part106075 : scan (.fork 59 deck) 1 7 5 f106075 4 18595 15967 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015427
  · apply takeCell
    · decide +kernel
    · exact part2015428
  · apply takeCell
    · decide +kernel
    · exact part2015429
  · apply takeCell
    · decide +kernel
    · exact part2015430
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015432
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015436
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015438
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2015440
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5582 : scan (.fork 59 deck) 1 7 6 f5582 3 1595 1595 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106058
  · apply takeCell
    · decide +kernel
    · exact part106059
  · apply takeCell
    · decide +kernel
    · exact part106060
  · apply takeCell
    · decide +kernel
    · exact part106061
  · apply takeCell
    · decide +kernel
    · exact part106062
  · apply takeCell
    · decide +kernel
    · exact part106063
  · apply takeCell
    · decide +kernel
    · exact part106064
  · apply takeCell
    · decide +kernel
    · exact part106065
  · apply takeCell
    · decide +kernel
    · exact part106066
  · apply takeCell
    · decide +kernel
    · exact part106067
  · apply takeCell
    · decide +kernel
    · exact part106068
  · apply takeCell
    · decide +kernel
    · exact part106069
  · apply takeCell
    · decide +kernel
    · exact part106070
  · apply takeCell
    · decide +kernel
    · exact part106071
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106073
  · apply takeCell
    · decide +kernel
    · exact part106074
  · apply takeCell
    · decide +kernel
    · exact part106075
  · decide +kernel

theorem part5583 : scan (.fork 59 deck) 1 7 6 f5583 3 1695 1596 = true := by decide +kernel
theorem part106097 : scan (.fork 59 deck) 1 7 5 f106097 4 2795 15971 = true := by decide +kernel
theorem part106098 : scan (.fork 59 deck) 1 7 5 f106098 4 3795 15972 = true := by decide +kernel
theorem part106100 : scan (.fork 59 deck) 1 7 5 f106100 4 5795 15974 = true := by decide +kernel
theorem part106101 : scan (.fork 59 deck) 1 7 5 f106101 4 6795 15975 = true := by decide +kernel
theorem part106102 : scan (.fork 59 deck) 1 7 5 f106102 4 7795 15976 = true := by decide +kernel
theorem part106104 : scan (.fork 59 deck) 1 7 5 f106104 4 9795 15978 = true := by decide +kernel
theorem part106105 : scan (.fork 59 deck) 1 7 5 f106105 4 10795 15979 = true := by decide +kernel
theorem part106106 : scan (.fork 59 deck) 1 7 5 f106106 4 11795 15980 = true := by decide +kernel
theorem part106107 : scan (.fork 59 deck) 1 7 5 f106107 4 12795 15981 = true := by decide +kernel
theorem part106108 : scan (.fork 59 deck) 1 7 5 f106108 4 13795 15982 = true := by decide +kernel
theorem part106109 : scan (.fork 59 deck) 1 7 5 f106109 4 14795 15983 = true := by decide +kernel
theorem part106110 : scan (.fork 59 deck) 1 7 5 f106110 4 15795 15984 = true := by decide +kernel
theorem part106113 : scan (.fork 59 deck) 1 7 5 f106113 4 18795 15987 = true := by decide +kernel
theorem part5584 : scan (.fork 59 deck) 1 7 6 f5584 3 1795 1597 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106097
  · apply takeCell
    · decide +kernel
    · exact part106098
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106100
  · apply takeCell
    · decide +kernel
    · exact part106101
  · apply takeCell
    · decide +kernel
    · exact part106102
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106104
  · apply takeCell
    · decide +kernel
    · exact part106105
  · apply takeCell
    · decide +kernel
    · exact part106106
  · apply takeCell
    · decide +kernel
    · exact part106107
  · apply takeCell
    · decide +kernel
    · exact part106108
  · apply takeCell
    · decide +kernel
    · exact part106109
  · apply takeCell
    · decide +kernel
    · exact part106110
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106113
  · decide +kernel

theorem part106116 : scan (.fork 59 deck) 1 7 5 f106116 4 2895 15981 = true := by decide +kernel
theorem part106117 : scan (.fork 59 deck) 1 7 5 f106117 4 3895 15982 = true := by decide +kernel
theorem part106124 : scan (.fork 59 deck) 1 7 5 f106124 4 10895 15989 = true := by decide +kernel
theorem part5585 : scan (.fork 59 deck) 1 7 6 f5585 3 1895 1598 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106116
  · apply takeCell
    · decide +kernel
    · exact part106117
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106124
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part293 : scan (.fork 59 deck) 1 7 7 f293 2 95 158 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part5581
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

theorem part106134 : scan (.fork 59 deck) 1 7 5 f106134 4 105 15900 = true := by decide +kernel
theorem part106135 : scan (.fork 59 deck) 1 7 5 f106135 4 1105 15901 = true := by decide +kernel
theorem part106136 : scan (.fork 59 deck) 1 7 5 f106136 4 2105 15902 = true := by decide +kernel
theorem part106137 : scan (.fork 59 deck) 1 7 5 f106137 4 3105 15903 = true := by decide +kernel
theorem part106138 : scan (.fork 59 deck) 1 7 5 f106138 4 4105 15904 = true := by decide +kernel
theorem part106143 : scan (.fork 59 deck) 1 7 5 f106143 4 9105 15909 = true := by decide +kernel
theorem part106144 : scan (.fork 59 deck) 1 7 5 f106144 4 10105 15910 = true := by decide +kernel
theorem part106150 : scan (.fork 59 deck) 1 7 5 f106150 4 16105 15916 = true := by decide +kernel
theorem part106151 : scan (.fork 59 deck) 1 7 5 f106151 4 17105 15917 = true := by decide +kernel
theorem part106152 : scan (.fork 59 deck) 1 7 5 f106152 4 18105 15918 = true := by decide +kernel
theorem part5586 : scan (.fork 59 deck) 1 7 6 f5586 3 105 1590 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106134
  · apply takeCell
    · decide +kernel
    · exact part106135
  · apply takeCell
    · decide +kernel
    · exact part106136
  · apply takeCell
    · decide +kernel
    · exact part106137
  · apply takeCell
    · decide +kernel
    · exact part106138
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106143
  · apply takeCell
    · decide +kernel
    · exact part106144
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106150
  · apply takeCell
    · decide +kernel
    · exact part106151
  · apply takeCell
    · decide +kernel
    · exact part106152

theorem part106157 : scan (.fork 59 deck) 1 7 5 f106157 4 4205 15914 = true := by decide +kernel
theorem part106158 : scan (.fork 59 deck) 1 7 5 f106158 4 5205 15915 = true := by decide +kernel
theorem part106161 : scan (.fork 59 deck) 1 7 5 f106161 4 8205 15918 = true := by decide +kernel
theorem part106162 : scan (.fork 59 deck) 1 7 5 f106162 4 9205 15919 = true := by decide +kernel
theorem part106163 : scan (.fork 59 deck) 1 7 5 f106163 4 10205 15920 = true := by decide +kernel
theorem part106166 : scan (.fork 59 deck) 1 7 5 f106166 4 13205 15923 = true := by decide +kernel
theorem part106167 : scan (.fork 59 deck) 1 7 5 f106167 4 14205 15924 = true := by decide +kernel
theorem part106168 : scan (.fork 59 deck) 1 7 5 f106168 4 15205 15925 = true := by decide +kernel
theorem part106170 : scan (.fork 59 deck) 1 7 5 f106170 4 17205 15927 = true := by decide +kernel
theorem part106171 : scan (.fork 59 deck) 1 7 5 f106171 4 18205 15928 = true := by decide +kernel
theorem part5587 : scan (.fork 59 deck) 1 7 6 f5587 3 205 1591 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106157
  · apply takeCell
    · decide +kernel
    · exact part106158
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106161
  · apply takeCell
    · decide +kernel
    · exact part106162
  · apply takeCell
    · decide +kernel
    · exact part106163
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106166
  · apply takeCell
    · decide +kernel
    · exact part106167
  · apply takeCell
    · decide +kernel
    · exact part106168
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106170
  · apply takeCell
    · decide +kernel
    · exact part106171

theorem part106172 : scan (.fork 59 deck) 1 7 5 f106172 4 305 15920 = true := by decide +kernel
theorem part106173 : scan (.fork 59 deck) 1 7 5 f106173 4 1305 15921 = true := by decide +kernel
theorem part106174 : scan (.fork 59 deck) 1 7 5 f106174 4 2305 15922 = true := by decide +kernel
theorem part106175 : scan (.fork 59 deck) 1 7 5 f106175 4 3305 15923 = true := by decide +kernel
theorem part106176 : scan (.fork 59 deck) 1 7 5 f106176 4 4305 15924 = true := by decide +kernel
theorem part106178 : scan (.fork 59 deck) 1 7 5 f106178 4 6305 15926 = true := by decide +kernel
theorem part106179 : scan (.fork 59 deck) 1 7 5 f106179 4 7305 15927 = true := by decide +kernel
theorem part106181 : scan (.fork 59 deck) 1 7 5 f106181 4 9305 15929 = true := by decide +kernel
theorem part106183 : scan (.fork 59 deck) 1 7 5 f106183 4 11305 15931 = true := by decide +kernel
theorem part106184 : scan (.fork 59 deck) 1 7 5 f106184 4 12305 15932 = true := by decide +kernel
theorem part106188 : scan (.fork 59 deck) 1 7 5 f106188 4 16305 15936 = true := by decide +kernel
theorem part106190 : scan (.fork 59 deck) 1 7 5 f106190 4 18305 15938 = true := by decide +kernel
theorem part5588 : scan (.fork 59 deck) 1 7 6 f5588 3 305 1592 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106172
  · apply takeCell
    · decide +kernel
    · exact part106173
  · apply takeCell
    · decide +kernel
    · exact part106174
  · apply takeCell
    · decide +kernel
    · exact part106175
  · apply takeCell
    · decide +kernel
    · exact part106176
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106178
  · apply takeCell
    · decide +kernel
    · exact part106179
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106181
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106183
  · apply takeCell
    · decide +kernel
    · exact part106184
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106188
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106190

theorem part106196 : scan (.fork 59 deck) 1 7 5 f106196 4 5405 15935 = true := by decide +kernel
theorem part106202 : scan (.fork 59 deck) 1 7 5 f106202 4 11405 15941 = true := by decide +kernel
theorem part106203 : scan (.fork 59 deck) 1 7 5 f106203 4 12405 15942 = true := by decide +kernel
theorem part106204 : scan (.fork 59 deck) 1 7 5 f106204 4 13405 15943 = true := by decide +kernel
theorem part106205 : scan (.fork 59 deck) 1 7 5 f106205 4 14405 15944 = true := by decide +kernel
theorem part106206 : scan (.fork 59 deck) 1 7 5 f106206 4 15405 15945 = true := by decide +kernel
theorem part106207 : scan (.fork 59 deck) 1 7 5 f106207 4 16405 15946 = true := by decide +kernel
theorem part106208 : scan (.fork 59 deck) 1 7 5 f106208 4 17405 15947 = true := by decide +kernel
theorem part5589 : scan (.fork 59 deck) 1 7 6 f5589 3 405 1593 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106196
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106202
  · apply takeCell
    · decide +kernel
    · exact part106203
  · apply takeCell
    · decide +kernel
    · exact part106204
  · apply takeCell
    · decide +kernel
    · exact part106205
  · apply takeCell
    · decide +kernel
    · exact part106206
  · apply takeCell
    · decide +kernel
    · exact part106207
  · apply takeCell
    · decide +kernel
    · exact part106208
  · decide +kernel

theorem part106212 : scan (.fork 59 deck) 1 7 5 f106212 4 2505 15942 = true := by decide +kernel
theorem part106213 : scan (.fork 59 deck) 1 7 5 f106213 4 3505 15943 = true := by decide +kernel
theorem part106214 : scan (.fork 59 deck) 1 7 5 f106214 4 4505 15944 = true := by decide +kernel
theorem part106215 : scan (.fork 59 deck) 1 7 5 f106215 4 5505 15945 = true := by decide +kernel
theorem part2018108 : scan (.fork 59 deck) 1 7 4 f2018108 5 46505 159464 = true := by decide +kernel
theorem part2018118 : scan (.fork 59 deck) 1 7 4 f2018118 5 146505 159474 = true := by decide +kernel
theorem part2018120 : scan (.fork 59 deck) 1 7 4 f2018120 5 166505 159476 = true := by decide +kernel
theorem part106216 : scan (.fork 59 deck) 1 7 5 f106216 4 6505 15946 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2018108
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
    · exact part2018118
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2018120
  · decide +kernel
  · decide +kernel

theorem part106218 : scan (.fork 59 deck) 1 7 5 f106218 4 8505 15948 = true := by decide +kernel
theorem part106219 : scan (.fork 59 deck) 1 7 5 f106219 4 9505 15949 = true := by decide +kernel
theorem part5590 : scan (.fork 59 deck) 1 7 6 f5590 3 505 1594 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106212
  · apply takeCell
    · decide +kernel
    · exact part106213
  · apply takeCell
    · decide +kernel
    · exact part106214
  · apply takeCell
    · decide +kernel
    · exact part106215
  · apply takeCell
    · decide +kernel
    · exact part106216
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106218
  · apply takeCell
    · decide +kernel
    · exact part106219
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106238 : scan (.fork 59 deck) 1 7 5 f106238 4 9605 15959 = true := by decide +kernel
theorem part106240 : scan (.fork 59 deck) 1 7 5 f106240 4 11605 15961 = true := by decide +kernel
theorem part106242 : scan (.fork 59 deck) 1 7 5 f106242 4 13605 15963 = true := by decide +kernel
theorem part106246 : scan (.fork 59 deck) 1 7 5 f106246 4 17605 15967 = true := by decide +kernel
theorem part106247 : scan (.fork 59 deck) 1 7 5 f106247 4 18605 15968 = true := by decide +kernel
theorem part5591 : scan (.fork 59 deck) 1 7 6 f5591 3 605 1595 = true := by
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
    · exact part106238
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106242
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106246
  · apply takeCell
    · decide +kernel
    · exact part106247

theorem part106248 : scan (.fork 59 deck) 1 7 5 f106248 4 705 15960 = true := by decide +kernel
theorem part106249 : scan (.fork 59 deck) 1 7 5 f106249 4 1705 15961 = true := by decide +kernel
theorem part106250 : scan (.fork 59 deck) 1 7 5 f106250 4 2705 15962 = true := by decide +kernel
theorem part106251 : scan (.fork 59 deck) 1 7 5 f106251 4 3705 15963 = true := by decide +kernel
theorem part106252 : scan (.fork 59 deck) 1 7 5 f106252 4 4705 15964 = true := by decide +kernel
theorem part106253 : scan (.fork 59 deck) 1 7 5 f106253 4 5705 15965 = true := by decide +kernel
theorem part106254 : scan (.fork 59 deck) 1 7 5 f106254 4 6705 15966 = true := by decide +kernel
theorem part106256 : scan (.fork 59 deck) 1 7 5 f106256 4 8705 15968 = true := by decide +kernel
theorem part106258 : scan (.fork 59 deck) 1 7 5 f106258 4 10705 15970 = true := by decide +kernel
theorem part106259 : scan (.fork 59 deck) 1 7 5 f106259 4 11705 15971 = true := by decide +kernel
theorem part5592 : scan (.fork 59 deck) 1 7 6 f5592 3 705 1596 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106248
  · apply takeCell
    · decide +kernel
    · exact part106249
  · apply takeCell
    · decide +kernel
    · exact part106250
  · apply takeCell
    · decide +kernel
    · exact part106251
  · apply takeCell
    · decide +kernel
    · exact part106252
  · apply takeCell
    · decide +kernel
    · exact part106253
  · apply takeCell
    · decide +kernel
    · exact part106254
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106256
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106258
  · apply takeCell
    · decide +kernel
    · exact part106259
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106276 : scan (.fork 59 deck) 1 7 5 f106276 4 9805 15979 = true := by decide +kernel
theorem part106279 : scan (.fork 59 deck) 1 7 5 f106279 4 12805 15982 = true := by decide +kernel
theorem part106280 : scan (.fork 59 deck) 1 7 5 f106280 4 13805 15983 = true := by decide +kernel
theorem part106282 : scan (.fork 59 deck) 1 7 5 f106282 4 15805 15985 = true := by decide +kernel
theorem part106283 : scan (.fork 59 deck) 1 7 5 f106283 4 16805 15986 = true := by decide +kernel
theorem part106284 : scan (.fork 59 deck) 1 7 5 f106284 4 17805 15987 = true := by decide +kernel
theorem part5593 : scan (.fork 59 deck) 1 7 6 f5593 3 805 1597 = true := by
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
    · exact part106276
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106279
  · apply takeCell
    · decide +kernel
    · exact part106280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106282
  · apply takeCell
    · decide +kernel
    · exact part106283
  · apply takeCell
    · decide +kernel
    · exact part106284
  · decide +kernel

theorem part106287 : scan (.fork 59 deck) 1 7 5 f106287 4 1905 15981 = true := by decide +kernel
theorem part106288 : scan (.fork 59 deck) 1 7 5 f106288 4 2905 15982 = true := by decide +kernel
theorem part106292 : scan (.fork 59 deck) 1 7 5 f106292 4 6905 15986 = true := by decide +kernel
theorem part106294 : scan (.fork 59 deck) 1 7 5 f106294 4 8905 15988 = true := by decide +kernel
theorem part106296 : scan (.fork 59 deck) 1 7 5 f106296 4 10905 15990 = true := by decide +kernel
theorem part106298 : scan (.fork 59 deck) 1 7 5 f106298 4 12905 15992 = true := by decide +kernel
theorem part5594 : scan (.fork 59 deck) 1 7 6 f5594 3 905 1598 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106287
  · apply takeCell
    · decide +kernel
    · exact part106288
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106292
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106294
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106296
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106298
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5595 : scan (.fork 59 deck) 1 7 6 f5595 3 1005 1599 = true := by decide +kernel
theorem part106325 : scan (.fork 59 deck) 1 7 5 f106325 4 2105 16001 = true := by decide +kernel
theorem part106330 : scan (.fork 59 deck) 1 7 5 f106330 4 7105 16006 = true := by decide +kernel
theorem part106332 : scan (.fork 59 deck) 1 7 5 f106332 4 9105 16008 = true := by decide +kernel
theorem part106333 : scan (.fork 59 deck) 1 7 5 f106333 4 10105 16009 = true := by decide +kernel
theorem part2020350 : scan (.fork 59 deck) 1 7 4 f2020350 5 51105 160104 = true := by decide +kernel
theorem part2020356 : scan (.fork 59 deck) 1 7 4 f2020356 5 111105 160110 = true := by decide +kernel
theorem part2020358 : scan (.fork 59 deck) 1 7 4 f2020358 5 131105 160112 = true := by decide +kernel
theorem part2020360 : scan (.fork 59 deck) 1 7 4 f2020360 5 151105 160114 = true := by decide +kernel
theorem part106334 : scan (.fork 59 deck) 1 7 5 f106334 4 11105 16010 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2020350
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2020356
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2020358
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2020360
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106335 : scan (.fork 59 deck) 1 7 5 f106335 4 12105 16011 = true := by decide +kernel
theorem part106336 : scan (.fork 59 deck) 1 7 5 f106336 4 13105 16012 = true := by decide +kernel
theorem part106338 : scan (.fork 59 deck) 1 7 5 f106338 4 15105 16014 = true := by decide +kernel
theorem part106339 : scan (.fork 59 deck) 1 7 5 f106339 4 16105 16015 = true := by decide +kernel
theorem part5596 : scan (.fork 59 deck) 1 7 6 f5596 3 1105 1600 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106325
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106330
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106332
  · apply takeCell
    · decide +kernel
    · exact part106333
  · apply takeCell
    · decide +kernel
    · exact part106334
  · apply takeCell
    · decide +kernel
    · exact part106335
  · apply takeCell
    · decide +kernel
    · exact part106336
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106338
  · apply takeCell
    · decide +kernel
    · exact part106339
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106352 : scan (.fork 59 deck) 1 7 5 f106352 4 10205 16019 = true := by decide +kernel
theorem part106359 : scan (.fork 59 deck) 1 7 5 f106359 4 17205 16026 = true := by decide +kernel
theorem part106360 : scan (.fork 59 deck) 1 7 5 f106360 4 18205 16027 = true := by decide +kernel
theorem part106361 : scan (.fork 59 deck) 1 7 5 f106361 4 19205 16028 = true := by decide +kernel
theorem part5597 : scan (.fork 59 deck) 1 7 6 f5597 3 1205 1601 = true := by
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
    · exact part106352
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106359
  · apply takeCell
    · decide +kernel
    · exact part106360
  · apply takeCell
    · decide +kernel
    · exact part106361

theorem part106362 : scan (.fork 59 deck) 1 7 5 f106362 4 1305 16020 = true := by decide +kernel
theorem part106363 : scan (.fork 59 deck) 1 7 5 f106363 4 2305 16021 = true := by decide +kernel
theorem part106364 : scan (.fork 59 deck) 1 7 5 f106364 4 3305 16022 = true := by decide +kernel
theorem part106365 : scan (.fork 59 deck) 1 7 5 f106365 4 4305 16023 = true := by decide +kernel
theorem part106366 : scan (.fork 59 deck) 1 7 5 f106366 4 5305 16024 = true := by decide +kernel
theorem part106367 : scan (.fork 59 deck) 1 7 5 f106367 4 6305 16025 = true := by decide +kernel
theorem part106368 : scan (.fork 59 deck) 1 7 5 f106368 4 7305 16026 = true := by decide +kernel
theorem part106370 : scan (.fork 59 deck) 1 7 5 f106370 4 9305 16028 = true := by decide +kernel
theorem part106371 : scan (.fork 59 deck) 1 7 5 f106371 4 10305 16029 = true := by decide +kernel
theorem part106372 : scan (.fork 59 deck) 1 7 5 f106372 4 11305 16030 = true := by decide +kernel
theorem part106373 : scan (.fork 59 deck) 1 7 5 f106373 4 12305 16031 = true := by decide +kernel
theorem part2021107 : scan (.fork 59 deck) 1 7 4 f2021107 5 23305 160321 = true := by decide +kernel
theorem part2021108 : scan (.fork 59 deck) 1 7 4 f2021108 5 33305 160322 = true := by decide +kernel
theorem part2021115 : scan (.fork 59 deck) 1 7 4 f2021115 5 103305 160329 = true := by decide +kernel
theorem part2021116 : scan (.fork 59 deck) 1 7 4 f2021116 5 113305 160330 = true := by decide +kernel
theorem part2021117 : scan (.fork 59 deck) 1 7 4 f2021117 5 123305 160331 = true := by decide +kernel
theorem part2021118 : scan (.fork 59 deck) 1 7 4 f2021118 5 133305 160332 = true := by decide +kernel
theorem part106374 : scan (.fork 59 deck) 1 7 5 f106374 4 13305 16032 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2021107
  · apply takeCell
    · decide +kernel
    · exact part2021108
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2021115
  · apply takeCell
    · decide +kernel
    · exact part2021116
  · apply takeCell
    · decide +kernel
    · exact part2021117
  · apply takeCell
    · decide +kernel
    · exact part2021118
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106375 : scan (.fork 59 deck) 1 7 5 f106375 4 14305 16033 = true := by decide +kernel
theorem part2021145 : scan (.fork 59 deck) 1 7 4 f2021145 5 25305 160341 = true := by decide +kernel
theorem part2021152 : scan (.fork 59 deck) 1 7 4 f2021152 5 95305 160348 = true := by decide +kernel
theorem part2021154 : scan (.fork 59 deck) 1 7 4 f2021154 5 115305 160350 = true := by decide +kernel
theorem part2021158 : scan (.fork 59 deck) 1 7 4 f2021158 5 155305 160354 = true := by decide +kernel
theorem part106376 : scan (.fork 59 deck) 1 7 5 f106376 4 15305 16034 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2021145
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2021152
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2021154
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2021158
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106377 : scan (.fork 59 deck) 1 7 5 f106377 4 16305 16035 = true := by decide +kernel
theorem part106379 : scan (.fork 59 deck) 1 7 5 f106379 4 18305 16037 = true := by decide +kernel
theorem part5598 : scan (.fork 59 deck) 1 7 6 f5598 3 1305 1602 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part106367
  · apply takeCell
    · decide +kernel
    · exact part106368
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106370
  · apply takeCell
    · decide +kernel
    · exact part106371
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
  · apply takeCell
    · decide +kernel
    · exact part106376
  · apply takeCell
    · decide +kernel
    · exact part106377
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106379
  · decide +kernel

theorem part5599 : scan (.fork 59 deck) 1 7 6 f5599 3 1405 1603 = true := by decide +kernel
theorem part106401 : scan (.fork 59 deck) 1 7 5 f106401 4 2505 16041 = true := by decide +kernel
theorem part106402 : scan (.fork 59 deck) 1 7 5 f106402 4 3505 16042 = true := by decide +kernel
theorem part106403 : scan (.fork 59 deck) 1 7 5 f106403 4 4505 16043 = true := by decide +kernel
theorem part106404 : scan (.fork 59 deck) 1 7 5 f106404 4 5505 16044 = true := by decide +kernel
theorem part106406 : scan (.fork 59 deck) 1 7 5 f106406 4 7505 16046 = true := by decide +kernel
theorem part106407 : scan (.fork 59 deck) 1 7 5 f106407 4 8505 16047 = true := by decide +kernel
theorem part106409 : scan (.fork 59 deck) 1 7 5 f106409 4 10505 16049 = true := by decide +kernel
theorem part106410 : scan (.fork 59 deck) 1 7 5 f106410 4 11505 16050 = true := by decide +kernel
theorem part106411 : scan (.fork 59 deck) 1 7 5 f106411 4 12505 16051 = true := by decide +kernel
theorem part106412 : scan (.fork 59 deck) 1 7 5 f106412 4 13505 16052 = true := by decide +kernel
theorem part106414 : scan (.fork 59 deck) 1 7 5 f106414 4 15505 16054 = true := by decide +kernel
theorem part106416 : scan (.fork 59 deck) 1 7 5 f106416 4 17505 16056 = true := by decide +kernel
theorem part106418 : scan (.fork 59 deck) 1 7 5 f106418 4 19505 16058 = true := by decide +kernel
theorem part5600 : scan (.fork 59 deck) 1 7 6 f5600 3 1505 1604 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106401
  · apply takeCell
    · decide +kernel
    · exact part106402
  · apply takeCell
    · decide +kernel
    · exact part106403
  · apply takeCell
    · decide +kernel
    · exact part106404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106406
  · apply takeCell
    · decide +kernel
    · exact part106407
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106409
  · apply takeCell
    · decide +kernel
    · exact part106410
  · apply takeCell
    · decide +kernel
    · exact part106411
  · apply takeCell
    · decide +kernel
    · exact part106412
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106414
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106416
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106418

theorem part294 : scan (.fork 59 deck) 1 7 7 f294 2 105 159 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part5599
  · apply takeCell
    · decide +kernel
    · exact part5600
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106671 : scan (.fork 59 deck) 1 7 5 f106671 4 6015 16095 = true := by decide +kernel
theorem part106675 : scan (.fork 59 deck) 1 7 5 f106675 4 10015 16099 = true := by decide +kernel
theorem part106676 : scan (.fork 59 deck) 1 7 5 f106676 4 11015 16100 = true := by decide +kernel
theorem part106679 : scan (.fork 59 deck) 1 7 5 f106679 4 14015 16103 = true := by decide +kernel
theorem part106680 : scan (.fork 59 deck) 1 7 5 f106680 4 15015 16104 = true := by decide +kernel
theorem part106682 : scan (.fork 59 deck) 1 7 5 f106682 4 17015 16106 = true := by decide +kernel
theorem part5614 : scan (.fork 59 deck) 1 7 6 f5614 3 1015 1609 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106671
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106675
  · apply takeCell
    · decide +kernel
    · exact part106676
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106679
  · apply takeCell
    · decide +kernel
    · exact part106680
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106682
  · decide +kernel
  · decide +kernel

theorem part106799 : scan (.fork 59 deck) 1 7 5 f106799 4 1715 16160 = true := by decide +kernel
theorem part106803 : scan (.fork 59 deck) 1 7 5 f106803 4 5715 16164 = true := by decide +kernel
theorem part106804 : scan (.fork 59 deck) 1 7 5 f106804 4 6715 16165 = true := by decide +kernel
theorem part106805 : scan (.fork 59 deck) 1 7 5 f106805 4 7715 16166 = true := by decide +kernel
theorem part106807 : scan (.fork 59 deck) 1 7 5 f106807 4 9715 16168 = true := by decide +kernel
theorem part106808 : scan (.fork 59 deck) 1 7 5 f106808 4 10715 16169 = true := by decide +kernel
theorem part106812 : scan (.fork 59 deck) 1 7 5 f106812 4 14715 16173 = true := by decide +kernel
theorem part106814 : scan (.fork 59 deck) 1 7 5 f106814 4 16715 16175 = true := by decide +kernel
theorem part106816 : scan (.fork 59 deck) 1 7 5 f106816 4 18715 16177 = true := by decide +kernel
theorem part5621 : scan (.fork 59 deck) 1 7 6 f5621 3 1715 1616 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106799
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106803
  · apply takeCell
    · decide +kernel
    · exact part106804
  · apply takeCell
    · decide +kernel
    · exact part106805
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106807
  · apply takeCell
    · decide +kernel
    · exact part106808
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106812
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106814
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106816
  · decide +kernel

theorem part106818 : scan (.fork 59 deck) 1 7 5 f106818 4 1815 16170 = true := by decide +kernel
theorem part106822 : scan (.fork 59 deck) 1 7 5 f106822 4 5815 16174 = true := by decide +kernel
theorem part106823 : scan (.fork 59 deck) 1 7 5 f106823 4 6815 16175 = true := by decide +kernel
theorem part106824 : scan (.fork 59 deck) 1 7 5 f106824 4 7815 16176 = true := by decide +kernel
theorem part106825 : scan (.fork 59 deck) 1 7 5 f106825 4 8815 16177 = true := by decide +kernel
theorem part106826 : scan (.fork 59 deck) 1 7 5 f106826 4 9815 16178 = true := by decide +kernel
theorem part106828 : scan (.fork 59 deck) 1 7 5 f106828 4 11815 16180 = true := by decide +kernel
theorem part106829 : scan (.fork 59 deck) 1 7 5 f106829 4 12815 16181 = true := by decide +kernel
theorem part106831 : scan (.fork 59 deck) 1 7 5 f106831 4 14815 16183 = true := by decide +kernel
theorem part106833 : scan (.fork 59 deck) 1 7 5 f106833 4 16815 16185 = true := by decide +kernel
theorem part106834 : scan (.fork 59 deck) 1 7 5 f106834 4 17815 16186 = true := by decide +kernel
theorem part106835 : scan (.fork 59 deck) 1 7 5 f106835 4 18815 16187 = true := by decide +kernel
theorem part5622 : scan (.fork 59 deck) 1 7 6 f5622 3 1815 1617 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106818
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106822
  · apply takeCell
    · decide +kernel
    · exact part106823
  · apply takeCell
    · decide +kernel
    · exact part106824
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
  · apply takeCell
    · decide +kernel
    · exact part106829
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106831
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106833
  · apply takeCell
    · decide +kernel
    · exact part106834
  · apply takeCell
    · decide +kernel
    · exact part106835
  · decide +kernel

theorem part5623 : scan (.fork 59 deck) 1 7 6 f5623 3 1915 1618 = true := by decide +kernel
theorem part295 : scan (.fork 59 deck) 1 7 7 f295 2 115 160 = true := by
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

theorem part2030264 : scan (.fork 59 deck) 1 7 4 f2030264 5 125 161000 = true := by decide +kernel
theorem part2030265 : scan (.fork 59 deck) 1 7 4 f2030265 5 10125 161001 = true := by decide +kernel
theorem part2030274 : scan (.fork 59 deck) 1 7 4 f2030274 5 100125 161010 = true := by decide +kernel
theorem part2030278 : scan (.fork 59 deck) 1 7 4 f2030278 5 140125 161014 = true := by decide +kernel
theorem part2030280 : scan (.fork 59 deck) 1 7 4 f2030280 5 160125 161016 = true := by decide +kernel
theorem part106856 : scan (.fork 59 deck) 1 7 5 f106856 4 125 16100 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2030264
  · apply takeCell
    · decide +kernel
    · exact part2030265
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
    · exact part2030274
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2030278
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2030280
  · decide +kernel
  · decide +kernel

theorem part106857 : scan (.fork 59 deck) 1 7 5 f106857 4 1125 16101 = true := by decide +kernel
theorem part2030303 : scan (.fork 59 deck) 1 7 4 f2030303 5 12125 161021 = true := by decide +kernel
theorem part2030312 : scan (.fork 59 deck) 1 7 4 f2030312 5 102125 161030 = true := by decide +kernel
theorem part2030314 : scan (.fork 59 deck) 1 7 4 f2030314 5 122125 161032 = true := by decide +kernel
theorem part106858 : scan (.fork 59 deck) 1 7 5 f106858 4 2125 16102 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2030303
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
    · exact part2030312
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2030314
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106859 : scan (.fork 59 deck) 1 7 5 f106859 4 3125 16103 = true := by decide +kernel
theorem part5624 : scan (.fork 59 deck) 1 7 6 f5624 3 125 1610 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106856
  · apply takeCell
    · decide +kernel
    · exact part106857
  · apply takeCell
    · decide +kernel
    · exact part106858
  · apply takeCell
    · decide +kernel
    · exact part106859
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106879 : scan (.fork 59 deck) 1 7 5 f106879 4 4225 16114 = true := by decide +kernel
theorem part2030720 : scan (.fork 59 deck) 1 7 4 f2030720 5 5225 161150 = true := by decide +kernel
theorem part2030724 : scan (.fork 59 deck) 1 7 4 f2030724 5 45225 161154 = true := by decide +kernel
theorem part2030731 : scan (.fork 59 deck) 1 7 4 f2030731 5 115225 161161 = true := by decide +kernel
theorem part2030732 : scan (.fork 59 deck) 1 7 4 f2030732 5 125225 161162 = true := by decide +kernel
theorem part2030733 : scan (.fork 59 deck) 1 7 4 f2030733 5 135225 161163 = true := by decide +kernel
theorem part106880 : scan (.fork 59 deck) 1 7 5 f106880 4 5225 16115 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2030720
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2030724
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2030731
  · apply takeCell
    · decide +kernel
    · exact part2030732
  · apply takeCell
    · decide +kernel
    · exact part2030733
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106882 : scan (.fork 59 deck) 1 7 5 f106882 4 7225 16117 = true := by decide +kernel
theorem part106884 : scan (.fork 59 deck) 1 7 5 f106884 4 9225 16119 = true := by decide +kernel
theorem part106885 : scan (.fork 59 deck) 1 7 5 f106885 4 10225 16120 = true := by decide +kernel
theorem part106886 : scan (.fork 59 deck) 1 7 5 f106886 4 11225 16121 = true := by decide +kernel
theorem part106887 : scan (.fork 59 deck) 1 7 5 f106887 4 12225 16122 = true := by decide +kernel
theorem part106888 : scan (.fork 59 deck) 1 7 5 f106888 4 13225 16123 = true := by decide +kernel
theorem part106889 : scan (.fork 59 deck) 1 7 5 f106889 4 14225 16124 = true := by decide +kernel
theorem part106890 : scan (.fork 59 deck) 1 7 5 f106890 4 15225 16125 = true := by decide +kernel
theorem part106892 : scan (.fork 59 deck) 1 7 5 f106892 4 17225 16127 = true := by decide +kernel
theorem part5625 : scan (.fork 59 deck) 1 7 6 f5625 3 225 1611 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106879
  · apply takeCell
    · decide +kernel
    · exact part106880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106884
  · apply takeCell
    · decide +kernel
    · exact part106885
  · apply takeCell
    · decide +kernel
    · exact part106886
  · apply takeCell
    · decide +kernel
    · exact part106887
  · apply takeCell
    · decide +kernel
    · exact part106888
  · apply takeCell
    · decide +kernel
    · exact part106889
  · apply takeCell
    · decide +kernel
    · exact part106890
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106892
  · decide +kernel

theorem part106894 : scan (.fork 59 deck) 1 7 5 f106894 4 325 16120 = true := by decide +kernel
theorem part106896 : scan (.fork 59 deck) 1 7 5 f106896 4 2325 16122 = true := by decide +kernel
theorem part106898 : scan (.fork 59 deck) 1 7 5 f106898 4 4325 16124 = true := by decide +kernel
theorem part106899 : scan (.fork 59 deck) 1 7 5 f106899 4 5325 16125 = true := by decide +kernel
theorem part5626 : scan (.fork 59 deck) 1 7 6 f5626 3 325 1612 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106894
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106896
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106898
  · apply takeCell
    · decide +kernel
    · exact part106899
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5627 : scan (.fork 59 deck) 1 7 6 f5627 3 425 1613 = true := by decide +kernel
theorem part5628 : scan (.fork 59 deck) 1 7 6 f5628 3 525 1614 = true := by decide +kernel
theorem part106960 : scan (.fork 59 deck) 1 7 5 f106960 4 9625 16159 = true := by decide +kernel
theorem part106964 : scan (.fork 59 deck) 1 7 5 f106964 4 13625 16163 = true := by decide +kernel
theorem part106966 : scan (.fork 59 deck) 1 7 5 f106966 4 15625 16165 = true := by decide +kernel
theorem part106968 : scan (.fork 59 deck) 1 7 5 f106968 4 17625 16167 = true := by decide +kernel
theorem part106969 : scan (.fork 59 deck) 1 7 5 f106969 4 18625 16168 = true := by decide +kernel
theorem part5629 : scan (.fork 59 deck) 1 7 6 f5629 3 625 1615 = true := by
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
    · exact part106960
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106964
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106968
  · apply takeCell
    · decide +kernel
    · exact part106969

theorem part106970 : scan (.fork 59 deck) 1 7 5 f106970 4 725 16160 = true := by decide +kernel
theorem part106971 : scan (.fork 59 deck) 1 7 5 f106971 4 1725 16161 = true := by decide +kernel
theorem part106972 : scan (.fork 59 deck) 1 7 5 f106972 4 2725 16162 = true := by decide +kernel
theorem part106973 : scan (.fork 59 deck) 1 7 5 f106973 4 3725 16163 = true := by decide +kernel
theorem part106974 : scan (.fork 59 deck) 1 7 5 f106974 4 4725 16164 = true := by decide +kernel
theorem part106975 : scan (.fork 59 deck) 1 7 5 f106975 4 5725 16165 = true := by decide +kernel
theorem part106976 : scan (.fork 59 deck) 1 7 5 f106976 4 6725 16166 = true := by decide +kernel
theorem part106978 : scan (.fork 59 deck) 1 7 5 f106978 4 8725 16168 = true := by decide +kernel
theorem part106979 : scan (.fork 59 deck) 1 7 5 f106979 4 9725 16169 = true := by decide +kernel
theorem part5630 : scan (.fork 59 deck) 1 7 6 f5630 3 725 1616 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part106970
  · apply takeCell
    · decide +kernel
    · exact part106971
  · apply takeCell
    · decide +kernel
    · exact part106972
  · apply takeCell
    · decide +kernel
    · exact part106973
  · apply takeCell
    · decide +kernel
    · exact part106974
  · apply takeCell
    · decide +kernel
    · exact part106975
  · apply takeCell
    · decide +kernel
    · exact part106976
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part106978
  · apply takeCell
    · decide +kernel
    · exact part106979
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part106998 : scan (.fork 59 deck) 1 7 5 f106998 4 9825 16179 = true := by decide +kernel
theorem part106999 : scan (.fork 59 deck) 1 7 5 f106999 4 10825 16180 = true := by decide +kernel
theorem part107000 : scan (.fork 59 deck) 1 7 5 f107000 4 11825 16181 = true := by decide +kernel
theorem part107002 : scan (.fork 59 deck) 1 7 5 f107002 4 13825 16183 = true := by decide +kernel
theorem part107004 : scan (.fork 59 deck) 1 7 5 f107004 4 15825 16185 = true := by decide +kernel
theorem part107007 : scan (.fork 59 deck) 1 7 5 f107007 4 18825 16188 = true := by decide +kernel
theorem part5631 : scan (.fork 59 deck) 1 7 6 f5631 3 825 1617 = true := by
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
    · exact part106998
  · apply takeCell
    · decide +kernel
    · exact part106999
  · apply takeCell
    · decide +kernel
    · exact part107000
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107004
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107007

theorem part5632 : scan (.fork 59 deck) 1 7 6 f5632 3 925 1618 = true := by decide +kernel
theorem part107036 : scan (.fork 59 deck) 1 7 5 f107036 4 10025 16199 = true := by decide +kernel
theorem part107039 : scan (.fork 59 deck) 1 7 5 f107039 4 13025 16202 = true := by decide +kernel
theorem part107040 : scan (.fork 59 deck) 1 7 5 f107040 4 14025 16203 = true := by decide +kernel
theorem part107041 : scan (.fork 59 deck) 1 7 5 f107041 4 15025 16204 = true := by decide +kernel
theorem part107042 : scan (.fork 59 deck) 1 7 5 f107042 4 16025 16205 = true := by decide +kernel
theorem part107043 : scan (.fork 59 deck) 1 7 5 f107043 4 17025 16206 = true := by decide +kernel
theorem part107044 : scan (.fork 59 deck) 1 7 5 f107044 4 18025 16207 = true := by decide +kernel
theorem part107045 : scan (.fork 59 deck) 1 7 5 f107045 4 19025 16208 = true := by decide +kernel
theorem part5633 : scan (.fork 59 deck) 1 7 6 f5633 3 1025 1619 = true := by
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
    · exact part107036
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107039
  · apply takeCell
    · decide +kernel
    · exact part107040
  · apply takeCell
    · decide +kernel
    · exact part107041
  · apply takeCell
    · decide +kernel
    · exact part107042
  · apply takeCell
    · decide +kernel
    · exact part107043
  · apply takeCell
    · decide +kernel
    · exact part107044
  · apply takeCell
    · decide +kernel
    · exact part107045

theorem part107046 : scan (.fork 59 deck) 1 7 5 f107046 4 1125 16200 = true := by decide +kernel
theorem part107047 : scan (.fork 59 deck) 1 7 5 f107047 4 2125 16201 = true := by decide +kernel
theorem part107048 : scan (.fork 59 deck) 1 7 5 f107048 4 3125 16202 = true := by decide +kernel
theorem part107049 : scan (.fork 59 deck) 1 7 5 f107049 4 4125 16203 = true := by decide +kernel
theorem part2033951 : scan (.fork 59 deck) 1 7 4 f2033951 5 15125 162041 = true := by decide +kernel
theorem part2033952 : scan (.fork 59 deck) 1 7 4 f2033952 5 25125 162042 = true := by decide +kernel
theorem part2033960 : scan (.fork 59 deck) 1 7 4 f2033960 5 105125 162050 = true := by decide +kernel
theorem part2033961 : scan (.fork 59 deck) 1 7 4 f2033961 5 115125 162051 = true := by decide +kernel
theorem part107050 : scan (.fork 59 deck) 1 7 5 f107050 4 5125 16204 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2033951
  · apply takeCell
    · decide +kernel
    · exact part2033952
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2033960
  · apply takeCell
    · decide +kernel
    · exact part2033961
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107051 : scan (.fork 59 deck) 1 7 5 f107051 4 6125 16205 = true := by decide +kernel
theorem part2033988 : scan (.fork 59 deck) 1 7 4 f2033988 5 7125 162060 = true := by decide +kernel
theorem part2033990 : scan (.fork 59 deck) 1 7 4 f2033990 5 27125 162062 = true := by decide +kernel
theorem part2033994 : scan (.fork 59 deck) 1 7 4 f2033994 5 67125 162066 = true := by decide +kernel
theorem part2033996 : scan (.fork 59 deck) 1 7 4 f2033996 5 87125 162068 = true := by decide +kernel
theorem part2033998 : scan (.fork 59 deck) 1 7 4 f2033998 5 107125 162070 = true := by decide +kernel
theorem part2033999 : scan (.fork 59 deck) 1 7 4 f2033999 5 117125 162071 = true := by decide +kernel
theorem part107052 : scan (.fork 59 deck) 1 7 5 f107052 4 7125 16206 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2033988
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2033990
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2033994
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2033996
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2033998
  · apply takeCell
    · decide +kernel
    · exact part2033999
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107054 : scan (.fork 59 deck) 1 7 5 f107054 4 9125 16208 = true := by decide +kernel
theorem part107055 : scan (.fork 59 deck) 1 7 5 f107055 4 10125 16209 = true := by decide +kernel
theorem part107056 : scan (.fork 59 deck) 1 7 5 f107056 4 11125 16210 = true := by decide +kernel
theorem part107057 : scan (.fork 59 deck) 1 7 5 f107057 4 12125 16211 = true := by decide +kernel
theorem part107058 : scan (.fork 59 deck) 1 7 5 f107058 4 13125 16212 = true := by decide +kernel
theorem part107059 : scan (.fork 59 deck) 1 7 5 f107059 4 14125 16213 = true := by decide +kernel
theorem part5634 : scan (.fork 59 deck) 1 7 6 f5634 3 1125 1620 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part107046
  · apply takeCell
    · decide +kernel
    · exact part107047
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
  · apply takeCell
    · decide +kernel
    · exact part107054
  · apply takeCell
    · decide +kernel
    · exact part107055
  · apply takeCell
    · decide +kernel
    · exact part107056
  · apply takeCell
    · decide +kernel
    · exact part107057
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

theorem part5635 : scan (.fork 59 deck) 1 7 6 f5635 3 1225 1621 = true := by decide +kernel
theorem part107084 : scan (.fork 59 deck) 1 7 5 f107084 4 1325 16220 = true := by decide +kernel
theorem part107085 : scan (.fork 59 deck) 1 7 5 f107085 4 2325 16221 = true := by decide +kernel
theorem part107086 : scan (.fork 59 deck) 1 7 5 f107086 4 3325 16222 = true := by decide +kernel
theorem part107087 : scan (.fork 59 deck) 1 7 5 f107087 4 4325 16223 = true := by decide +kernel
theorem part107088 : scan (.fork 59 deck) 1 7 5 f107088 4 5325 16224 = true := by decide +kernel
theorem part107089 : scan (.fork 59 deck) 1 7 5 f107089 4 6325 16225 = true := by decide +kernel
theorem part107090 : scan (.fork 59 deck) 1 7 5 f107090 4 7325 16226 = true := by decide +kernel
theorem part107091 : scan (.fork 59 deck) 1 7 5 f107091 4 8325 16227 = true := by decide +kernel
theorem part107092 : scan (.fork 59 deck) 1 7 5 f107092 4 9325 16228 = true := by decide +kernel
theorem part107093 : scan (.fork 59 deck) 1 7 5 f107093 4 10325 16229 = true := by decide +kernel
theorem part107094 : scan (.fork 59 deck) 1 7 5 f107094 4 11325 16230 = true := by decide +kernel
theorem part107095 : scan (.fork 59 deck) 1 7 5 f107095 4 12325 16231 = true := by decide +kernel
theorem part107096 : scan (.fork 59 deck) 1 7 5 f107096 4 13325 16232 = true := by decide +kernel
theorem part5636 : scan (.fork 59 deck) 1 7 6 f5636 3 1325 1622 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part107084
  · apply takeCell
    · decide +kernel
    · exact part107085
  · apply takeCell
    · decide +kernel
    · exact part107086
  · apply takeCell
    · decide +kernel
    · exact part107087
  · apply takeCell
    · decide +kernel
    · exact part107088
  · apply takeCell
    · decide +kernel
    · exact part107089
  · apply takeCell
    · decide +kernel
    · exact part107090
  · apply takeCell
    · decide +kernel
    · exact part107091
  · apply takeCell
    · decide +kernel
    · exact part107092
  · apply takeCell
    · decide +kernel
    · exact part107093
  · apply takeCell
    · decide +kernel
    · exact part107094
  · apply takeCell
    · decide +kernel
    · exact part107095
  · apply takeCell
    · decide +kernel
    · exact part107096
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5637 : scan (.fork 59 deck) 1 7 6 f5637 3 1425 1623 = true := by decide +kernel
theorem part107122 : scan (.fork 59 deck) 1 7 5 f107122 4 1525 16240 = true := by decide +kernel
theorem part107123 : scan (.fork 59 deck) 1 7 5 f107123 4 2525 16241 = true := by decide +kernel
theorem part107124 : scan (.fork 59 deck) 1 7 5 f107124 4 3525 16242 = true := by decide +kernel
theorem part107125 : scan (.fork 59 deck) 1 7 5 f107125 4 4525 16243 = true := by decide +kernel
theorem part107126 : scan (.fork 59 deck) 1 7 5 f107126 4 5525 16244 = true := by decide +kernel
theorem part107127 : scan (.fork 59 deck) 1 7 5 f107127 4 6525 16245 = true := by decide +kernel
theorem part107128 : scan (.fork 59 deck) 1 7 5 f107128 4 7525 16246 = true := by decide +kernel
theorem part107130 : scan (.fork 59 deck) 1 7 5 f107130 4 9525 16248 = true := by decide +kernel
theorem part107131 : scan (.fork 59 deck) 1 7 5 f107131 4 10525 16249 = true := by decide +kernel
theorem part107132 : scan (.fork 59 deck) 1 7 5 f107132 4 11525 16250 = true := by decide +kernel
theorem part107133 : scan (.fork 59 deck) 1 7 5 f107133 4 12525 16251 = true := by decide +kernel
theorem part107134 : scan (.fork 59 deck) 1 7 5 f107134 4 13525 16252 = true := by decide +kernel
theorem part107135 : scan (.fork 59 deck) 1 7 5 f107135 4 14525 16253 = true := by decide +kernel
theorem part107136 : scan (.fork 59 deck) 1 7 5 f107136 4 15525 16254 = true := by decide +kernel
theorem part107138 : scan (.fork 59 deck) 1 7 5 f107138 4 17525 16256 = true := by decide +kernel
theorem part5638 : scan (.fork 59 deck) 1 7 6 f5638 3 1525 1624 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part107122
  · apply takeCell
    · decide +kernel
    · exact part107123
  · apply takeCell
    · decide +kernel
    · exact part107124
  · apply takeCell
    · decide +kernel
    · exact part107125
  · apply takeCell
    · decide +kernel
    · exact part107126
  · apply takeCell
    · decide +kernel
    · exact part107127
  · apply takeCell
    · decide +kernel
    · exact part107128
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107130
  · apply takeCell
    · decide +kernel
    · exact part107131
  · apply takeCell
    · decide +kernel
    · exact part107132
  · apply takeCell
    · decide +kernel
    · exact part107133
  · apply takeCell
    · decide +kernel
    · exact part107134
  · apply takeCell
    · decide +kernel
    · exact part107135
  · apply takeCell
    · decide +kernel
    · exact part107136
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107138
  · decide +kernel
  · decide +kernel

theorem part296 : scan (.fork 59 deck) 1 7 7 f296 2 125 161 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part5628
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

theorem part107391 : scan (.fork 59 deck) 1 7 5 f107391 4 4035 16293 = true := by decide +kernel
theorem part107393 : scan (.fork 59 deck) 1 7 5 f107393 4 6035 16295 = true := by decide +kernel
theorem part107394 : scan (.fork 59 deck) 1 7 5 f107394 4 7035 16296 = true := by decide +kernel
theorem part107395 : scan (.fork 59 deck) 1 7 5 f107395 4 8035 16297 = true := by decide +kernel
theorem part107397 : scan (.fork 59 deck) 1 7 5 f107397 4 10035 16299 = true := by decide +kernel
theorem part107398 : scan (.fork 59 deck) 1 7 5 f107398 4 11035 16300 = true := by decide +kernel
theorem part107399 : scan (.fork 59 deck) 1 7 5 f107399 4 12035 16301 = true := by decide +kernel
theorem part2040600 : scan (.fork 59 deck) 1 7 4 f2040600 5 13035 163020 = true := by decide +kernel
theorem part2040601 : scan (.fork 59 deck) 1 7 4 f2040601 5 23035 163021 = true := by decide +kernel
theorem part2040602 : scan (.fork 59 deck) 1 7 4 f2040602 5 33035 163022 = true := by decide +kernel
theorem part2040603 : scan (.fork 59 deck) 1 7 4 f2040603 5 43035 163023 = true := by decide +kernel
theorem part2040609 : scan (.fork 59 deck) 1 7 4 f2040609 5 103035 163029 = true := by decide +kernel
theorem part107400 : scan (.fork 59 deck) 1 7 5 f107400 4 13035 16302 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2040600
  · apply takeCell
    · decide +kernel
    · exact part2040601
  · apply takeCell
    · decide +kernel
    · exact part2040602
  · apply takeCell
    · decide +kernel
    · exact part2040603
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2040609
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107401 : scan (.fork 59 deck) 1 7 5 f107401 4 14035 16303 = true := by decide +kernel
theorem part107402 : scan (.fork 59 deck) 1 7 5 f107402 4 15035 16304 = true := by decide +kernel
theorem part107403 : scan (.fork 59 deck) 1 7 5 f107403 4 16035 16305 = true := by decide +kernel
theorem part107404 : scan (.fork 59 deck) 1 7 5 f107404 4 17035 16306 = true := by decide +kernel
theorem part107405 : scan (.fork 59 deck) 1 7 5 f107405 4 18035 16307 = true := by decide +kernel
theorem part107406 : scan (.fork 59 deck) 1 7 5 f107406 4 19035 16308 = true := by decide +kernel
theorem part5652 : scan (.fork 59 deck) 1 7 6 f5652 3 1035 1629 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107391
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107393
  · apply takeCell
    · decide +kernel
    · exact part107394
  · apply takeCell
    · decide +kernel
    · exact part107395
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107397
  · apply takeCell
    · decide +kernel
    · exact part107398
  · apply takeCell
    · decide +kernel
    · exact part107399
  · apply takeCell
    · decide +kernel
    · exact part107400
  · apply takeCell
    · decide +kernel
    · exact part107401
  · apply takeCell
    · decide +kernel
    · exact part107402
  · apply takeCell
    · decide +kernel
    · exact part107403
  · apply takeCell
    · decide +kernel
    · exact part107404
  · apply takeCell
    · decide +kernel
    · exact part107405
  · apply takeCell
    · decide +kernel
    · exact part107406

theorem part5661 : scan (.fork 59 deck) 1 7 6 f5661 3 1935 1638 = true := by decide +kernel
theorem part297 : scan (.fork 59 deck) 1 7 7 f297 2 135 162 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part5661

theorem part5662 : scan (.fork 59 deck) 1 7 6 f5662 3 145 1630 = true := by decide +kernel
theorem part107602 : scan (.fork 59 deck) 1 7 5 f107602 4 5245 16315 = true := by decide +kernel
theorem part107605 : scan (.fork 59 deck) 1 7 5 f107605 4 8245 16318 = true := by decide +kernel
theorem part107606 : scan (.fork 59 deck) 1 7 5 f107606 4 9245 16319 = true := by decide +kernel
theorem part107610 : scan (.fork 59 deck) 1 7 5 f107610 4 13245 16323 = true := by decide +kernel
theorem part107613 : scan (.fork 59 deck) 1 7 5 f107613 4 16245 16326 = true := by decide +kernel
theorem part107614 : scan (.fork 59 deck) 1 7 5 f107614 4 17245 16327 = true := by decide +kernel
theorem part107615 : scan (.fork 59 deck) 1 7 5 f107615 4 18245 16328 = true := by decide +kernel
theorem part5663 : scan (.fork 59 deck) 1 7 6 f5663 3 245 1631 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107602
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107605
  · apply takeCell
    · decide +kernel
    · exact part107606
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107610
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107613
  · apply takeCell
    · decide +kernel
    · exact part107614
  · apply takeCell
    · decide +kernel
    · exact part107615

theorem part5664 : scan (.fork 59 deck) 1 7 6 f5664 3 345 1632 = true := by decide +kernel
theorem part107640 : scan (.fork 59 deck) 1 7 5 f107640 4 5445 16335 = true := by decide +kernel
theorem part107641 : scan (.fork 59 deck) 1 7 5 f107641 4 6445 16336 = true := by decide +kernel
theorem part107642 : scan (.fork 59 deck) 1 7 5 f107642 4 7445 16337 = true := by decide +kernel
theorem part107644 : scan (.fork 59 deck) 1 7 5 f107644 4 9445 16339 = true := by decide +kernel
theorem part107645 : scan (.fork 59 deck) 1 7 5 f107645 4 10445 16340 = true := by decide +kernel
theorem part107646 : scan (.fork 59 deck) 1 7 5 f107646 4 11445 16341 = true := by decide +kernel
theorem part107648 : scan (.fork 59 deck) 1 7 5 f107648 4 13445 16343 = true := by decide +kernel
theorem part107649 : scan (.fork 59 deck) 1 7 5 f107649 4 14445 16344 = true := by decide +kernel
theorem part107651 : scan (.fork 59 deck) 1 7 5 f107651 4 16445 16346 = true := by decide +kernel
theorem part107652 : scan (.fork 59 deck) 1 7 5 f107652 4 17445 16347 = true := by decide +kernel
theorem part107653 : scan (.fork 59 deck) 1 7 5 f107653 4 18445 16348 = true := by decide +kernel
theorem part5665 : scan (.fork 59 deck) 1 7 6 f5665 3 445 1633 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107640
  · apply takeCell
    · decide +kernel
    · exact part107641
  · apply takeCell
    · decide +kernel
    · exact part107642
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107644
  · apply takeCell
    · decide +kernel
    · exact part107645
  · apply takeCell
    · decide +kernel
    · exact part107646
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107648
  · apply takeCell
    · decide +kernel
    · exact part107649
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107651
  · apply takeCell
    · decide +kernel
    · exact part107652
  · apply takeCell
    · decide +kernel
    · exact part107653

theorem part107654 : scan (.fork 59 deck) 1 7 5 f107654 4 545 16340 = true := by decide +kernel
theorem part107655 : scan (.fork 59 deck) 1 7 5 f107655 4 1545 16341 = true := by decide +kernel
theorem part107656 : scan (.fork 59 deck) 1 7 5 f107656 4 2545 16342 = true := by decide +kernel
theorem part107658 : scan (.fork 59 deck) 1 7 5 f107658 4 4545 16344 = true := by decide +kernel
theorem part5666 : scan (.fork 59 deck) 1 7 6 f5666 3 545 1634 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part107654
  · apply takeCell
    · decide +kernel
    · exact part107655
  · apply takeCell
    · decide +kernel
    · exact part107656
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107658
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107682 : scan (.fork 59 deck) 1 7 5 f107682 4 9645 16359 = true := by decide +kernel
theorem part107683 : scan (.fork 59 deck) 1 7 5 f107683 4 10645 16360 = true := by decide +kernel
theorem part107686 : scan (.fork 59 deck) 1 7 5 f107686 4 13645 16363 = true := by decide +kernel
theorem part107687 : scan (.fork 59 deck) 1 7 5 f107687 4 14645 16364 = true := by decide +kernel
theorem part107689 : scan (.fork 59 deck) 1 7 5 f107689 4 16645 16366 = true := by decide +kernel
theorem part107690 : scan (.fork 59 deck) 1 7 5 f107690 4 17645 16367 = true := by decide +kernel
theorem part107691 : scan (.fork 59 deck) 1 7 5 f107691 4 18645 16368 = true := by decide +kernel
theorem part5667 : scan (.fork 59 deck) 1 7 6 f5667 3 645 1635 = true := by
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
    · exact part107682
  · apply takeCell
    · decide +kernel
    · exact part107683
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107686
  · apply takeCell
    · decide +kernel
    · exact part107687
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107689
  · apply takeCell
    · decide +kernel
    · exact part107690
  · apply takeCell
    · decide +kernel
    · exact part107691

theorem part107692 : scan (.fork 59 deck) 1 7 5 f107692 4 745 16360 = true := by decide +kernel
theorem part107693 : scan (.fork 59 deck) 1 7 5 f107693 4 1745 16361 = true := by decide +kernel
theorem part107694 : scan (.fork 59 deck) 1 7 5 f107694 4 2745 16362 = true := by decide +kernel
theorem part107696 : scan (.fork 59 deck) 1 7 5 f107696 4 4745 16364 = true := by decide +kernel
theorem part107698 : scan (.fork 59 deck) 1 7 5 f107698 4 6745 16366 = true := by decide +kernel
theorem part5668 : scan (.fork 59 deck) 1 7 6 f5668 3 745 1636 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part107692
  · apply takeCell
    · decide +kernel
    · exact part107693
  · apply takeCell
    · decide +kernel
    · exact part107694
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107696
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107698
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107719 : scan (.fork 59 deck) 1 7 5 f107719 4 8845 16378 = true := by decide +kernel
theorem part107720 : scan (.fork 59 deck) 1 7 5 f107720 4 9845 16379 = true := by decide +kernel
theorem part107722 : scan (.fork 59 deck) 1 7 5 f107722 4 11845 16381 = true := by decide +kernel
theorem part107723 : scan (.fork 59 deck) 1 7 5 f107723 4 12845 16382 = true := by decide +kernel
theorem part107724 : scan (.fork 59 deck) 1 7 5 f107724 4 13845 16383 = true := by decide +kernel
theorem part107725 : scan (.fork 59 deck) 1 7 5 f107725 4 14845 16384 = true := by decide +kernel
theorem part107726 : scan (.fork 59 deck) 1 7 5 f107726 4 15845 16385 = true := by decide +kernel
theorem part107727 : scan (.fork 59 deck) 1 7 5 f107727 4 16845 16386 = true := by decide +kernel
theorem part107728 : scan (.fork 59 deck) 1 7 5 f107728 4 17845 16387 = true := by decide +kernel
theorem part107729 : scan (.fork 59 deck) 1 7 5 f107729 4 18845 16388 = true := by decide +kernel
theorem part5669 : scan (.fork 59 deck) 1 7 6 f5669 3 845 1637 = true := by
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
    · exact part107719
  · apply takeCell
    · decide +kernel
    · exact part107720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107722
  · apply takeCell
    · decide +kernel
    · exact part107723
  · apply takeCell
    · decide +kernel
    · exact part107724
  · apply takeCell
    · decide +kernel
    · exact part107725
  · apply takeCell
    · decide +kernel
    · exact part107726
  · apply takeCell
    · decide +kernel
    · exact part107727
  · apply takeCell
    · decide +kernel
    · exact part107728
  · apply takeCell
    · decide +kernel
    · exact part107729

theorem part107731 : scan (.fork 59 deck) 1 7 5 f107731 4 1945 16381 = true := by decide +kernel
theorem part107732 : scan (.fork 59 deck) 1 7 5 f107732 4 2945 16382 = true := by decide +kernel
theorem part107736 : scan (.fork 59 deck) 1 7 5 f107736 4 6945 16386 = true := by decide +kernel
theorem part107738 : scan (.fork 59 deck) 1 7 5 f107738 4 8945 16388 = true := by decide +kernel
theorem part5670 : scan (.fork 59 deck) 1 7 6 f5670 3 945 1638 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107731
  · apply takeCell
    · decide +kernel
    · exact part107732
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107736
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107738
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107758 : scan (.fork 59 deck) 1 7 5 f107758 4 10045 16399 = true := by decide +kernel
theorem part107760 : scan (.fork 59 deck) 1 7 5 f107760 4 12045 16401 = true := by decide +kernel
theorem part107762 : scan (.fork 59 deck) 1 7 5 f107762 4 14045 16403 = true := by decide +kernel
theorem part107763 : scan (.fork 59 deck) 1 7 5 f107763 4 15045 16404 = true := by decide +kernel
theorem part107764 : scan (.fork 59 deck) 1 7 5 f107764 4 16045 16405 = true := by decide +kernel
theorem part107767 : scan (.fork 59 deck) 1 7 5 f107767 4 19045 16408 = true := by decide +kernel
theorem part5671 : scan (.fork 59 deck) 1 7 6 f5671 3 1045 1639 = true := by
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
    · exact part107758
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107760
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107762
  · apply takeCell
    · decide +kernel
    · exact part107763
  · apply takeCell
    · decide +kernel
    · exact part107764
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107767

theorem part107769 : scan (.fork 59 deck) 1 7 5 f107769 4 2145 16401 = true := by decide +kernel
theorem part107770 : scan (.fork 59 deck) 1 7 5 f107770 4 3145 16402 = true := by decide +kernel
theorem part107771 : scan (.fork 59 deck) 1 7 5 f107771 4 4145 16403 = true := by decide +kernel
theorem part107772 : scan (.fork 59 deck) 1 7 5 f107772 4 5145 16404 = true := by decide +kernel
theorem part107773 : scan (.fork 59 deck) 1 7 5 f107773 4 6145 16405 = true := by decide +kernel
theorem part107774 : scan (.fork 59 deck) 1 7 5 f107774 4 7145 16406 = true := by decide +kernel
theorem part107776 : scan (.fork 59 deck) 1 7 5 f107776 4 9145 16408 = true := by decide +kernel
theorem part107779 : scan (.fork 59 deck) 1 7 5 f107779 4 12145 16411 = true := by decide +kernel
theorem part5672 : scan (.fork 59 deck) 1 7 6 f5672 3 1145 1640 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107769
  · apply takeCell
    · decide +kernel
    · exact part107770
  · apply takeCell
    · decide +kernel
    · exact part107771
  · apply takeCell
    · decide +kernel
    · exact part107772
  · apply takeCell
    · decide +kernel
    · exact part107773
  · apply takeCell
    · decide +kernel
    · exact part107774
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107776
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107779
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107796 : scan (.fork 59 deck) 1 7 5 f107796 4 10245 16419 = true := by decide +kernel
theorem part107799 : scan (.fork 59 deck) 1 7 5 f107799 4 13245 16422 = true := by decide +kernel
theorem part107800 : scan (.fork 59 deck) 1 7 5 f107800 4 14245 16423 = true := by decide +kernel
theorem part107802 : scan (.fork 59 deck) 1 7 5 f107802 4 16245 16425 = true := by decide +kernel
theorem part107804 : scan (.fork 59 deck) 1 7 5 f107804 4 18245 16427 = true := by decide +kernel
theorem part107805 : scan (.fork 59 deck) 1 7 5 f107805 4 19245 16428 = true := by decide +kernel
theorem part5673 : scan (.fork 59 deck) 1 7 6 f5673 3 1245 1641 = true := by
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
    · exact part107796
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107799
  · apply takeCell
    · decide +kernel
    · exact part107800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107802
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107804
  · apply takeCell
    · decide +kernel
    · exact part107805

theorem part107806 : scan (.fork 59 deck) 1 7 5 f107806 4 1345 16420 = true := by decide +kernel
theorem part107807 : scan (.fork 59 deck) 1 7 5 f107807 4 2345 16421 = true := by decide +kernel
theorem part107809 : scan (.fork 59 deck) 1 7 5 f107809 4 4345 16423 = true := by decide +kernel
theorem part107810 : scan (.fork 59 deck) 1 7 5 f107810 4 5345 16424 = true := by decide +kernel
theorem part107811 : scan (.fork 59 deck) 1 7 5 f107811 4 6345 16425 = true := by decide +kernel
theorem part107812 : scan (.fork 59 deck) 1 7 5 f107812 4 7345 16426 = true := by decide +kernel
theorem part107813 : scan (.fork 59 deck) 1 7 5 f107813 4 8345 16427 = true := by decide +kernel
theorem part107814 : scan (.fork 59 deck) 1 7 5 f107814 4 9345 16428 = true := by decide +kernel
theorem part107815 : scan (.fork 59 deck) 1 7 5 f107815 4 10345 16429 = true := by decide +kernel
theorem part107816 : scan (.fork 59 deck) 1 7 5 f107816 4 11345 16430 = true := by decide +kernel
theorem part107818 : scan (.fork 59 deck) 1 7 5 f107818 4 13345 16432 = true := by decide +kernel
theorem part5674 : scan (.fork 59 deck) 1 7 6 f5674 3 1345 1642 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part107806
  · apply takeCell
    · decide +kernel
    · exact part107807
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107809
  · apply takeCell
    · decide +kernel
    · exact part107810
  · apply takeCell
    · decide +kernel
    · exact part107811
  · apply takeCell
    · decide +kernel
    · exact part107812
  · apply takeCell
    · decide +kernel
    · exact part107813
  · apply takeCell
    · decide +kernel
    · exact part107814
  · apply takeCell
    · decide +kernel
    · exact part107815
  · apply takeCell
    · decide +kernel
    · exact part107816
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107818
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part5675 : scan (.fork 59 deck) 1 7 6 f5675 3 1445 1643 = true := by decide +kernel
theorem part107844 : scan (.fork 59 deck) 1 7 5 f107844 4 1545 16440 = true := by decide +kernel
theorem part107845 : scan (.fork 59 deck) 1 7 5 f107845 4 2545 16441 = true := by decide +kernel
theorem part107846 : scan (.fork 59 deck) 1 7 5 f107846 4 3545 16442 = true := by decide +kernel
theorem part107848 : scan (.fork 59 deck) 1 7 5 f107848 4 5545 16444 = true := by decide +kernel
theorem part107849 : scan (.fork 59 deck) 1 7 5 f107849 4 6545 16445 = true := by decide +kernel
theorem part107850 : scan (.fork 59 deck) 1 7 5 f107850 4 7545 16446 = true := by decide +kernel
theorem part107853 : scan (.fork 59 deck) 1 7 5 f107853 4 10545 16449 = true := by decide +kernel
theorem part107854 : scan (.fork 59 deck) 1 7 5 f107854 4 11545 16450 = true := by decide +kernel
theorem part107858 : scan (.fork 59 deck) 1 7 5 f107858 4 15545 16454 = true := by decide +kernel
theorem part107859 : scan (.fork 59 deck) 1 7 5 f107859 4 16545 16455 = true := by decide +kernel
theorem part5676 : scan (.fork 59 deck) 1 7 6 f5676 3 1545 1644 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part107844
  · apply takeCell
    · decide +kernel
    · exact part107845
  · apply takeCell
    · decide +kernel
    · exact part107846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107848
  · apply takeCell
    · decide +kernel
    · exact part107849
  · apply takeCell
    · decide +kernel
    · exact part107850
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107853
  · apply takeCell
    · decide +kernel
    · exact part107854
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107858
  · apply takeCell
    · decide +kernel
    · exact part107859
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part107872 : scan (.fork 59 deck) 1 7 5 f107872 4 10645 16459 = true := by decide +kernel
theorem part107879 : scan (.fork 59 deck) 1 7 5 f107879 4 17645 16466 = true := by decide +kernel
theorem part107880 : scan (.fork 59 deck) 1 7 5 f107880 4 18645 16467 = true := by decide +kernel
theorem part5677 : scan (.fork 59 deck) 1 7 6 f5677 3 1645 1645 = true := by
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
    · exact part107872
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107879
  · apply takeCell
    · decide +kernel
    · exact part107880
  · decide +kernel

theorem part107885 : scan (.fork 59 deck) 1 7 5 f107885 4 4745 16463 = true := by decide +kernel
theorem part107886 : scan (.fork 59 deck) 1 7 5 f107886 4 5745 16464 = true := by decide +kernel
theorem part107889 : scan (.fork 59 deck) 1 7 5 f107889 4 8745 16467 = true := by decide +kernel
theorem part107890 : scan (.fork 59 deck) 1 7 5 f107890 4 9745 16468 = true := by decide +kernel
theorem part107894 : scan (.fork 59 deck) 1 7 5 f107894 4 13745 16472 = true := by decide +kernel
theorem part107896 : scan (.fork 59 deck) 1 7 5 f107896 4 15745 16474 = true := by decide +kernel
theorem part107898 : scan (.fork 59 deck) 1 7 5 f107898 4 17745 16476 = true := by decide +kernel
theorem part5678 : scan (.fork 59 deck) 1 7 6 f5678 3 1745 1646 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107885
  · apply takeCell
    · decide +kernel
    · exact part107886
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107889
  · apply takeCell
    · decide +kernel
    · exact part107890
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107894
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107896
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107898
  · decide +kernel
  · decide +kernel

theorem part5679 : scan (.fork 59 deck) 1 7 6 f5679 3 1845 1647 = true := by decide +kernel
theorem part107921 : scan (.fork 59 deck) 1 7 5 f107921 4 2945 16481 = true := by decide +kernel
theorem part107926 : scan (.fork 59 deck) 1 7 5 f107926 4 7945 16486 = true := by decide +kernel
theorem part107927 : scan (.fork 59 deck) 1 7 5 f107927 4 8945 16487 = true := by decide +kernel
theorem part107929 : scan (.fork 59 deck) 1 7 5 f107929 4 10945 16489 = true := by decide +kernel
theorem part107930 : scan (.fork 59 deck) 1 7 5 f107930 4 11945 16490 = true := by decide +kernel
theorem part107934 : scan (.fork 59 deck) 1 7 5 f107934 4 15945 16494 = true := by decide +kernel
theorem part107936 : scan (.fork 59 deck) 1 7 5 f107936 4 17945 16496 = true := by decide +kernel
theorem part5680 : scan (.fork 59 deck) 1 7 6 f5680 3 1945 1648 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107921
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107926
  · apply takeCell
    · decide +kernel
    · exact part107927
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107929
  · apply takeCell
    · decide +kernel
    · exact part107930
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107934
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part107936
  · decide +kernel
  · decide +kernel

theorem part298 : scan (.fork 59 deck) 1 7 7 f298 2 145 163 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part5662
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
  · apply takeCell
    · decide +kernel
    · exact part5675
  · apply takeCell
    · decide +kernel
    · exact part5676
  · apply takeCell
    · decide +kernel
    · exact part5677
  · apply takeCell
    · decide +kernel
    · exact part5678
  · apply takeCell
    · decide +kernel
    · exact part5679
  · apply takeCell
    · decide +kernel
    · exact part5680

theorem part15 : scan (.fork 59 deck) 1 7 8 f15 1 15 15 = true := by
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

end FourPhase.Prefix.Numeric.CardsSeven
