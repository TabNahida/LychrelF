import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part7039 : scan (.fork 59 deck) 1 7 5 f7039 4 9901 1099 = true := by decide +kernel
theorem part7040 : scan (.fork 59 deck) 1 7 5 f7040 4 10901 1100 = true := by decide +kernel
theorem part7041 : scan (.fork 59 deck) 1 7 5 f7041 4 11901 1101 = true := by decide +kernel
theorem part7042 : scan (.fork 59 deck) 1 7 5 f7042 4 12901 1102 = true := by decide +kernel
theorem part7044 : scan (.fork 59 deck) 1 7 5 f7044 4 14901 1104 = true := by decide +kernel
theorem part7045 : scan (.fork 59 deck) 1 7 5 f7045 4 15901 1105 = true := by decide +kernel
theorem part7046 : scan (.fork 59 deck) 1 7 5 f7046 4 16901 1106 = true := by decide +kernel
theorem part7047 : scan (.fork 59 deck) 1 7 5 f7047 4 17901 1107 = true := by decide +kernel
theorem part7048 : scan (.fork 59 deck) 1 7 5 f7048 4 18901 1108 = true := by decide +kernel
theorem part370 : scan (.fork 59 deck) 1 7 6 f370 3 901 109 = true := by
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
    · exact part7039
  · apply takeCell
    · decide +kernel
    · exact part7040
  · apply takeCell
    · decide +kernel
    · exact part7041
  · apply takeCell
    · decide +kernel
    · exact part7042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7044
  · apply takeCell
    · decide +kernel
    · exact part7045
  · apply takeCell
    · decide +kernel
    · exact part7046
  · apply takeCell
    · decide +kernel
    · exact part7047
  · apply takeCell
    · decide +kernel
    · exact part7048

theorem part7049 : scan (.fork 59 deck) 1 7 5 f7049 4 1001 1100 = true := by decide +kernel
theorem part7050 : scan (.fork 59 deck) 1 7 5 f7050 4 2001 1101 = true := by decide +kernel
theorem part7051 : scan (.fork 59 deck) 1 7 5 f7051 4 3001 1102 = true := by decide +kernel
theorem part7052 : scan (.fork 59 deck) 1 7 5 f7052 4 4001 1103 = true := by decide +kernel
theorem part7054 : scan (.fork 59 deck) 1 7 5 f7054 4 6001 1105 = true := by decide +kernel
theorem part7056 : scan (.fork 59 deck) 1 7 5 f7056 4 8001 1107 = true := by decide +kernel
theorem part7058 : scan (.fork 59 deck) 1 7 5 f7058 4 10001 1109 = true := by decide +kernel
theorem part7059 : scan (.fork 59 deck) 1 7 5 f7059 4 11001 1110 = true := by decide +kernel
theorem part371 : scan (.fork 59 deck) 1 7 6 f371 3 1001 110 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part7049
  · apply takeCell
    · decide +kernel
    · exact part7050
  · apply takeCell
    · decide +kernel
    · exact part7051
  · apply takeCell
    · decide +kernel
    · exact part7052
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7054
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7058
  · apply takeCell
    · decide +kernel
    · exact part7059
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part372 : scan (.fork 59 deck) 1 7 6 f372 3 1101 111 = true := by decide +kernel
theorem part7153 : scan (.fork 59 deck) 1 7 5 f7153 4 10501 1159 = true := by decide +kernel
theorem part7154 : scan (.fork 59 deck) 1 7 5 f7154 4 11501 1160 = true := by decide +kernel
theorem part7155 : scan (.fork 59 deck) 1 7 5 f7155 4 12501 1161 = true := by decide +kernel
theorem part7156 : scan (.fork 59 deck) 1 7 5 f7156 4 13501 1162 = true := by decide +kernel
theorem part376 : scan (.fork 59 deck) 1 7 6 f376 3 1501 115 = true := by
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
    · exact part7153
  · apply takeCell
    · decide +kernel
    · exact part7154
  · apply takeCell
    · decide +kernel
    · exact part7155
  · apply takeCell
    · decide +kernel
    · exact part7156
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part378 : scan (.fork 59 deck) 1 7 6 f378 3 1701 117 = true := by decide +kernel
theorem part379 : scan (.fork 59 deck) 1 7 6 f379 3 1801 118 = true := by decide +kernel
theorem part19 : scan (.fork 59 deck) 1 7 7 f19 2 1 10 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part372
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

theorem part7220 : scan (.fork 59 deck) 1 7 5 f7220 4 11 1100 = true := by decide +kernel
theorem part7221 : scan (.fork 59 deck) 1 7 5 f7221 4 1011 1101 = true := by decide +kernel
theorem part7222 : scan (.fork 59 deck) 1 7 5 f7222 4 2011 1102 = true := by decide +kernel
theorem part7225 : scan (.fork 59 deck) 1 7 5 f7225 4 5011 1105 = true := by decide +kernel
theorem part7226 : scan (.fork 59 deck) 1 7 5 f7226 4 6011 1106 = true := by decide +kernel
theorem part7227 : scan (.fork 59 deck) 1 7 5 f7227 4 7011 1107 = true := by decide +kernel
theorem part7229 : scan (.fork 59 deck) 1 7 5 f7229 4 9011 1109 = true := by decide +kernel
theorem part7230 : scan (.fork 59 deck) 1 7 5 f7230 4 10011 1110 = true := by decide +kernel
theorem part380 : scan (.fork 59 deck) 1 7 6 f380 3 11 110 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part7220
  · apply takeCell
    · decide +kernel
    · exact part7221
  · apply takeCell
    · decide +kernel
    · exact part7222
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7225
  · apply takeCell
    · decide +kernel
    · exact part7226
  · apply takeCell
    · decide +kernel
    · exact part7227
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7229
  · apply takeCell
    · decide +kernel
    · exact part7230
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7240 : scan (.fork 59 deck) 1 7 5 f7240 4 1111 1111 = true := by decide +kernel
theorem part137580 : scan (.fork 59 deck) 1 7 4 f137580 5 12111 11121 = true := by decide +kernel
theorem part137581 : scan (.fork 59 deck) 1 7 4 f137581 5 22111 11122 = true := by decide +kernel
theorem part137583 : scan (.fork 59 deck) 1 7 4 f137583 5 42111 11124 = true := by decide +kernel
theorem part137584 : scan (.fork 59 deck) 1 7 4 f137584 5 52111 11125 = true := by decide +kernel
theorem part137585 : scan (.fork 59 deck) 1 7 4 f137585 5 62111 11126 = true := by decide +kernel
theorem part7241 : scan (.fork 59 deck) 1 7 5 f7241 4 2111 1112 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137580
  · apply takeCell
    · decide +kernel
    · exact part137581
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137583
  · apply takeCell
    · decide +kernel
    · exact part137584
  · apply takeCell
    · decide +kernel
    · exact part137585
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part137601 : scan (.fork 59 deck) 1 7 4 f137601 5 33111 11133 = true := by decide +kernel
theorem part137602 : scan (.fork 59 deck) 1 7 4 f137602 5 43111 11134 = true := by decide +kernel
theorem part137604 : scan (.fork 59 deck) 1 7 4 f137604 5 63111 11136 = true := by decide +kernel
theorem part137605 : scan (.fork 59 deck) 1 7 4 f137605 5 73111 11137 = true := by decide +kernel
theorem part137607 : scan (.fork 59 deck) 1 7 4 f137607 5 93111 11139 = true := by decide +kernel
theorem part7242 : scan (.fork 59 deck) 1 7 5 f7242 4 3111 1113 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137601
  · apply takeCell
    · decide +kernel
    · exact part137602
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137604
  · apply takeCell
    · decide +kernel
    · exact part137605
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137607
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7243 : scan (.fork 59 deck) 1 7 5 f7243 4 4111 1114 = true := by decide +kernel
theorem part7244 : scan (.fork 59 deck) 1 7 5 f7244 4 5111 1115 = true := by decide +kernel
theorem part7245 : scan (.fork 59 deck) 1 7 5 f7245 4 6111 1116 = true := by decide +kernel
theorem part7246 : scan (.fork 59 deck) 1 7 5 f7246 4 7111 1117 = true := by decide +kernel
theorem part7248 : scan (.fork 59 deck) 1 7 5 f7248 4 9111 1119 = true := by decide +kernel
theorem part7250 : scan (.fork 59 deck) 1 7 5 f7250 4 11111 1121 = true := by decide +kernel
theorem part381 : scan (.fork 59 deck) 1 7 6 f381 3 111 111 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7240
  · apply takeCell
    · decide +kernel
    · exact part7241
  · apply takeCell
    · decide +kernel
    · exact part7242
  · apply takeCell
    · decide +kernel
    · exact part7243
  · apply takeCell
    · decide +kernel
    · exact part7244
  · apply takeCell
    · decide +kernel
    · exact part7245
  · apply takeCell
    · decide +kernel
    · exact part7246
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7248
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7250
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part137941 : scan (.fork 59 deck) 1 7 4 f137941 5 12211 11221 = true := by decide +kernel
theorem part137942 : scan (.fork 59 deck) 1 7 4 f137942 5 22211 11222 = true := by decide +kernel
theorem part137943 : scan (.fork 59 deck) 1 7 4 f137943 5 32211 11223 = true := by decide +kernel
theorem part137944 : scan (.fork 59 deck) 1 7 4 f137944 5 42211 11224 = true := by decide +kernel
theorem part137946 : scan (.fork 59 deck) 1 7 4 f137946 5 62211 11226 = true := by decide +kernel
theorem part137947 : scan (.fork 59 deck) 1 7 4 f137947 5 72211 11227 = true := by decide +kernel
theorem part7260 : scan (.fork 59 deck) 1 7 5 f7260 4 2211 1122 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137941
  · apply takeCell
    · decide +kernel
    · exact part137942
  · apply takeCell
    · decide +kernel
    · exact part137943
  · apply takeCell
    · decide +kernel
    · exact part137944
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137946
  · apply takeCell
    · decide +kernel
    · exact part137947
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7261 : scan (.fork 59 deck) 1 7 5 f7261 4 3211 1123 = true := by decide +kernel
theorem part137980 : scan (.fork 59 deck) 1 7 4 f137980 5 24211 11242 = true := by decide +kernel
theorem part137981 : scan (.fork 59 deck) 1 7 4 f137981 5 34211 11243 = true := by decide +kernel
theorem part137982 : scan (.fork 59 deck) 1 7 4 f137982 5 44211 11244 = true := by decide +kernel
theorem part137983 : scan (.fork 59 deck) 1 7 4 f137983 5 54211 11245 = true := by decide +kernel
theorem part137984 : scan (.fork 59 deck) 1 7 4 f137984 5 64211 11246 = true := by decide +kernel
theorem part137987 : scan (.fork 59 deck) 1 7 4 f137987 5 94211 11249 = true := by decide +kernel
theorem part137990 : scan (.fork 59 deck) 1 7 4 f137990 5 124211 11252 = true := by decide +kernel
theorem part7262 : scan (.fork 59 deck) 1 7 5 f7262 4 4211 1124 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137980
  · apply takeCell
    · decide +kernel
    · exact part137981
  · apply takeCell
    · decide +kernel
    · exact part137982
  · apply takeCell
    · decide +kernel
    · exact part137983
  · apply takeCell
    · decide +kernel
    · exact part137984
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137987
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part137990
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7263 : scan (.fork 59 deck) 1 7 5 f7263 4 5211 1125 = true := by decide +kernel
theorem part7264 : scan (.fork 59 deck) 1 7 5 f7264 4 6211 1126 = true := by decide +kernel
theorem part7265 : scan (.fork 59 deck) 1 7 5 f7265 4 7211 1127 = true := by decide +kernel
theorem part7266 : scan (.fork 59 deck) 1 7 5 f7266 4 8211 1128 = true := by decide +kernel
theorem part7267 : scan (.fork 59 deck) 1 7 5 f7267 4 9211 1129 = true := by decide +kernel
theorem part7268 : scan (.fork 59 deck) 1 7 5 f7268 4 10211 1130 = true := by decide +kernel
theorem part7270 : scan (.fork 59 deck) 1 7 5 f7270 4 12211 1132 = true := by decide +kernel
theorem part382 : scan (.fork 59 deck) 1 7 6 f382 3 211 112 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part7266
  · apply takeCell
    · decide +kernel
    · exact part7267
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

theorem part7281 : scan (.fork 59 deck) 1 7 5 f7281 4 4311 1134 = true := by decide +kernel
theorem part7282 : scan (.fork 59 deck) 1 7 5 f7282 4 5311 1135 = true := by decide +kernel
theorem part7283 : scan (.fork 59 deck) 1 7 5 f7283 4 6311 1136 = true := by decide +kernel
theorem part7284 : scan (.fork 59 deck) 1 7 5 f7284 4 7311 1137 = true := by decide +kernel
theorem part7285 : scan (.fork 59 deck) 1 7 5 f7285 4 8311 1138 = true := by decide +kernel
theorem part7286 : scan (.fork 59 deck) 1 7 5 f7286 4 9311 1139 = true := by decide +kernel
theorem part7287 : scan (.fork 59 deck) 1 7 5 f7287 4 10311 1140 = true := by decide +kernel
theorem part7288 : scan (.fork 59 deck) 1 7 5 f7288 4 11311 1141 = true := by decide +kernel
theorem part383 : scan (.fork 59 deck) 1 7 6 f383 3 311 113 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7281
  · apply takeCell
    · decide +kernel
    · exact part7282
  · apply takeCell
    · decide +kernel
    · exact part7283
  · apply takeCell
    · decide +kernel
    · exact part7284
  · apply takeCell
    · decide +kernel
    · exact part7285
  · apply takeCell
    · decide +kernel
    · exact part7286
  · apply takeCell
    · decide +kernel
    · exact part7287
  · apply takeCell
    · decide +kernel
    · exact part7288
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7301 : scan (.fork 59 deck) 1 7 5 f7301 4 5411 1145 = true := by decide +kernel
theorem part7302 : scan (.fork 59 deck) 1 7 5 f7302 4 6411 1146 = true := by decide +kernel
theorem part7303 : scan (.fork 59 deck) 1 7 5 f7303 4 7411 1147 = true := by decide +kernel
theorem part7304 : scan (.fork 59 deck) 1 7 5 f7304 4 8411 1148 = true := by decide +kernel
theorem part7305 : scan (.fork 59 deck) 1 7 5 f7305 4 9411 1149 = true := by decide +kernel
theorem part7306 : scan (.fork 59 deck) 1 7 5 f7306 4 10411 1150 = true := by decide +kernel
theorem part7310 : scan (.fork 59 deck) 1 7 5 f7310 4 14411 1154 = true := by decide +kernel
theorem part384 : scan (.fork 59 deck) 1 7 6 f384 3 411 114 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7301
  · apply takeCell
    · decide +kernel
    · exact part7302
  · apply takeCell
    · decide +kernel
    · exact part7303
  · apply takeCell
    · decide +kernel
    · exact part7304
  · apply takeCell
    · decide +kernel
    · exact part7305
  · apply takeCell
    · decide +kernel
    · exact part7306
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7310
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7321 : scan (.fork 59 deck) 1 7 5 f7321 4 6511 1156 = true := by decide +kernel
theorem part7322 : scan (.fork 59 deck) 1 7 5 f7322 4 7511 1157 = true := by decide +kernel
theorem part7323 : scan (.fork 59 deck) 1 7 5 f7323 4 8511 1158 = true := by decide +kernel
theorem part7324 : scan (.fork 59 deck) 1 7 5 f7324 4 9511 1159 = true := by decide +kernel
theorem part7325 : scan (.fork 59 deck) 1 7 5 f7325 4 10511 1160 = true := by decide +kernel
theorem part7326 : scan (.fork 59 deck) 1 7 5 f7326 4 11511 1161 = true := by decide +kernel
theorem part7327 : scan (.fork 59 deck) 1 7 5 f7327 4 12511 1162 = true := by decide +kernel
theorem part7329 : scan (.fork 59 deck) 1 7 5 f7329 4 14511 1164 = true := by decide +kernel
theorem part385 : scan (.fork 59 deck) 1 7 6 f385 3 511 115 = true := by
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
    · exact part7321
  · apply takeCell
    · decide +kernel
    · exact part7322
  · apply takeCell
    · decide +kernel
    · exact part7323
  · apply takeCell
    · decide +kernel
    · exact part7324
  · apply takeCell
    · decide +kernel
    · exact part7325
  · apply takeCell
    · decide +kernel
    · exact part7326
  · apply takeCell
    · decide +kernel
    · exact part7327
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7329
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7341 : scan (.fork 59 deck) 1 7 5 f7341 4 7611 1167 = true := by decide +kernel
theorem part7342 : scan (.fork 59 deck) 1 7 5 f7342 4 8611 1168 = true := by decide +kernel
theorem part7343 : scan (.fork 59 deck) 1 7 5 f7343 4 9611 1169 = true := by decide +kernel
theorem part7344 : scan (.fork 59 deck) 1 7 5 f7344 4 10611 1170 = true := by decide +kernel
theorem part7346 : scan (.fork 59 deck) 1 7 5 f7346 4 12611 1172 = true := by decide +kernel
theorem part7348 : scan (.fork 59 deck) 1 7 5 f7348 4 14611 1174 = true := by decide +kernel
theorem part7350 : scan (.fork 59 deck) 1 7 5 f7350 4 16611 1176 = true := by decide +kernel
theorem part386 : scan (.fork 59 deck) 1 7 6 f386 3 611 116 = true := by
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
    · exact part7341
  · apply takeCell
    · decide +kernel
    · exact part7342
  · apply takeCell
    · decide +kernel
    · exact part7343
  · apply takeCell
    · decide +kernel
    · exact part7344
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7346
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7348
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7350
  · decide +kernel
  · decide +kernel

theorem part387 : scan (.fork 59 deck) 1 7 6 f387 3 711 117 = true := by decide +kernel
theorem part388 : scan (.fork 59 deck) 1 7 6 f388 3 811 118 = true := by decide +kernel
theorem part390 : scan (.fork 59 deck) 1 7 6 f390 3 1011 120 = true := by decide +kernel
theorem part20 : scan (.fork 59 deck) 1 7 7 f20 2 11 11 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part388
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

theorem part400 : scan (.fork 59 deck) 1 7 6 f400 3 121 121 = true := by decide +kernel
theorem part7619 : scan (.fork 59 deck) 1 7 5 f7619 4 221 1220 = true := by decide +kernel
theorem part7620 : scan (.fork 59 deck) 1 7 5 f7620 4 1221 1221 = true := by decide +kernel
theorem part7621 : scan (.fork 59 deck) 1 7 5 f7621 4 2221 1222 = true := by decide +kernel
theorem part7622 : scan (.fork 59 deck) 1 7 5 f7622 4 3221 1223 = true := by decide +kernel
theorem part7623 : scan (.fork 59 deck) 1 7 5 f7623 4 4221 1224 = true := by decide +kernel
theorem part7624 : scan (.fork 59 deck) 1 7 5 f7624 4 5221 1225 = true := by decide +kernel
theorem part7628 : scan (.fork 59 deck) 1 7 5 f7628 4 9221 1229 = true := by decide +kernel
theorem part7629 : scan (.fork 59 deck) 1 7 5 f7629 4 10221 1230 = true := by decide +kernel
theorem part401 : scan (.fork 59 deck) 1 7 6 f401 3 221 122 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part7619
  · apply takeCell
    · decide +kernel
    · exact part7620
  · apply takeCell
    · decide +kernel
    · exact part7621
  · apply takeCell
    · decide +kernel
    · exact part7622
  · apply takeCell
    · decide +kernel
    · exact part7623
  · apply takeCell
    · decide +kernel
    · exact part7624
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7628
  · apply takeCell
    · decide +kernel
    · exact part7629
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7639 : scan (.fork 59 deck) 1 7 5 f7639 4 1321 1231 = true := by decide +kernel
theorem part7640 : scan (.fork 59 deck) 1 7 5 f7640 4 2321 1232 = true := by decide +kernel
theorem part7641 : scan (.fork 59 deck) 1 7 5 f7641 4 3321 1233 = true := by decide +kernel
theorem part7642 : scan (.fork 59 deck) 1 7 5 f7642 4 4321 1234 = true := by decide +kernel
theorem part7643 : scan (.fork 59 deck) 1 7 5 f7643 4 5321 1235 = true := by decide +kernel
theorem part7644 : scan (.fork 59 deck) 1 7 5 f7644 4 6321 1236 = true := by decide +kernel
theorem part7646 : scan (.fork 59 deck) 1 7 5 f7646 4 8321 1238 = true := by decide +kernel
theorem part7647 : scan (.fork 59 deck) 1 7 5 f7647 4 9321 1239 = true := by decide +kernel
theorem part7648 : scan (.fork 59 deck) 1 7 5 f7648 4 10321 1240 = true := by decide +kernel
theorem part402 : scan (.fork 59 deck) 1 7 6 f402 3 321 123 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7639
  · apply takeCell
    · decide +kernel
    · exact part7640
  · apply takeCell
    · decide +kernel
    · exact part7641
  · apply takeCell
    · decide +kernel
    · exact part7642
  · apply takeCell
    · decide +kernel
    · exact part7643
  · apply takeCell
    · decide +kernel
    · exact part7644
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7646
  · apply takeCell
    · decide +kernel
    · exact part7647
  · apply takeCell
    · decide +kernel
    · exact part7648
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7660 : scan (.fork 59 deck) 1 7 5 f7660 4 3421 1243 = true := by decide +kernel
theorem part7661 : scan (.fork 59 deck) 1 7 5 f7661 4 4421 1244 = true := by decide +kernel
theorem part7662 : scan (.fork 59 deck) 1 7 5 f7662 4 5421 1245 = true := by decide +kernel
theorem part7663 : scan (.fork 59 deck) 1 7 5 f7663 4 6421 1246 = true := by decide +kernel
theorem part7664 : scan (.fork 59 deck) 1 7 5 f7664 4 7421 1247 = true := by decide +kernel
theorem part7665 : scan (.fork 59 deck) 1 7 5 f7665 4 8421 1248 = true := by decide +kernel
theorem part7666 : scan (.fork 59 deck) 1 7 5 f7666 4 9421 1249 = true := by decide +kernel
theorem part7667 : scan (.fork 59 deck) 1 7 5 f7667 4 10421 1250 = true := by decide +kernel
theorem part7669 : scan (.fork 59 deck) 1 7 5 f7669 4 12421 1252 = true := by decide +kernel
theorem part7670 : scan (.fork 59 deck) 1 7 5 f7670 4 13421 1253 = true := by decide +kernel
theorem part403 : scan (.fork 59 deck) 1 7 6 f403 3 421 124 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7660
  · apply takeCell
    · decide +kernel
    · exact part7661
  · apply takeCell
    · decide +kernel
    · exact part7662
  · apply takeCell
    · decide +kernel
    · exact part7663
  · apply takeCell
    · decide +kernel
    · exact part7664
  · apply takeCell
    · decide +kernel
    · exact part7665
  · apply takeCell
    · decide +kernel
    · exact part7666
  · apply takeCell
    · decide +kernel
    · exact part7667
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7669
  · apply takeCell
    · decide +kernel
    · exact part7670
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7680 : scan (.fork 59 deck) 1 7 5 f7680 4 4521 1254 = true := by decide +kernel
theorem part7681 : scan (.fork 59 deck) 1 7 5 f7681 4 5521 1255 = true := by decide +kernel
theorem part7682 : scan (.fork 59 deck) 1 7 5 f7682 4 6521 1256 = true := by decide +kernel
theorem part7683 : scan (.fork 59 deck) 1 7 5 f7683 4 7521 1257 = true := by decide +kernel
theorem part7686 : scan (.fork 59 deck) 1 7 5 f7686 4 10521 1260 = true := by decide +kernel
theorem part7687 : scan (.fork 59 deck) 1 7 5 f7687 4 11521 1261 = true := by decide +kernel
theorem part404 : scan (.fork 59 deck) 1 7 6 f404 3 521 125 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7680
  · apply takeCell
    · decide +kernel
    · exact part7681
  · apply takeCell
    · decide +kernel
    · exact part7682
  · apply takeCell
    · decide +kernel
    · exact part7683
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7686
  · apply takeCell
    · decide +kernel
    · exact part7687
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part405 : scan (.fork 59 deck) 1 7 6 f405 3 621 126 = true := by decide +kernel
theorem part7720 : scan (.fork 59 deck) 1 7 5 f7720 4 6721 1276 = true := by decide +kernel
theorem part7721 : scan (.fork 59 deck) 1 7 5 f7721 4 7721 1277 = true := by decide +kernel
theorem part7722 : scan (.fork 59 deck) 1 7 5 f7722 4 8721 1278 = true := by decide +kernel
theorem part7723 : scan (.fork 59 deck) 1 7 5 f7723 4 9721 1279 = true := by decide +kernel
theorem part7724 : scan (.fork 59 deck) 1 7 5 f7724 4 10721 1280 = true := by decide +kernel
theorem part7725 : scan (.fork 59 deck) 1 7 5 f7725 4 11721 1281 = true := by decide +kernel
theorem part7726 : scan (.fork 59 deck) 1 7 5 f7726 4 12721 1282 = true := by decide +kernel
theorem part7727 : scan (.fork 59 deck) 1 7 5 f7727 4 13721 1283 = true := by decide +kernel
theorem part7728 : scan (.fork 59 deck) 1 7 5 f7728 4 14721 1284 = true := by decide +kernel
theorem part7729 : scan (.fork 59 deck) 1 7 5 f7729 4 15721 1285 = true := by decide +kernel
theorem part7730 : scan (.fork 59 deck) 1 7 5 f7730 4 16721 1286 = true := by decide +kernel
theorem part406 : scan (.fork 59 deck) 1 7 6 f406 3 721 127 = true := by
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
    · exact part7720
  · apply takeCell
    · decide +kernel
    · exact part7721
  · apply takeCell
    · decide +kernel
    · exact part7722
  · apply takeCell
    · decide +kernel
    · exact part7723
  · apply takeCell
    · decide +kernel
    · exact part7724
  · apply takeCell
    · decide +kernel
    · exact part7725
  · apply takeCell
    · decide +kernel
    · exact part7726
  · apply takeCell
    · decide +kernel
    · exact part7727
  · apply takeCell
    · decide +kernel
    · exact part7728
  · apply takeCell
    · decide +kernel
    · exact part7729
  · apply takeCell
    · decide +kernel
    · exact part7730
  · decide +kernel
  · decide +kernel

theorem part7740 : scan (.fork 59 deck) 1 7 5 f7740 4 7821 1287 = true := by decide +kernel
theorem part7741 : scan (.fork 59 deck) 1 7 5 f7741 4 8821 1288 = true := by decide +kernel
theorem part7742 : scan (.fork 59 deck) 1 7 5 f7742 4 9821 1289 = true := by decide +kernel
theorem part7743 : scan (.fork 59 deck) 1 7 5 f7743 4 10821 1290 = true := by decide +kernel
theorem part7746 : scan (.fork 59 deck) 1 7 5 f7746 4 13821 1293 = true := by decide +kernel
theorem part7747 : scan (.fork 59 deck) 1 7 5 f7747 4 14821 1294 = true := by decide +kernel
theorem part7748 : scan (.fork 59 deck) 1 7 5 f7748 4 15821 1295 = true := by decide +kernel
theorem part7749 : scan (.fork 59 deck) 1 7 5 f7749 4 16821 1296 = true := by decide +kernel
theorem part7750 : scan (.fork 59 deck) 1 7 5 f7750 4 17821 1297 = true := by decide +kernel
theorem part407 : scan (.fork 59 deck) 1 7 6 f407 3 821 128 = true := by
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
    · exact part7740
  · apply takeCell
    · decide +kernel
    · exact part7741
  · apply takeCell
    · decide +kernel
    · exact part7742
  · apply takeCell
    · decide +kernel
    · exact part7743
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7746
  · apply takeCell
    · decide +kernel
    · exact part7747
  · apply takeCell
    · decide +kernel
    · exact part7748
  · apply takeCell
    · decide +kernel
    · exact part7749
  · apply takeCell
    · decide +kernel
    · exact part7750
  · decide +kernel

theorem part7760 : scan (.fork 59 deck) 1 7 5 f7760 4 8921 1298 = true := by decide +kernel
theorem part7761 : scan (.fork 59 deck) 1 7 5 f7761 4 9921 1299 = true := by decide +kernel
theorem part7762 : scan (.fork 59 deck) 1 7 5 f7762 4 10921 1300 = true := by decide +kernel
theorem part7763 : scan (.fork 59 deck) 1 7 5 f7763 4 11921 1301 = true := by decide +kernel
theorem part7764 : scan (.fork 59 deck) 1 7 5 f7764 4 12921 1302 = true := by decide +kernel
theorem part7765 : scan (.fork 59 deck) 1 7 5 f7765 4 13921 1303 = true := by decide +kernel
theorem part7766 : scan (.fork 59 deck) 1 7 5 f7766 4 14921 1304 = true := by decide +kernel
theorem part7767 : scan (.fork 59 deck) 1 7 5 f7767 4 15921 1305 = true := by decide +kernel
theorem part7768 : scan (.fork 59 deck) 1 7 5 f7768 4 16921 1306 = true := by decide +kernel
theorem part7769 : scan (.fork 59 deck) 1 7 5 f7769 4 17921 1307 = true := by decide +kernel
theorem part7770 : scan (.fork 59 deck) 1 7 5 f7770 4 18921 1308 = true := by decide +kernel
theorem part408 : scan (.fork 59 deck) 1 7 6 f408 3 921 129 = true := by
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
    · exact part7760
  · apply takeCell
    · decide +kernel
    · exact part7761
  · apply takeCell
    · decide +kernel
    · exact part7762
  · apply takeCell
    · decide +kernel
    · exact part7763
  · apply takeCell
    · decide +kernel
    · exact part7764
  · apply takeCell
    · decide +kernel
    · exact part7765
  · apply takeCell
    · decide +kernel
    · exact part7766
  · apply takeCell
    · decide +kernel
    · exact part7767
  · apply takeCell
    · decide +kernel
    · exact part7768
  · apply takeCell
    · decide +kernel
    · exact part7769
  · apply takeCell
    · decide +kernel
    · exact part7770

theorem part409 : scan (.fork 59 deck) 1 7 6 f409 3 1021 130 = true := by decide +kernel
theorem part7790 : scan (.fork 59 deck) 1 7 5 f7790 4 1121 1310 = true := by decide +kernel
theorem part7791 : scan (.fork 59 deck) 1 7 5 f7791 4 2121 1311 = true := by decide +kernel
theorem part7792 : scan (.fork 59 deck) 1 7 5 f7792 4 3121 1312 = true := by decide +kernel
theorem part7793 : scan (.fork 59 deck) 1 7 5 f7793 4 4121 1313 = true := by decide +kernel
theorem part7794 : scan (.fork 59 deck) 1 7 5 f7794 4 5121 1314 = true := by decide +kernel
theorem part410 : scan (.fork 59 deck) 1 7 6 f410 3 1121 131 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part7790
  · apply takeCell
    · decide +kernel
    · exact part7791
  · apply takeCell
    · decide +kernel
    · exact part7792
  · apply takeCell
    · decide +kernel
    · exact part7793
  · apply takeCell
    · decide +kernel
    · exact part7794
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part21 : scan (.fork 59 deck) 1 7 7 f21 2 21 12 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part400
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

theorem part7970 : scan (.fork 59 deck) 1 7 5 f7970 4 9131 1319 = true := by decide +kernel
theorem part7971 : scan (.fork 59 deck) 1 7 5 f7971 4 10131 1320 = true := by decide +kernel
theorem part7972 : scan (.fork 59 deck) 1 7 5 f7972 4 11131 1321 = true := by decide +kernel
theorem part7973 : scan (.fork 59 deck) 1 7 5 f7973 4 12131 1322 = true := by decide +kernel
theorem part7975 : scan (.fork 59 deck) 1 7 5 f7975 4 14131 1324 = true := by decide +kernel
theorem part7977 : scan (.fork 59 deck) 1 7 5 f7977 4 16131 1326 = true := by decide +kernel
theorem part7978 : scan (.fork 59 deck) 1 7 5 f7978 4 17131 1327 = true := by decide +kernel
theorem part7979 : scan (.fork 59 deck) 1 7 5 f7979 4 18131 1328 = true := by decide +kernel
theorem part419 : scan (.fork 59 deck) 1 7 6 f419 3 131 131 = true := by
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
    · exact part7970
  · apply takeCell
    · decide +kernel
    · exact part7971
  · apply takeCell
    · decide +kernel
    · exact part7972
  · apply takeCell
    · decide +kernel
    · exact part7973
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7975
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part7977
  · apply takeCell
    · decide +kernel
    · exact part7978
  · apply takeCell
    · decide +kernel
    · exact part7979

theorem part7980 : scan (.fork 59 deck) 1 7 5 f7980 4 231 1320 = true := by decide +kernel
theorem part151640 : scan (.fork 59 deck) 1 7 4 f151640 5 11231 13211 = true := by decide +kernel
theorem part151641 : scan (.fork 59 deck) 1 7 4 f151641 5 21231 13212 = true := by decide +kernel
theorem part151642 : scan (.fork 59 deck) 1 7 4 f151642 5 31231 13213 = true := by decide +kernel
theorem part151643 : scan (.fork 59 deck) 1 7 4 f151643 5 41231 13214 = true := by decide +kernel
theorem part7981 : scan (.fork 59 deck) 1 7 5 f7981 4 1231 1321 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part151640
  · apply takeCell
    · decide +kernel
    · exact part151641
  · apply takeCell
    · decide +kernel
    · exact part151642
  · apply takeCell
    · decide +kernel
    · exact part151643
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7982 : scan (.fork 59 deck) 1 7 5 f7982 4 2231 1322 = true := by decide +kernel
theorem part7983 : scan (.fork 59 deck) 1 7 5 f7983 4 3231 1323 = true := by decide +kernel
theorem part7984 : scan (.fork 59 deck) 1 7 5 f7984 4 4231 1324 = true := by decide +kernel
theorem part7985 : scan (.fork 59 deck) 1 7 5 f7985 4 5231 1325 = true := by decide +kernel
theorem part7986 : scan (.fork 59 deck) 1 7 5 f7986 4 6231 1326 = true := by decide +kernel
theorem part7987 : scan (.fork 59 deck) 1 7 5 f7987 4 7231 1327 = true := by decide +kernel
theorem part7988 : scan (.fork 59 deck) 1 7 5 f7988 4 8231 1328 = true := by decide +kernel
theorem part7989 : scan (.fork 59 deck) 1 7 5 f7989 4 9231 1329 = true := by decide +kernel
theorem part420 : scan (.fork 59 deck) 1 7 6 f420 3 231 132 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part7985
  · apply takeCell
    · decide +kernel
    · exact part7986
  · apply takeCell
    · decide +kernel
    · exact part7987
  · apply takeCell
    · decide +kernel
    · exact part7988
  · apply takeCell
    · decide +kernel
    · exact part7989
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part7999 : scan (.fork 59 deck) 1 7 5 f7999 4 331 1330 = true := by decide +kernel
theorem part8000 : scan (.fork 59 deck) 1 7 5 f8000 4 1331 1331 = true := by decide +kernel
theorem part8001 : scan (.fork 59 deck) 1 7 5 f8001 4 2331 1332 = true := by decide +kernel
theorem part152040 : scan (.fork 59 deck) 1 7 4 f152040 5 23331 13332 = true := by decide +kernel
theorem part152041 : scan (.fork 59 deck) 1 7 4 f152041 5 33331 13333 = true := by decide +kernel
theorem part152042 : scan (.fork 59 deck) 1 7 4 f152042 5 43331 13334 = true := by decide +kernel
theorem part152043 : scan (.fork 59 deck) 1 7 4 f152043 5 53331 13335 = true := by decide +kernel
theorem part152050 : scan (.fork 59 deck) 1 7 4 f152050 5 123331 13342 = true := by decide +kernel
theorem part8002 : scan (.fork 59 deck) 1 7 5 f8002 4 3331 1333 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part152040
  · apply takeCell
    · decide +kernel
    · exact part152041
  · apply takeCell
    · decide +kernel
    · exact part152042
  · apply takeCell
    · decide +kernel
    · exact part152043
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part152050
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8003 : scan (.fork 59 deck) 1 7 5 f8003 4 4331 1334 = true := by decide +kernel
theorem part8004 : scan (.fork 59 deck) 1 7 5 f8004 4 5331 1335 = true := by decide +kernel
theorem part8005 : scan (.fork 59 deck) 1 7 5 f8005 4 6331 1336 = true := by decide +kernel
theorem part8006 : scan (.fork 59 deck) 1 7 5 f8006 4 7331 1337 = true := by decide +kernel
theorem part8007 : scan (.fork 59 deck) 1 7 5 f8007 4 8331 1338 = true := by decide +kernel
theorem part8008 : scan (.fork 59 deck) 1 7 5 f8008 4 9331 1339 = true := by decide +kernel
theorem part152180 : scan (.fork 59 deck) 1 7 4 f152180 5 100331 13409 = true := by decide +kernel
theorem part152181 : scan (.fork 59 deck) 1 7 4 f152181 5 110331 13410 = true := by decide +kernel
theorem part152182 : scan (.fork 59 deck) 1 7 4 f152182 5 120331 13411 = true := by decide +kernel
theorem part152183 : scan (.fork 59 deck) 1 7 4 f152183 5 130331 13412 = true := by decide +kernel
theorem part152188 : scan (.fork 59 deck) 1 7 4 f152188 5 180331 13417 = true := by decide +kernel
theorem part152189 : scan (.fork 59 deck) 1 7 4 f152189 5 190331 13418 = true := by decide +kernel
theorem part8009 : scan (.fork 59 deck) 1 7 5 f8009 4 10331 1340 = true := by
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
    · exact part152180
  · apply takeCell
    · decide +kernel
    · exact part152181
  · apply takeCell
    · decide +kernel
    · exact part152182
  · apply takeCell
    · decide +kernel
    · exact part152183
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part152188
  · apply takeCell
    · decide +kernel
    · exact part152189

theorem part8010 : scan (.fork 59 deck) 1 7 5 f8010 4 11331 1341 = true := by decide +kernel
theorem part421 : scan (.fork 59 deck) 1 7 6 f421 3 331 133 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part8003
  · apply takeCell
    · decide +kernel
    · exact part8004
  · apply takeCell
    · decide +kernel
    · exact part8005
  · apply takeCell
    · decide +kernel
    · exact part8006
  · apply takeCell
    · decide +kernel
    · exact part8007
  · apply takeCell
    · decide +kernel
    · exact part8008
  · apply takeCell
    · decide +kernel
    · exact part8009
  · apply takeCell
    · decide +kernel
    · exact part8010
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8019 : scan (.fork 59 deck) 1 7 5 f8019 4 1431 1341 = true := by decide +kernel
theorem part8020 : scan (.fork 59 deck) 1 7 5 f8020 4 2431 1342 = true := by decide +kernel
theorem part8021 : scan (.fork 59 deck) 1 7 5 f8021 4 3431 1343 = true := by decide +kernel
theorem part8022 : scan (.fork 59 deck) 1 7 5 f8022 4 4431 1344 = true := by decide +kernel
theorem part8023 : scan (.fork 59 deck) 1 7 5 f8023 4 5431 1345 = true := by decide +kernel
theorem part152460 : scan (.fork 59 deck) 1 7 4 f152460 5 46431 13464 = true := by decide +kernel
theorem part152461 : scan (.fork 59 deck) 1 7 4 f152461 5 56431 13465 = true := by decide +kernel
theorem part152462 : scan (.fork 59 deck) 1 7 4 f152462 5 66431 13466 = true := by decide +kernel
theorem part152463 : scan (.fork 59 deck) 1 7 4 f152463 5 76431 13467 = true := by decide +kernel
theorem part152464 : scan (.fork 59 deck) 1 7 4 f152464 5 86431 13468 = true := by decide +kernel
theorem part152465 : scan (.fork 59 deck) 1 7 4 f152465 5 96431 13469 = true := by decide +kernel
theorem part8024 : scan (.fork 59 deck) 1 7 5 f8024 4 6431 1346 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part152460
  · apply takeCell
    · decide +kernel
    · exact part152461
  · apply takeCell
    · decide +kernel
    · exact part152462
  · apply takeCell
    · decide +kernel
    · exact part152463
  · apply takeCell
    · decide +kernel
    · exact part152464
  · apply takeCell
    · decide +kernel
    · exact part152465
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8025 : scan (.fork 59 deck) 1 7 5 f8025 4 7431 1347 = true := by decide +kernel
theorem part8026 : scan (.fork 59 deck) 1 7 5 f8026 4 8431 1348 = true := by decide +kernel
theorem part8027 : scan (.fork 59 deck) 1 7 5 f8027 4 9431 1349 = true := by decide +kernel
theorem part8028 : scan (.fork 59 deck) 1 7 5 f8028 4 10431 1350 = true := by decide +kernel
theorem part8029 : scan (.fork 59 deck) 1 7 5 f8029 4 11431 1351 = true := by decide +kernel
theorem part8030 : scan (.fork 59 deck) 1 7 5 f8030 4 12431 1352 = true := by decide +kernel
theorem part422 : scan (.fork 59 deck) 1 7 6 f422 3 431 134 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8019
  · apply takeCell
    · decide +kernel
    · exact part8020
  · apply takeCell
    · decide +kernel
    · exact part8021
  · apply takeCell
    · decide +kernel
    · exact part8022
  · apply takeCell
    · decide +kernel
    · exact part8023
  · apply takeCell
    · decide +kernel
    · exact part8024
  · apply takeCell
    · decide +kernel
    · exact part8025
  · apply takeCell
    · decide +kernel
    · exact part8026
  · apply takeCell
    · decide +kernel
    · exact part8027
  · apply takeCell
    · decide +kernel
    · exact part8028
  · apply takeCell
    · decide +kernel
    · exact part8029
  · apply takeCell
    · decide +kernel
    · exact part8030
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8039 : scan (.fork 59 deck) 1 7 5 f8039 4 2531 1352 = true := by decide +kernel
theorem part152760 : scan (.fork 59 deck) 1 7 4 f152760 5 3531 13530 = true := by decide +kernel
theorem part152763 : scan (.fork 59 deck) 1 7 4 f152763 5 33531 13533 = true := by decide +kernel
theorem part152765 : scan (.fork 59 deck) 1 7 4 f152765 5 53531 13535 = true := by decide +kernel
theorem part152766 : scan (.fork 59 deck) 1 7 4 f152766 5 63531 13536 = true := by decide +kernel
theorem part152767 : scan (.fork 59 deck) 1 7 4 f152767 5 73531 13537 = true := by decide +kernel
theorem part152768 : scan (.fork 59 deck) 1 7 4 f152768 5 83531 13538 = true := by decide +kernel
theorem part8040 : scan (.fork 59 deck) 1 7 5 f8040 4 3531 1353 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part152760
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part152763
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part152765
  · apply takeCell
    · decide +kernel
    · exact part152766
  · apply takeCell
    · decide +kernel
    · exact part152767
  · apply takeCell
    · decide +kernel
    · exact part152768
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8041 : scan (.fork 59 deck) 1 7 5 f8041 4 4531 1354 = true := by decide +kernel
theorem part8042 : scan (.fork 59 deck) 1 7 5 f8042 4 5531 1355 = true := by decide +kernel
theorem part8043 : scan (.fork 59 deck) 1 7 5 f8043 4 6531 1356 = true := by decide +kernel
theorem part152840 : scan (.fork 59 deck) 1 7 4 f152840 5 47531 13574 = true := by decide +kernel
theorem part152841 : scan (.fork 59 deck) 1 7 4 f152841 5 57531 13575 = true := by decide +kernel
theorem part152842 : scan (.fork 59 deck) 1 7 4 f152842 5 67531 13576 = true := by decide +kernel
theorem part152843 : scan (.fork 59 deck) 1 7 4 f152843 5 77531 13577 = true := by decide +kernel
theorem part152844 : scan (.fork 59 deck) 1 7 4 f152844 5 87531 13578 = true := by decide +kernel
theorem part152845 : scan (.fork 59 deck) 1 7 4 f152845 5 97531 13579 = true := by decide +kernel
theorem part152846 : scan (.fork 59 deck) 1 7 4 f152846 5 107531 13580 = true := by decide +kernel
theorem part152848 : scan (.fork 59 deck) 1 7 4 f152848 5 127531 13582 = true := by decide +kernel
theorem part8044 : scan (.fork 59 deck) 1 7 5 f8044 4 7531 1357 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part152840
  · apply takeCell
    · decide +kernel
    · exact part152841
  · apply takeCell
    · decide +kernel
    · exact part152842
  · apply takeCell
    · decide +kernel
    · exact part152843
  · apply takeCell
    · decide +kernel
    · exact part152844
  · apply takeCell
    · decide +kernel
    · exact part152845
  · apply takeCell
    · decide +kernel
    · exact part152846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part152848
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8045 : scan (.fork 59 deck) 1 7 5 f8045 4 8531 1358 = true := by decide +kernel
theorem part8046 : scan (.fork 59 deck) 1 7 5 f8046 4 9531 1359 = true := by decide +kernel
theorem part8047 : scan (.fork 59 deck) 1 7 5 f8047 4 10531 1360 = true := by decide +kernel
theorem part8048 : scan (.fork 59 deck) 1 7 5 f8048 4 11531 1361 = true := by decide +kernel
theorem part8049 : scan (.fork 59 deck) 1 7 5 f8049 4 12531 1362 = true := by decide +kernel
theorem part8050 : scan (.fork 59 deck) 1 7 5 f8050 4 13531 1363 = true := by decide +kernel
theorem part423 : scan (.fork 59 deck) 1 7 6 f423 3 531 135 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8039
  · apply takeCell
    · decide +kernel
    · exact part8040
  · apply takeCell
    · decide +kernel
    · exact part8041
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
  · apply takeCell
    · decide +kernel
    · exact part8048
  · apply takeCell
    · decide +kernel
    · exact part8049
  · apply takeCell
    · decide +kernel
    · exact part8050
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8060 : scan (.fork 59 deck) 1 7 5 f8060 4 4631 1364 = true := by decide +kernel
theorem part8061 : scan (.fork 59 deck) 1 7 5 f8061 4 5631 1365 = true := by decide +kernel
theorem part8062 : scan (.fork 59 deck) 1 7 5 f8062 4 6631 1366 = true := by decide +kernel
theorem part153201 : scan (.fork 59 deck) 1 7 4 f153201 5 47631 13674 = true := by decide +kernel
theorem part153202 : scan (.fork 59 deck) 1 7 4 f153202 5 57631 13675 = true := by decide +kernel
theorem part153203 : scan (.fork 59 deck) 1 7 4 f153203 5 67631 13676 = true := by decide +kernel
theorem part153204 : scan (.fork 59 deck) 1 7 4 f153204 5 77631 13677 = true := by decide +kernel
theorem part8063 : scan (.fork 59 deck) 1 7 5 f8063 4 7631 1367 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153201
  · apply takeCell
    · decide +kernel
    · exact part153202
  · apply takeCell
    · decide +kernel
    · exact part153203
  · apply takeCell
    · decide +kernel
    · exact part153204
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part153220 : scan (.fork 59 deck) 1 7 4 f153220 5 48631 13684 = true := by decide +kernel
theorem part153221 : scan (.fork 59 deck) 1 7 4 f153221 5 58631 13685 = true := by decide +kernel
theorem part153222 : scan (.fork 59 deck) 1 7 4 f153222 5 68631 13686 = true := by decide +kernel
theorem part153223 : scan (.fork 59 deck) 1 7 4 f153223 5 78631 13687 = true := by decide +kernel
theorem part153224 : scan (.fork 59 deck) 1 7 4 f153224 5 88631 13688 = true := by decide +kernel
theorem part153228 : scan (.fork 59 deck) 1 7 4 f153228 5 128631 13692 = true := by decide +kernel
theorem part8064 : scan (.fork 59 deck) 1 7 5 f8064 4 8631 1368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153220
  · apply takeCell
    · decide +kernel
    · exact part153221
  · apply takeCell
    · decide +kernel
    · exact part153222
  · apply takeCell
    · decide +kernel
    · exact part153223
  · apply takeCell
    · decide +kernel
    · exact part153224
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153228
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8065 : scan (.fork 59 deck) 1 7 5 f8065 4 9631 1369 = true := by decide +kernel
theorem part8066 : scan (.fork 59 deck) 1 7 5 f8066 4 10631 1370 = true := by decide +kernel
theorem part8067 : scan (.fork 59 deck) 1 7 5 f8067 4 11631 1371 = true := by decide +kernel
theorem part8068 : scan (.fork 59 deck) 1 7 5 f8068 4 12631 1372 = true := by decide +kernel
theorem part424 : scan (.fork 59 deck) 1 7 6 f424 3 631 136 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8060
  · apply takeCell
    · decide +kernel
    · exact part8061
  · apply takeCell
    · decide +kernel
    · exact part8062
  · apply takeCell
    · decide +kernel
    · exact part8063
  · apply takeCell
    · decide +kernel
    · exact part8064
  · apply takeCell
    · decide +kernel
    · exact part8065
  · apply takeCell
    · decide +kernel
    · exact part8066
  · apply takeCell
    · decide +kernel
    · exact part8067
  · apply takeCell
    · decide +kernel
    · exact part8068
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part153521 : scan (.fork 59 deck) 1 7 4 f153521 5 15731 13751 = true := by decide +kernel
theorem part153522 : scan (.fork 59 deck) 1 7 4 f153522 5 25731 13752 = true := by decide +kernel
theorem part153523 : scan (.fork 59 deck) 1 7 4 f153523 5 35731 13753 = true := by decide +kernel
theorem part153524 : scan (.fork 59 deck) 1 7 4 f153524 5 45731 13754 = true := by decide +kernel
theorem part153525 : scan (.fork 59 deck) 1 7 4 f153525 5 55731 13755 = true := by decide +kernel
theorem part8080 : scan (.fork 59 deck) 1 7 5 f8080 4 5731 1375 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153521
  · apply takeCell
    · decide +kernel
    · exact part153522
  · apply takeCell
    · decide +kernel
    · exact part153523
  · apply takeCell
    · decide +kernel
    · exact part153524
  · apply takeCell
    · decide +kernel
    · exact part153525
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8081 : scan (.fork 59 deck) 1 7 5 f8081 4 6731 1376 = true := by decide +kernel
theorem part153560 : scan (.fork 59 deck) 1 7 4 f153560 5 27731 13772 = true := by decide +kernel
theorem part153561 : scan (.fork 59 deck) 1 7 4 f153561 5 37731 13773 = true := by decide +kernel
theorem part153562 : scan (.fork 59 deck) 1 7 4 f153562 5 47731 13774 = true := by decide +kernel
theorem part153563 : scan (.fork 59 deck) 1 7 4 f153563 5 57731 13775 = true := by decide +kernel
theorem part153565 : scan (.fork 59 deck) 1 7 4 f153565 5 77731 13777 = true := by decide +kernel
theorem part8082 : scan (.fork 59 deck) 1 7 5 f8082 4 7731 1377 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153560
  · apply takeCell
    · decide +kernel
    · exact part153561
  · apply takeCell
    · decide +kernel
    · exact part153562
  · apply takeCell
    · decide +kernel
    · exact part153563
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153565
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part153580 : scan (.fork 59 deck) 1 7 4 f153580 5 38731 13783 = true := by decide +kernel
theorem part153581 : scan (.fork 59 deck) 1 7 4 f153581 5 48731 13784 = true := by decide +kernel
theorem part153582 : scan (.fork 59 deck) 1 7 4 f153582 5 58731 13785 = true := by decide +kernel
theorem part153583 : scan (.fork 59 deck) 1 7 4 f153583 5 68731 13786 = true := by decide +kernel
theorem part153584 : scan (.fork 59 deck) 1 7 4 f153584 5 78731 13787 = true := by decide +kernel
theorem part153585 : scan (.fork 59 deck) 1 7 4 f153585 5 88731 13788 = true := by decide +kernel
theorem part153586 : scan (.fork 59 deck) 1 7 4 f153586 5 98731 13789 = true := by decide +kernel
theorem part153587 : scan (.fork 59 deck) 1 7 4 f153587 5 108731 13790 = true := by decide +kernel
theorem part8083 : scan (.fork 59 deck) 1 7 5 f8083 4 8731 1378 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153580
  · apply takeCell
    · decide +kernel
    · exact part153581
  · apply takeCell
    · decide +kernel
    · exact part153582
  · apply takeCell
    · decide +kernel
    · exact part153583
  · apply takeCell
    · decide +kernel
    · exact part153584
  · apply takeCell
    · decide +kernel
    · exact part153585
  · apply takeCell
    · decide +kernel
    · exact part153586
  · apply takeCell
    · decide +kernel
    · exact part153587
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8084 : scan (.fork 59 deck) 1 7 5 f8084 4 9731 1379 = true := by decide +kernel
theorem part8085 : scan (.fork 59 deck) 1 7 5 f8085 4 10731 1380 = true := by decide +kernel
theorem part8086 : scan (.fork 59 deck) 1 7 5 f8086 4 11731 1381 = true := by decide +kernel
theorem part8087 : scan (.fork 59 deck) 1 7 5 f8087 4 12731 1382 = true := by decide +kernel
theorem part8088 : scan (.fork 59 deck) 1 7 5 f8088 4 13731 1383 = true := by decide +kernel
theorem part8089 : scan (.fork 59 deck) 1 7 5 f8089 4 14731 1384 = true := by decide +kernel
theorem part8090 : scan (.fork 59 deck) 1 7 5 f8090 4 15731 1385 = true := by decide +kernel
theorem part425 : scan (.fork 59 deck) 1 7 6 f425 3 731 137 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part8086
  · apply takeCell
    · decide +kernel
    · exact part8087
  · apply takeCell
    · decide +kernel
    · exact part8088
  · apply takeCell
    · decide +kernel
    · exact part8089
  · apply takeCell
    · decide +kernel
    · exact part8090
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8099 : scan (.fork 59 deck) 1 7 5 f8099 4 5831 1385 = true := by decide +kernel
theorem part8100 : scan (.fork 59 deck) 1 7 5 f8100 4 6831 1386 = true := by decide +kernel
theorem part8101 : scan (.fork 59 deck) 1 7 5 f8101 4 7831 1387 = true := by decide +kernel
theorem part153940 : scan (.fork 59 deck) 1 7 4 f153940 5 28831 13882 = true := by decide +kernel
theorem part153941 : scan (.fork 59 deck) 1 7 4 f153941 5 38831 13883 = true := by decide +kernel
theorem part153943 : scan (.fork 59 deck) 1 7 4 f153943 5 58831 13885 = true := by decide +kernel
theorem part153944 : scan (.fork 59 deck) 1 7 4 f153944 5 68831 13886 = true := by decide +kernel
theorem part153945 : scan (.fork 59 deck) 1 7 4 f153945 5 78831 13887 = true := by decide +kernel
theorem part153947 : scan (.fork 59 deck) 1 7 4 f153947 5 98831 13889 = true := by decide +kernel
theorem part8102 : scan (.fork 59 deck) 1 7 5 f8102 4 8831 1388 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153940
  · apply takeCell
    · decide +kernel
    · exact part153941
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153943
  · apply takeCell
    · decide +kernel
    · exact part153944
  · apply takeCell
    · decide +kernel
    · exact part153945
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part153947
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8103 : scan (.fork 59 deck) 1 7 5 f8103 4 9831 1389 = true := by decide +kernel
theorem part8104 : scan (.fork 59 deck) 1 7 5 f8104 4 10831 1390 = true := by decide +kernel
theorem part8106 : scan (.fork 59 deck) 1 7 5 f8106 4 12831 1392 = true := by decide +kernel
theorem part8107 : scan (.fork 59 deck) 1 7 5 f8107 4 13831 1393 = true := by decide +kernel
theorem part8108 : scan (.fork 59 deck) 1 7 5 f8108 4 14831 1394 = true := by decide +kernel
theorem part8109 : scan (.fork 59 deck) 1 7 5 f8109 4 15831 1395 = true := by decide +kernel
theorem part8110 : scan (.fork 59 deck) 1 7 5 f8110 4 16831 1396 = true := by decide +kernel
theorem part426 : scan (.fork 59 deck) 1 7 6 f426 3 831 138 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8099
  · apply takeCell
    · decide +kernel
    · exact part8100
  · apply takeCell
    · decide +kernel
    · exact part8101
  · apply takeCell
    · decide +kernel
    · exact part8102
  · apply takeCell
    · decide +kernel
    · exact part8103
  · apply takeCell
    · decide +kernel
    · exact part8104
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8106
  · apply takeCell
    · decide +kernel
    · exact part8107
  · apply takeCell
    · decide +kernel
    · exact part8108
  · apply takeCell
    · decide +kernel
    · exact part8109
  · apply takeCell
    · decide +kernel
    · exact part8110
  · decide +kernel
  · decide +kernel

theorem part8120 : scan (.fork 59 deck) 1 7 5 f8120 4 7931 1397 = true := by decide +kernel
theorem part8121 : scan (.fork 59 deck) 1 7 5 f8121 4 8931 1398 = true := by decide +kernel
theorem part8122 : scan (.fork 59 deck) 1 7 5 f8122 4 9931 1399 = true := by decide +kernel
theorem part8123 : scan (.fork 59 deck) 1 7 5 f8123 4 10931 1400 = true := by decide +kernel
theorem part8124 : scan (.fork 59 deck) 1 7 5 f8124 4 11931 1401 = true := by decide +kernel
theorem part8125 : scan (.fork 59 deck) 1 7 5 f8125 4 12931 1402 = true := by decide +kernel
theorem part8126 : scan (.fork 59 deck) 1 7 5 f8126 4 13931 1403 = true := by decide +kernel
theorem part8127 : scan (.fork 59 deck) 1 7 5 f8127 4 14931 1404 = true := by decide +kernel
theorem part8128 : scan (.fork 59 deck) 1 7 5 f8128 4 15931 1405 = true := by decide +kernel
theorem part8129 : scan (.fork 59 deck) 1 7 5 f8129 4 16931 1406 = true := by decide +kernel
theorem part427 : scan (.fork 59 deck) 1 7 6 f427 3 931 139 = true := by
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
    · exact part8120
  · apply takeCell
    · decide +kernel
    · exact part8121
  · apply takeCell
    · decide +kernel
    · exact part8122
  · apply takeCell
    · decide +kernel
    · exact part8123
  · apply takeCell
    · decide +kernel
    · exact part8124
  · apply takeCell
    · decide +kernel
    · exact part8125
  · apply takeCell
    · decide +kernel
    · exact part8126
  · apply takeCell
    · decide +kernel
    · exact part8127
  · apply takeCell
    · decide +kernel
    · exact part8128
  · apply takeCell
    · decide +kernel
    · exact part8129
  · decide +kernel
  · decide +kernel

theorem part8139 : scan (.fork 59 deck) 1 7 5 f8139 4 8031 1407 = true := by decide +kernel
theorem part8140 : scan (.fork 59 deck) 1 7 5 f8140 4 9031 1408 = true := by decide +kernel
theorem part8141 : scan (.fork 59 deck) 1 7 5 f8141 4 10031 1409 = true := by decide +kernel
theorem part8142 : scan (.fork 59 deck) 1 7 5 f8142 4 11031 1410 = true := by decide +kernel
theorem part8144 : scan (.fork 59 deck) 1 7 5 f8144 4 13031 1412 = true := by decide +kernel
theorem part8145 : scan (.fork 59 deck) 1 7 5 f8145 4 14031 1413 = true := by decide +kernel
theorem part8146 : scan (.fork 59 deck) 1 7 5 f8146 4 15031 1414 = true := by decide +kernel
theorem part8147 : scan (.fork 59 deck) 1 7 5 f8147 4 16031 1415 = true := by decide +kernel
theorem part8148 : scan (.fork 59 deck) 1 7 5 f8148 4 17031 1416 = true := by decide +kernel
theorem part8149 : scan (.fork 59 deck) 1 7 5 f8149 4 18031 1417 = true := by decide +kernel
theorem part428 : scan (.fork 59 deck) 1 7 6 f428 3 1031 140 = true := by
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
    · exact part8139
  · apply takeCell
    · decide +kernel
    · exact part8140
  · apply takeCell
    · decide +kernel
    · exact part8141
  · apply takeCell
    · decide +kernel
    · exact part8142
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8144
  · apply takeCell
    · decide +kernel
    · exact part8145
  · apply takeCell
    · decide +kernel
    · exact part8146
  · apply takeCell
    · decide +kernel
    · exact part8147
  · apply takeCell
    · decide +kernel
    · exact part8148
  · apply takeCell
    · decide +kernel
    · exact part8149
  · decide +kernel

theorem part429 : scan (.fork 59 deck) 1 7 6 f429 3 1131 141 = true := by decide +kernel
theorem part430 : scan (.fork 59 deck) 1 7 6 f430 3 1231 142 = true := by decide +kernel
theorem part22 : scan (.fork 59 deck) 1 7 7 f22 2 31 13 = true := by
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

theorem part439 : scan (.fork 59 deck) 1 7 6 f439 3 241 142 = true := by decide +kernel
theorem part8360 : scan (.fork 59 deck) 1 7 5 f8360 4 341 1430 = true := by decide +kernel
theorem part8361 : scan (.fork 59 deck) 1 7 5 f8361 4 1341 1431 = true := by decide +kernel
theorem part8363 : scan (.fork 59 deck) 1 7 5 f8363 4 3341 1433 = true := by decide +kernel
theorem part158920 : scan (.fork 59 deck) 1 7 4 f158920 5 44341 14344 = true := by decide +kernel
theorem part158922 : scan (.fork 59 deck) 1 7 4 f158922 5 64341 14346 = true := by decide +kernel
theorem part158923 : scan (.fork 59 deck) 1 7 4 f158923 5 74341 14347 = true := by decide +kernel
theorem part158924 : scan (.fork 59 deck) 1 7 4 f158924 5 84341 14348 = true := by decide +kernel
theorem part158925 : scan (.fork 59 deck) 1 7 4 f158925 5 94341 14349 = true := by decide +kernel
theorem part158926 : scan (.fork 59 deck) 1 7 4 f158926 5 104341 14350 = true := by decide +kernel
theorem part158927 : scan (.fork 59 deck) 1 7 4 f158927 5 114341 14351 = true := by decide +kernel
theorem part158928 : scan (.fork 59 deck) 1 7 4 f158928 5 124341 14352 = true := by decide +kernel
theorem part8364 : scan (.fork 59 deck) 1 7 5 f8364 4 4341 1434 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part158920
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part158922
  · apply takeCell
    · decide +kernel
    · exact part158923
  · apply takeCell
    · decide +kernel
    · exact part158924
  · apply takeCell
    · decide +kernel
    · exact part158925
  · apply takeCell
    · decide +kernel
    · exact part158926
  · apply takeCell
    · decide +kernel
    · exact part158927
  · apply takeCell
    · decide +kernel
    · exact part158928
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8365 : scan (.fork 59 deck) 1 7 5 f8365 4 5341 1435 = true := by decide +kernel
theorem part8366 : scan (.fork 59 deck) 1 7 5 f8366 4 6341 1436 = true := by decide +kernel
theorem part8369 : scan (.fork 59 deck) 1 7 5 f8369 4 9341 1439 = true := by decide +kernel
theorem part440 : scan (.fork 59 deck) 1 7 6 f440 3 341 143 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part8360
  · apply takeCell
    · decide +kernel
    · exact part8361
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8363
  · apply takeCell
    · decide +kernel
    · exact part8364
  · apply takeCell
    · decide +kernel
    · exact part8365
  · apply takeCell
    · decide +kernel
    · exact part8366
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8369
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8379 : scan (.fork 59 deck) 1 7 5 f8379 4 441 1440 = true := by decide +kernel
theorem part8380 : scan (.fork 59 deck) 1 7 5 f8380 4 1441 1441 = true := by decide +kernel
theorem part8381 : scan (.fork 59 deck) 1 7 5 f8381 4 2441 1442 = true := by decide +kernel
theorem part159259 : scan (.fork 59 deck) 1 7 4 f159259 5 13441 14431 = true := by decide +kernel
theorem part159260 : scan (.fork 59 deck) 1 7 4 f159260 5 23441 14432 = true := by decide +kernel
theorem part159261 : scan (.fork 59 deck) 1 7 4 f159261 5 33441 14433 = true := by decide +kernel
theorem part159262 : scan (.fork 59 deck) 1 7 4 f159262 5 43441 14434 = true := by decide +kernel
theorem part159263 : scan (.fork 59 deck) 1 7 4 f159263 5 53441 14435 = true := by decide +kernel
theorem part159268 : scan (.fork 59 deck) 1 7 4 f159268 5 103441 14440 = true := by decide +kernel
theorem part8382 : scan (.fork 59 deck) 1 7 5 f8382 4 3441 1443 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part159259
  · apply takeCell
    · decide +kernel
    · exact part159260
  · apply takeCell
    · decide +kernel
    · exact part159261
  · apply takeCell
    · decide +kernel
    · exact part159262
  · apply takeCell
    · decide +kernel
    · exact part159263
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part159268
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8383 : scan (.fork 59 deck) 1 7 5 f8383 4 4441 1444 = true := by decide +kernel
theorem part8384 : scan (.fork 59 deck) 1 7 5 f8384 4 5441 1445 = true := by decide +kernel
theorem part8385 : scan (.fork 59 deck) 1 7 5 f8385 4 6441 1446 = true := by decide +kernel
theorem part8386 : scan (.fork 59 deck) 1 7 5 f8386 4 7441 1447 = true := by decide +kernel
theorem part8387 : scan (.fork 59 deck) 1 7 5 f8387 4 8441 1448 = true := by decide +kernel
theorem part8388 : scan (.fork 59 deck) 1 7 5 f8388 4 9441 1449 = true := by decide +kernel
theorem part8389 : scan (.fork 59 deck) 1 7 5 f8389 4 10441 1450 = true := by decide +kernel
theorem part8390 : scan (.fork 59 deck) 1 7 5 f8390 4 11441 1451 = true := by decide +kernel
theorem part441 : scan (.fork 59 deck) 1 7 6 f441 3 441 144 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part8379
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
  · apply takeCell
    · decide +kernel
    · exact part8386
  · apply takeCell
    · decide +kernel
    · exact part8387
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

theorem part8399 : scan (.fork 59 deck) 1 7 5 f8399 4 1541 1451 = true := by decide +kernel
theorem part8400 : scan (.fork 59 deck) 1 7 5 f8400 4 2541 1452 = true := by decide +kernel
theorem part8401 : scan (.fork 59 deck) 1 7 5 f8401 4 3541 1453 = true := by decide +kernel
theorem part159641 : scan (.fork 59 deck) 1 7 4 f159641 5 34541 14543 = true := by decide +kernel
theorem part159642 : scan (.fork 59 deck) 1 7 4 f159642 5 44541 14544 = true := by decide +kernel
theorem part159643 : scan (.fork 59 deck) 1 7 4 f159643 5 54541 14545 = true := by decide +kernel
theorem part159645 : scan (.fork 59 deck) 1 7 4 f159645 5 74541 14547 = true := by decide +kernel
theorem part8402 : scan (.fork 59 deck) 1 7 5 f8402 4 4541 1454 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part159641
  · apply takeCell
    · decide +kernel
    · exact part159642
  · apply takeCell
    · decide +kernel
    · exact part159643
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part159645
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8403 : scan (.fork 59 deck) 1 7 5 f8403 4 5541 1455 = true := by decide +kernel
theorem part8404 : scan (.fork 59 deck) 1 7 5 f8404 4 6541 1456 = true := by decide +kernel
theorem part8405 : scan (.fork 59 deck) 1 7 5 f8405 4 7541 1457 = true := by decide +kernel
theorem part8406 : scan (.fork 59 deck) 1 7 5 f8406 4 8541 1458 = true := by decide +kernel
theorem part8407 : scan (.fork 59 deck) 1 7 5 f8407 4 9541 1459 = true := by decide +kernel
theorem part8408 : scan (.fork 59 deck) 1 7 5 f8408 4 10541 1460 = true := by decide +kernel
theorem part8409 : scan (.fork 59 deck) 1 7 5 f8409 4 11541 1461 = true := by decide +kernel
theorem part442 : scan (.fork 59 deck) 1 7 6 f442 3 541 145 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8399
  · apply takeCell
    · decide +kernel
    · exact part8400
  · apply takeCell
    · decide +kernel
    · exact part8401
  · apply takeCell
    · decide +kernel
    · exact part8402
  · apply takeCell
    · decide +kernel
    · exact part8403
  · apply takeCell
    · decide +kernel
    · exact part8404
  · apply takeCell
    · decide +kernel
    · exact part8405
  · apply takeCell
    · decide +kernel
    · exact part8406
  · apply takeCell
    · decide +kernel
    · exact part8407
  · apply takeCell
    · decide +kernel
    · exact part8408
  · apply takeCell
    · decide +kernel
    · exact part8409
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8419 : scan (.fork 59 deck) 1 7 5 f8419 4 2641 1462 = true := by decide +kernel
theorem part8420 : scan (.fork 59 deck) 1 7 5 f8420 4 3641 1463 = true := by decide +kernel
theorem part8421 : scan (.fork 59 deck) 1 7 5 f8421 4 4641 1464 = true := by decide +kernel
theorem part8422 : scan (.fork 59 deck) 1 7 5 f8422 4 5641 1465 = true := by decide +kernel
theorem part160039 : scan (.fork 59 deck) 1 7 4 f160039 5 26641 14662 = true := by decide +kernel
theorem part160040 : scan (.fork 59 deck) 1 7 4 f160040 5 36641 14663 = true := by decide +kernel
theorem part160041 : scan (.fork 59 deck) 1 7 4 f160041 5 46641 14664 = true := by decide +kernel
theorem part160042 : scan (.fork 59 deck) 1 7 4 f160042 5 56641 14665 = true := by decide +kernel
theorem part160043 : scan (.fork 59 deck) 1 7 4 f160043 5 66641 14666 = true := by decide +kernel
theorem part160044 : scan (.fork 59 deck) 1 7 4 f160044 5 76641 14667 = true := by decide +kernel
theorem part160045 : scan (.fork 59 deck) 1 7 4 f160045 5 86641 14668 = true := by decide +kernel
theorem part160046 : scan (.fork 59 deck) 1 7 4 f160046 5 96641 14669 = true := by decide +kernel
theorem part160048 : scan (.fork 59 deck) 1 7 4 f160048 5 116641 14671 = true := by decide +kernel
theorem part8423 : scan (.fork 59 deck) 1 7 5 f8423 4 6641 1466 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part160039
  · apply takeCell
    · decide +kernel
    · exact part160040
  · apply takeCell
    · decide +kernel
    · exact part160041
  · apply takeCell
    · decide +kernel
    · exact part160042
  · apply takeCell
    · decide +kernel
    · exact part160043
  · apply takeCell
    · decide +kernel
    · exact part160044
  · apply takeCell
    · decide +kernel
    · exact part160045
  · apply takeCell
    · decide +kernel
    · exact part160046
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part160048
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8424 : scan (.fork 59 deck) 1 7 5 f8424 4 7641 1467 = true := by decide +kernel
theorem part8425 : scan (.fork 59 deck) 1 7 5 f8425 4 8641 1468 = true := by decide +kernel
theorem part160100 : scan (.fork 59 deck) 1 7 4 f160100 5 69641 14696 = true := by decide +kernel
theorem part160101 : scan (.fork 59 deck) 1 7 4 f160101 5 79641 14697 = true := by decide +kernel
theorem part160106 : scan (.fork 59 deck) 1 7 4 f160106 5 129641 14702 = true := by decide +kernel
theorem part160107 : scan (.fork 59 deck) 1 7 4 f160107 5 139641 14703 = true := by decide +kernel
theorem part160108 : scan (.fork 59 deck) 1 7 4 f160108 5 149641 14704 = true := by decide +kernel
theorem part8426 : scan (.fork 59 deck) 1 7 5 f8426 4 9641 1469 = true := by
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
    · exact part160100
  · apply takeCell
    · decide +kernel
    · exact part160101
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part160106
  · apply takeCell
    · decide +kernel
    · exact part160107
  · apply takeCell
    · decide +kernel
    · exact part160108
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8427 : scan (.fork 59 deck) 1 7 5 f8427 4 10641 1470 = true := by decide +kernel
theorem part8428 : scan (.fork 59 deck) 1 7 5 f8428 4 11641 1471 = true := by decide +kernel
theorem part8429 : scan (.fork 59 deck) 1 7 5 f8429 4 12641 1472 = true := by decide +kernel
theorem part8430 : scan (.fork 59 deck) 1 7 5 f8430 4 13641 1473 = true := by decide +kernel
theorem part443 : scan (.fork 59 deck) 1 7 6 f443 3 641 146 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8419
  · apply takeCell
    · decide +kernel
    · exact part8420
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
  · apply takeCell
    · decide +kernel
    · exact part8428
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

theorem part8439 : scan (.fork 59 deck) 1 7 5 f8439 4 3741 1473 = true := by decide +kernel
theorem part8440 : scan (.fork 59 deck) 1 7 5 f8440 4 4741 1474 = true := by decide +kernel
theorem part8441 : scan (.fork 59 deck) 1 7 5 f8441 4 5741 1475 = true := by decide +kernel
theorem part8442 : scan (.fork 59 deck) 1 7 5 f8442 4 6741 1476 = true := by decide +kernel
theorem part8443 : scan (.fork 59 deck) 1 7 5 f8443 4 7741 1477 = true := by decide +kernel
theorem part8444 : scan (.fork 59 deck) 1 7 5 f8444 4 8741 1478 = true := by decide +kernel
theorem part8445 : scan (.fork 59 deck) 1 7 5 f8445 4 9741 1479 = true := by decide +kernel
theorem part8446 : scan (.fork 59 deck) 1 7 5 f8446 4 10741 1480 = true := by decide +kernel
theorem part8448 : scan (.fork 59 deck) 1 7 5 f8448 4 12741 1482 = true := by decide +kernel
theorem part8449 : scan (.fork 59 deck) 1 7 5 f8449 4 13741 1483 = true := by decide +kernel
theorem part444 : scan (.fork 59 deck) 1 7 6 f444 3 741 147 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8439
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
  · apply takeCell
    · decide +kernel
    · exact part8446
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

theorem part8459 : scan (.fork 59 deck) 1 7 5 f8459 4 4841 1484 = true := by decide +kernel
theorem part8460 : scan (.fork 59 deck) 1 7 5 f8460 4 5841 1485 = true := by decide +kernel
theorem part8461 : scan (.fork 59 deck) 1 7 5 f8461 4 6841 1486 = true := by decide +kernel
theorem part8462 : scan (.fork 59 deck) 1 7 5 f8462 4 7841 1487 = true := by decide +kernel
theorem part8463 : scan (.fork 59 deck) 1 7 5 f8463 4 8841 1488 = true := by decide +kernel
theorem part8464 : scan (.fork 59 deck) 1 7 5 f8464 4 9841 1489 = true := by decide +kernel
theorem part8465 : scan (.fork 59 deck) 1 7 5 f8465 4 10841 1490 = true := by decide +kernel
theorem part8466 : scan (.fork 59 deck) 1 7 5 f8466 4 11841 1491 = true := by decide +kernel
theorem part8467 : scan (.fork 59 deck) 1 7 5 f8467 4 12841 1492 = true := by decide +kernel
theorem part8468 : scan (.fork 59 deck) 1 7 5 f8468 4 13841 1493 = true := by decide +kernel
theorem part8469 : scan (.fork 59 deck) 1 7 5 f8469 4 14841 1494 = true := by decide +kernel
theorem part445 : scan (.fork 59 deck) 1 7 6 f445 3 841 148 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8459
  · apply takeCell
    · decide +kernel
    · exact part8460
  · apply takeCell
    · decide +kernel
    · exact part8461
  · apply takeCell
    · decide +kernel
    · exact part8462
  · apply takeCell
    · decide +kernel
    · exact part8463
  · apply takeCell
    · decide +kernel
    · exact part8464
  · apply takeCell
    · decide +kernel
    · exact part8465
  · apply takeCell
    · decide +kernel
    · exact part8466
  · apply takeCell
    · decide +kernel
    · exact part8467
  · apply takeCell
    · decide +kernel
    · exact part8468
  · apply takeCell
    · decide +kernel
    · exact part8469
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8479 : scan (.fork 59 deck) 1 7 5 f8479 4 5941 1495 = true := by decide +kernel
theorem part8480 : scan (.fork 59 deck) 1 7 5 f8480 4 6941 1496 = true := by decide +kernel
theorem part8481 : scan (.fork 59 deck) 1 7 5 f8481 4 7941 1497 = true := by decide +kernel
theorem part8482 : scan (.fork 59 deck) 1 7 5 f8482 4 8941 1498 = true := by decide +kernel
theorem part8483 : scan (.fork 59 deck) 1 7 5 f8483 4 9941 1499 = true := by decide +kernel
theorem part8484 : scan (.fork 59 deck) 1 7 5 f8484 4 10941 1500 = true := by decide +kernel
theorem part8485 : scan (.fork 59 deck) 1 7 5 f8485 4 11941 1501 = true := by decide +kernel
theorem part8487 : scan (.fork 59 deck) 1 7 5 f8487 4 13941 1503 = true := by decide +kernel
theorem part8488 : scan (.fork 59 deck) 1 7 5 f8488 4 14941 1504 = true := by decide +kernel
theorem part8489 : scan (.fork 59 deck) 1 7 5 f8489 4 15941 1505 = true := by decide +kernel
theorem part8490 : scan (.fork 59 deck) 1 7 5 f8490 4 16941 1506 = true := by decide +kernel
theorem part446 : scan (.fork 59 deck) 1 7 6 f446 3 941 149 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8479
  · apply takeCell
    · decide +kernel
    · exact part8480
  · apply takeCell
    · decide +kernel
    · exact part8481
  · apply takeCell
    · decide +kernel
    · exact part8482
  · apply takeCell
    · decide +kernel
    · exact part8483
  · apply takeCell
    · decide +kernel
    · exact part8484
  · apply takeCell
    · decide +kernel
    · exact part8485
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8487
  · apply takeCell
    · decide +kernel
    · exact part8488
  · apply takeCell
    · decide +kernel
    · exact part8489
  · apply takeCell
    · decide +kernel
    · exact part8490
  · decide +kernel
  · decide +kernel

theorem part8499 : scan (.fork 59 deck) 1 7 5 f8499 4 7041 1506 = true := by decide +kernel
theorem part8500 : scan (.fork 59 deck) 1 7 5 f8500 4 8041 1507 = true := by decide +kernel
theorem part8501 : scan (.fork 59 deck) 1 7 5 f8501 4 9041 1508 = true := by decide +kernel
theorem part8502 : scan (.fork 59 deck) 1 7 5 f8502 4 10041 1509 = true := by decide +kernel
theorem part8503 : scan (.fork 59 deck) 1 7 5 f8503 4 11041 1510 = true := by decide +kernel
theorem part8504 : scan (.fork 59 deck) 1 7 5 f8504 4 12041 1511 = true := by decide +kernel
theorem part8505 : scan (.fork 59 deck) 1 7 5 f8505 4 13041 1512 = true := by decide +kernel
theorem part8506 : scan (.fork 59 deck) 1 7 5 f8506 4 14041 1513 = true := by decide +kernel
theorem part8507 : scan (.fork 59 deck) 1 7 5 f8507 4 15041 1514 = true := by decide +kernel
theorem part8508 : scan (.fork 59 deck) 1 7 5 f8508 4 16041 1515 = true := by decide +kernel
theorem part447 : scan (.fork 59 deck) 1 7 6 f447 3 1041 150 = true := by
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
    · exact part8499
  · apply takeCell
    · decide +kernel
    · exact part8500
  · apply takeCell
    · decide +kernel
    · exact part8501
  · apply takeCell
    · decide +kernel
    · exact part8502
  · apply takeCell
    · decide +kernel
    · exact part8503
  · apply takeCell
    · decide +kernel
    · exact part8504
  · apply takeCell
    · decide +kernel
    · exact part8505
  · apply takeCell
    · decide +kernel
    · exact part8506
  · apply takeCell
    · decide +kernel
    · exact part8507
  · apply takeCell
    · decide +kernel
    · exact part8508
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8519 : scan (.fork 59 deck) 1 7 5 f8519 4 8141 1517 = true := by decide +kernel
theorem part8520 : scan (.fork 59 deck) 1 7 5 f8520 4 9141 1518 = true := by decide +kernel
theorem part8521 : scan (.fork 59 deck) 1 7 5 f8521 4 10141 1519 = true := by decide +kernel
theorem part8522 : scan (.fork 59 deck) 1 7 5 f8522 4 11141 1520 = true := by decide +kernel
theorem part161939 : scan (.fork 59 deck) 1 7 4 f161939 5 32141 15212 = true := by decide +kernel
theorem part161941 : scan (.fork 59 deck) 1 7 4 f161941 5 52141 15214 = true := by decide +kernel
theorem part161943 : scan (.fork 59 deck) 1 7 4 f161943 5 72141 15216 = true := by decide +kernel
theorem part161947 : scan (.fork 59 deck) 1 7 4 f161947 5 112141 15220 = true := by decide +kernel
theorem part161948 : scan (.fork 59 deck) 1 7 4 f161948 5 122141 15221 = true := by decide +kernel
theorem part161949 : scan (.fork 59 deck) 1 7 4 f161949 5 132141 15222 = true := by decide +kernel
theorem part8523 : scan (.fork 59 deck) 1 7 5 f8523 4 12141 1521 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part161939
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part161941
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part161943
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part161947
  · apply takeCell
    · decide +kernel
    · exact part161948
  · apply takeCell
    · decide +kernel
    · exact part161949
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part161960 : scan (.fork 59 deck) 1 7 4 f161960 5 53141 15224 = true := by decide +kernel
theorem part161965 : scan (.fork 59 deck) 1 7 4 f161965 5 103141 15229 = true := by decide +kernel
theorem part161966 : scan (.fork 59 deck) 1 7 4 f161966 5 113141 15230 = true := by decide +kernel
theorem part161967 : scan (.fork 59 deck) 1 7 4 f161967 5 123141 15231 = true := by decide +kernel
theorem part161968 : scan (.fork 59 deck) 1 7 4 f161968 5 133141 15232 = true := by decide +kernel
theorem part161970 : scan (.fork 59 deck) 1 7 4 f161970 5 153141 15234 = true := by decide +kernel
theorem part8524 : scan (.fork 59 deck) 1 7 5 f8524 4 13141 1522 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part161960
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part161965
  · apply takeCell
    · decide +kernel
    · exact part161966
  · apply takeCell
    · decide +kernel
    · exact part161967
  · apply takeCell
    · decide +kernel
    · exact part161968
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part161970
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8525 : scan (.fork 59 deck) 1 7 5 f8525 4 14141 1523 = true := by decide +kernel
theorem part8526 : scan (.fork 59 deck) 1 7 5 f8526 4 15141 1524 = true := by decide +kernel
theorem part8527 : scan (.fork 59 deck) 1 7 5 f8527 4 16141 1525 = true := by decide +kernel
theorem part8528 : scan (.fork 59 deck) 1 7 5 f8528 4 17141 1526 = true := by decide +kernel
theorem part8529 : scan (.fork 59 deck) 1 7 5 f8529 4 18141 1527 = true := by decide +kernel
theorem part8530 : scan (.fork 59 deck) 1 7 5 f8530 4 19141 1528 = true := by decide +kernel
theorem part448 : scan (.fork 59 deck) 1 7 6 f448 3 1141 151 = true := by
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
    · exact part8519
  · apply takeCell
    · decide +kernel
    · exact part8520
  · apply takeCell
    · decide +kernel
    · exact part8521
  · apply takeCell
    · decide +kernel
    · exact part8522
  · apply takeCell
    · decide +kernel
    · exact part8523
  · apply takeCell
    · decide +kernel
    · exact part8524
  · apply takeCell
    · decide +kernel
    · exact part8525
  · apply takeCell
    · decide +kernel
    · exact part8526
  · apply takeCell
    · decide +kernel
    · exact part8527
  · apply takeCell
    · decide +kernel
    · exact part8528
  · apply takeCell
    · decide +kernel
    · exact part8529
  · apply takeCell
    · decide +kernel
    · exact part8530

theorem part8540 : scan (.fork 59 deck) 1 7 5 f8540 4 10241 1529 = true := by decide +kernel
theorem part8542 : scan (.fork 59 deck) 1 7 5 f8542 4 12241 1531 = true := by decide +kernel
theorem part8543 : scan (.fork 59 deck) 1 7 5 f8543 4 13241 1532 = true := by decide +kernel
theorem part8544 : scan (.fork 59 deck) 1 7 5 f8544 4 14241 1533 = true := by decide +kernel
theorem part8545 : scan (.fork 59 deck) 1 7 5 f8545 4 15241 1534 = true := by decide +kernel
theorem part8546 : scan (.fork 59 deck) 1 7 5 f8546 4 16241 1535 = true := by decide +kernel
theorem part8547 : scan (.fork 59 deck) 1 7 5 f8547 4 17241 1536 = true := by decide +kernel
theorem part8548 : scan (.fork 59 deck) 1 7 5 f8548 4 18241 1537 = true := by decide +kernel
theorem part8549 : scan (.fork 59 deck) 1 7 5 f8549 4 19241 1538 = true := by decide +kernel
theorem part449 : scan (.fork 59 deck) 1 7 6 f449 3 1241 152 = true := by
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
    · exact part8540
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8542
  · apply takeCell
    · decide +kernel
    · exact part8543
  · apply takeCell
    · decide +kernel
    · exact part8544
  · apply takeCell
    · decide +kernel
    · exact part8545
  · apply takeCell
    · decide +kernel
    · exact part8546
  · apply takeCell
    · decide +kernel
    · exact part8547
  · apply takeCell
    · decide +kernel
    · exact part8548
  · apply takeCell
    · decide +kernel
    · exact part8549

theorem part162450 : scan (.fork 59 deck) 1 7 4 f162450 5 1341 15300 = true := by decide +kernel
theorem part162451 : scan (.fork 59 deck) 1 7 4 f162451 5 11341 15301 = true := by decide +kernel
theorem part162452 : scan (.fork 59 deck) 1 7 4 f162452 5 21341 15302 = true := by decide +kernel
theorem part162453 : scan (.fork 59 deck) 1 7 4 f162453 5 31341 15303 = true := by decide +kernel
theorem part8550 : scan (.fork 59 deck) 1 7 5 f8550 4 1341 1530 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part162450
  · apply takeCell
    · decide +kernel
    · exact part162451
  · apply takeCell
    · decide +kernel
    · exact part162452
  · apply takeCell
    · decide +kernel
    · exact part162453
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part162472 : scan (.fork 59 deck) 1 7 4 f162472 5 32341 15313 = true := by decide +kernel
theorem part162473 : scan (.fork 59 deck) 1 7 4 f162473 5 42341 15314 = true := by decide +kernel
theorem part162474 : scan (.fork 59 deck) 1 7 4 f162474 5 52341 15315 = true := by decide +kernel
theorem part162478 : scan (.fork 59 deck) 1 7 4 f162478 5 92341 15319 = true := by decide +kernel
theorem part162479 : scan (.fork 59 deck) 1 7 4 f162479 5 102341 15320 = true := by decide +kernel
theorem part8551 : scan (.fork 59 deck) 1 7 5 f8551 4 2341 1531 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part162472
  · apply takeCell
    · decide +kernel
    · exact part162473
  · apply takeCell
    · decide +kernel
    · exact part162474
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part162478
  · apply takeCell
    · decide +kernel
    · exact part162479
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8552 : scan (.fork 59 deck) 1 7 5 f8552 4 3341 1532 = true := by decide +kernel
theorem part8553 : scan (.fork 59 deck) 1 7 5 f8553 4 4341 1533 = true := by decide +kernel
theorem part8554 : scan (.fork 59 deck) 1 7 5 f8554 4 5341 1534 = true := by decide +kernel
theorem part8555 : scan (.fork 59 deck) 1 7 5 f8555 4 6341 1535 = true := by decide +kernel
theorem part8556 : scan (.fork 59 deck) 1 7 5 f8556 4 7341 1536 = true := by decide +kernel
theorem part8557 : scan (.fork 59 deck) 1 7 5 f8557 4 8341 1537 = true := by decide +kernel
theorem part8558 : scan (.fork 59 deck) 1 7 5 f8558 4 9341 1538 = true := by decide +kernel
theorem part8559 : scan (.fork 59 deck) 1 7 5 f8559 4 10341 1539 = true := by decide +kernel
theorem part450 : scan (.fork 59 deck) 1 7 6 f450 3 1341 153 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part8550
  · apply takeCell
    · decide +kernel
    · exact part8551
  · apply takeCell
    · decide +kernel
    · exact part8552
  · apply takeCell
    · decide +kernel
    · exact part8553
  · apply takeCell
    · decide +kernel
    · exact part8554
  · apply takeCell
    · decide +kernel
    · exact part8555
  · apply takeCell
    · decide +kernel
    · exact part8556
  · apply takeCell
    · decide +kernel
    · exact part8557
  · apply takeCell
    · decide +kernel
    · exact part8558
  · apply takeCell
    · decide +kernel
    · exact part8559
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part23 : scan (.fork 59 deck) 1 7 7 f23 2 41 14 = true := by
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

theorem part459 : scan (.fork 59 deck) 1 7 6 f459 3 351 153 = true := by decide +kernel
theorem part8742 : scan (.fork 59 deck) 1 7 5 f8742 4 2451 1542 = true := by decide +kernel
theorem part8743 : scan (.fork 59 deck) 1 7 5 f8743 4 3451 1543 = true := by decide +kernel
theorem part8744 : scan (.fork 59 deck) 1 7 5 f8744 4 4451 1544 = true := by decide +kernel
theorem part8745 : scan (.fork 59 deck) 1 7 5 f8745 4 5451 1545 = true := by decide +kernel
theorem part8746 : scan (.fork 59 deck) 1 7 5 f8746 4 6451 1546 = true := by decide +kernel
theorem part8747 : scan (.fork 59 deck) 1 7 5 f8747 4 7451 1547 = true := by decide +kernel
theorem part8748 : scan (.fork 59 deck) 1 7 5 f8748 4 8451 1548 = true := by decide +kernel
theorem part8749 : scan (.fork 59 deck) 1 7 5 f8749 4 9451 1549 = true := by decide +kernel
theorem part460 : scan (.fork 59 deck) 1 7 6 f460 3 451 154 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8742
  · apply takeCell
    · decide +kernel
    · exact part8743
  · apply takeCell
    · decide +kernel
    · exact part8744
  · apply takeCell
    · decide +kernel
    · exact part8745
  · apply takeCell
    · decide +kernel
    · exact part8746
  · apply takeCell
    · decide +kernel
    · exact part8747
  · apply takeCell
    · decide +kernel
    · exact part8748
  · apply takeCell
    · decide +kernel
    · exact part8749
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8759 : scan (.fork 59 deck) 1 7 5 f8759 4 551 1550 = true := by decide +kernel
theorem part8760 : scan (.fork 59 deck) 1 7 5 f8760 4 1551 1551 = true := by decide +kernel
theorem part8761 : scan (.fork 59 deck) 1 7 5 f8761 4 2551 1552 = true := by decide +kernel
theorem part8762 : scan (.fork 59 deck) 1 7 5 f8762 4 3551 1553 = true := by decide +kernel
theorem part8763 : scan (.fork 59 deck) 1 7 5 f8763 4 4551 1554 = true := by decide +kernel
theorem part166521 : scan (.fork 59 deck) 1 7 4 f166521 5 55551 15555 = true := by decide +kernel
theorem part166522 : scan (.fork 59 deck) 1 7 4 f166522 5 65551 15556 = true := by decide +kernel
theorem part166523 : scan (.fork 59 deck) 1 7 4 f166523 5 75551 15557 = true := by decide +kernel
theorem part8764 : scan (.fork 59 deck) 1 7 5 f8764 4 5551 1555 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166521
  · apply takeCell
    · decide +kernel
    · exact part166522
  · apply takeCell
    · decide +kernel
    · exact part166523
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part166540 : scan (.fork 59 deck) 1 7 4 f166540 5 56551 15565 = true := by decide +kernel
theorem part166541 : scan (.fork 59 deck) 1 7 4 f166541 5 66551 15566 = true := by decide +kernel
theorem part166542 : scan (.fork 59 deck) 1 7 4 f166542 5 76551 15567 = true := by decide +kernel
theorem part166544 : scan (.fork 59 deck) 1 7 4 f166544 5 96551 15569 = true := by decide +kernel
theorem part166545 : scan (.fork 59 deck) 1 7 4 f166545 5 106551 15570 = true := by decide +kernel
theorem part8765 : scan (.fork 59 deck) 1 7 5 f8765 4 6551 1556 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166540
  · apply takeCell
    · decide +kernel
    · exact part166541
  · apply takeCell
    · decide +kernel
    · exact part166542
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166544
  · apply takeCell
    · decide +kernel
    · exact part166545
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part166560 : scan (.fork 59 deck) 1 7 4 f166560 5 67551 15576 = true := by decide +kernel
theorem part166562 : scan (.fork 59 deck) 1 7 4 f166562 5 87551 15578 = true := by decide +kernel
theorem part166563 : scan (.fork 59 deck) 1 7 4 f166563 5 97551 15579 = true := by decide +kernel
theorem part166567 : scan (.fork 59 deck) 1 7 4 f166567 5 137551 15583 = true := by decide +kernel
theorem part166568 : scan (.fork 59 deck) 1 7 4 f166568 5 147551 15584 = true := by decide +kernel
theorem part166570 : scan (.fork 59 deck) 1 7 4 f166570 5 167551 15586 = true := by decide +kernel
theorem part8766 : scan (.fork 59 deck) 1 7 5 f8766 4 7551 1557 = true := by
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
    · exact part166560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166562
  · apply takeCell
    · decide +kernel
    · exact part166563
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166567
  · apply takeCell
    · decide +kernel
    · exact part166568
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166570
  · decide +kernel
  · decide +kernel

theorem part166580 : scan (.fork 59 deck) 1 7 4 f166580 5 78551 15587 = true := by decide +kernel
theorem part166581 : scan (.fork 59 deck) 1 7 4 f166581 5 88551 15588 = true := by decide +kernel
theorem part166585 : scan (.fork 59 deck) 1 7 4 f166585 5 128551 15592 = true := by decide +kernel
theorem part166586 : scan (.fork 59 deck) 1 7 4 f166586 5 138551 15593 = true := by decide +kernel
theorem part166587 : scan (.fork 59 deck) 1 7 4 f166587 5 148551 15594 = true := by decide +kernel
theorem part166588 : scan (.fork 59 deck) 1 7 4 f166588 5 158551 15595 = true := by decide +kernel
theorem part166590 : scan (.fork 59 deck) 1 7 4 f166590 5 178551 15597 = true := by decide +kernel
theorem part8767 : scan (.fork 59 deck) 1 7 5 f8767 4 8551 1558 = true := by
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
    · exact part166580
  · apply takeCell
    · decide +kernel
    · exact part166581
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166585
  · apply takeCell
    · decide +kernel
    · exact part166586
  · apply takeCell
    · decide +kernel
    · exact part166587
  · apply takeCell
    · decide +kernel
    · exact part166588
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166590
  · decide +kernel

theorem part8768 : scan (.fork 59 deck) 1 7 5 f8768 4 9551 1559 = true := by decide +kernel
theorem part8769 : scan (.fork 59 deck) 1 7 5 f8769 4 10551 1560 = true := by decide +kernel
theorem part8770 : scan (.fork 59 deck) 1 7 5 f8770 4 11551 1561 = true := by decide +kernel
theorem part461 : scan (.fork 59 deck) 1 7 6 f461 3 551 155 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part8762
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
  · apply takeCell
    · decide +kernel
    · exact part8769
  · apply takeCell
    · decide +kernel
    · exact part8770
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8779 : scan (.fork 59 deck) 1 7 5 f8779 4 1651 1561 = true := by decide +kernel
theorem part8780 : scan (.fork 59 deck) 1 7 5 f8780 4 2651 1562 = true := by decide +kernel
theorem part8781 : scan (.fork 59 deck) 1 7 5 f8781 4 3651 1563 = true := by decide +kernel
theorem part8782 : scan (.fork 59 deck) 1 7 5 f8782 4 4651 1564 = true := by decide +kernel
theorem part166881 : scan (.fork 59 deck) 1 7 4 f166881 5 45651 15654 = true := by decide +kernel
theorem part166882 : scan (.fork 59 deck) 1 7 4 f166882 5 55651 15655 = true := by decide +kernel
theorem part166883 : scan (.fork 59 deck) 1 7 4 f166883 5 65651 15656 = true := by decide +kernel
theorem part166887 : scan (.fork 59 deck) 1 7 4 f166887 5 105651 15660 = true := by decide +kernel
theorem part166888 : scan (.fork 59 deck) 1 7 4 f166888 5 115651 15661 = true := by decide +kernel
theorem part8783 : scan (.fork 59 deck) 1 7 5 f8783 4 5651 1565 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166881
  · apply takeCell
    · decide +kernel
    · exact part166882
  · apply takeCell
    · decide +kernel
    · exact part166883
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part166887
  · apply takeCell
    · decide +kernel
    · exact part166888
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8784 : scan (.fork 59 deck) 1 7 5 f8784 4 6651 1566 = true := by decide +kernel
theorem part8785 : scan (.fork 59 deck) 1 7 5 f8785 4 7651 1567 = true := by decide +kernel
theorem part8786 : scan (.fork 59 deck) 1 7 5 f8786 4 8651 1568 = true := by decide +kernel
theorem part8787 : scan (.fork 59 deck) 1 7 5 f8787 4 9651 1569 = true := by decide +kernel
theorem part8788 : scan (.fork 59 deck) 1 7 5 f8788 4 10651 1570 = true := by decide +kernel
theorem part8789 : scan (.fork 59 deck) 1 7 5 f8789 4 11651 1571 = true := by decide +kernel
theorem part8790 : scan (.fork 59 deck) 1 7 5 f8790 4 12651 1572 = true := by decide +kernel
theorem part462 : scan (.fork 59 deck) 1 7 6 f462 3 651 156 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8779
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
  · apply takeCell
    · decide +kernel
    · exact part8785
  · apply takeCell
    · decide +kernel
    · exact part8786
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

theorem part8799 : scan (.fork 59 deck) 1 7 5 f8799 4 2751 1572 = true := by decide +kernel
theorem part8800 : scan (.fork 59 deck) 1 7 5 f8800 4 3751 1573 = true := by decide +kernel
theorem part8801 : scan (.fork 59 deck) 1 7 5 f8801 4 4751 1574 = true := by decide +kernel
theorem part167240 : scan (.fork 59 deck) 1 7 4 f167240 5 25751 15752 = true := by decide +kernel
theorem part167241 : scan (.fork 59 deck) 1 7 4 f167241 5 35751 15753 = true := by decide +kernel
theorem part167242 : scan (.fork 59 deck) 1 7 4 f167242 5 45751 15754 = true := by decide +kernel
theorem part167243 : scan (.fork 59 deck) 1 7 4 f167243 5 55751 15755 = true := by decide +kernel
theorem part167244 : scan (.fork 59 deck) 1 7 4 f167244 5 65751 15756 = true := by decide +kernel
theorem part167245 : scan (.fork 59 deck) 1 7 4 f167245 5 75751 15757 = true := by decide +kernel
theorem part8802 : scan (.fork 59 deck) 1 7 5 f8802 4 5751 1575 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part167240
  · apply takeCell
    · decide +kernel
    · exact part167241
  · apply takeCell
    · decide +kernel
    · exact part167242
  · apply takeCell
    · decide +kernel
    · exact part167243
  · apply takeCell
    · decide +kernel
    · exact part167244
  · apply takeCell
    · decide +kernel
    · exact part167245
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part167260 : scan (.fork 59 deck) 1 7 4 f167260 5 36751 15763 = true := by decide +kernel
theorem part167261 : scan (.fork 59 deck) 1 7 4 f167261 5 46751 15764 = true := by decide +kernel
theorem part167262 : scan (.fork 59 deck) 1 7 4 f167262 5 56751 15765 = true := by decide +kernel
theorem part167263 : scan (.fork 59 deck) 1 7 4 f167263 5 66751 15766 = true := by decide +kernel
theorem part167264 : scan (.fork 59 deck) 1 7 4 f167264 5 76751 15767 = true := by decide +kernel
theorem part167265 : scan (.fork 59 deck) 1 7 4 f167265 5 86751 15768 = true := by decide +kernel
theorem part8803 : scan (.fork 59 deck) 1 7 5 f8803 4 6751 1576 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part167260
  · apply takeCell
    · decide +kernel
    · exact part167261
  · apply takeCell
    · decide +kernel
    · exact part167262
  · apply takeCell
    · decide +kernel
    · exact part167263
  · apply takeCell
    · decide +kernel
    · exact part167264
  · apply takeCell
    · decide +kernel
    · exact part167265
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8804 : scan (.fork 59 deck) 1 7 5 f8804 4 7751 1577 = true := by decide +kernel
theorem part8805 : scan (.fork 59 deck) 1 7 5 f8805 4 8751 1578 = true := by decide +kernel
theorem part8806 : scan (.fork 59 deck) 1 7 5 f8806 4 9751 1579 = true := by decide +kernel
theorem part8807 : scan (.fork 59 deck) 1 7 5 f8807 4 10751 1580 = true := by decide +kernel
theorem part8808 : scan (.fork 59 deck) 1 7 5 f8808 4 11751 1581 = true := by decide +kernel
theorem part8809 : scan (.fork 59 deck) 1 7 5 f8809 4 12751 1582 = true := by decide +kernel
theorem part463 : scan (.fork 59 deck) 1 7 6 f463 3 751 157 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8799
  · apply takeCell
    · decide +kernel
    · exact part8800
  · apply takeCell
    · decide +kernel
    · exact part8801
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
  · apply takeCell
    · decide +kernel
    · exact part8807
  · apply takeCell
    · decide +kernel
    · exact part8808
  · apply takeCell
    · decide +kernel
    · exact part8809
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8819 : scan (.fork 59 deck) 1 7 5 f8819 4 3851 1583 = true := by decide +kernel
theorem part8820 : scan (.fork 59 deck) 1 7 5 f8820 4 4851 1584 = true := by decide +kernel
theorem part8821 : scan (.fork 59 deck) 1 7 5 f8821 4 5851 1585 = true := by decide +kernel
theorem part8822 : scan (.fork 59 deck) 1 7 5 f8822 4 6851 1586 = true := by decide +kernel
theorem part8823 : scan (.fork 59 deck) 1 7 5 f8823 4 7851 1587 = true := by decide +kernel
theorem part8824 : scan (.fork 59 deck) 1 7 5 f8824 4 8851 1588 = true := by decide +kernel
theorem part8825 : scan (.fork 59 deck) 1 7 5 f8825 4 9851 1589 = true := by decide +kernel
theorem part8826 : scan (.fork 59 deck) 1 7 5 f8826 4 10851 1590 = true := by decide +kernel
theorem part8827 : scan (.fork 59 deck) 1 7 5 f8827 4 11851 1591 = true := by decide +kernel
theorem part8828 : scan (.fork 59 deck) 1 7 5 f8828 4 12851 1592 = true := by decide +kernel
theorem part8829 : scan (.fork 59 deck) 1 7 5 f8829 4 13851 1593 = true := by decide +kernel
theorem part8830 : scan (.fork 59 deck) 1 7 5 f8830 4 14851 1594 = true := by decide +kernel
theorem part464 : scan (.fork 59 deck) 1 7 6 f464 3 851 158 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8819
  · apply takeCell
    · decide +kernel
    · exact part8820
  · apply takeCell
    · decide +kernel
    · exact part8821
  · apply takeCell
    · decide +kernel
    · exact part8822
  · apply takeCell
    · decide +kernel
    · exact part8823
  · apply takeCell
    · decide +kernel
    · exact part8824
  · apply takeCell
    · decide +kernel
    · exact part8825
  · apply takeCell
    · decide +kernel
    · exact part8826
  · apply takeCell
    · decide +kernel
    · exact part8827
  · apply takeCell
    · decide +kernel
    · exact part8828
  · apply takeCell
    · decide +kernel
    · exact part8829
  · apply takeCell
    · decide +kernel
    · exact part8830
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8840 : scan (.fork 59 deck) 1 7 5 f8840 4 5951 1595 = true := by decide +kernel
theorem part8841 : scan (.fork 59 deck) 1 7 5 f8841 4 6951 1596 = true := by decide +kernel
theorem part8842 : scan (.fork 59 deck) 1 7 5 f8842 4 7951 1597 = true := by decide +kernel
theorem part8843 : scan (.fork 59 deck) 1 7 5 f8843 4 8951 1598 = true := by decide +kernel
theorem part8844 : scan (.fork 59 deck) 1 7 5 f8844 4 9951 1599 = true := by decide +kernel
theorem part8845 : scan (.fork 59 deck) 1 7 5 f8845 4 10951 1600 = true := by decide +kernel
theorem part8846 : scan (.fork 59 deck) 1 7 5 f8846 4 11951 1601 = true := by decide +kernel
theorem part8847 : scan (.fork 59 deck) 1 7 5 f8847 4 12951 1602 = true := by decide +kernel
theorem part8848 : scan (.fork 59 deck) 1 7 5 f8848 4 13951 1603 = true := by decide +kernel
theorem part8849 : scan (.fork 59 deck) 1 7 5 f8849 4 14951 1604 = true := by decide +kernel
theorem part8850 : scan (.fork 59 deck) 1 7 5 f8850 4 15951 1605 = true := by decide +kernel
theorem part465 : scan (.fork 59 deck) 1 7 6 f465 3 951 159 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part8842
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
  · apply takeCell
    · decide +kernel
    · exact part8850
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8860 : scan (.fork 59 deck) 1 7 5 f8860 4 7051 1606 = true := by decide +kernel
theorem part8861 : scan (.fork 59 deck) 1 7 5 f8861 4 8051 1607 = true := by decide +kernel
theorem part8862 : scan (.fork 59 deck) 1 7 5 f8862 4 9051 1608 = true := by decide +kernel
theorem part8863 : scan (.fork 59 deck) 1 7 5 f8863 4 10051 1609 = true := by decide +kernel
theorem part8864 : scan (.fork 59 deck) 1 7 5 f8864 4 11051 1610 = true := by decide +kernel
theorem part168441 : scan (.fork 59 deck) 1 7 4 f168441 5 72051 16116 = true := by decide +kernel
theorem part168444 : scan (.fork 59 deck) 1 7 4 f168444 5 102051 16119 = true := by decide +kernel
theorem part168445 : scan (.fork 59 deck) 1 7 4 f168445 5 112051 16120 = true := by decide +kernel
theorem part168446 : scan (.fork 59 deck) 1 7 4 f168446 5 122051 16121 = true := by decide +kernel
theorem part168449 : scan (.fork 59 deck) 1 7 4 f168449 5 152051 16124 = true := by decide +kernel
theorem part8865 : scan (.fork 59 deck) 1 7 5 f8865 4 12051 1611 = true := by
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
    · exact part168441
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part168444
  · apply takeCell
    · decide +kernel
    · exact part168445
  · apply takeCell
    · decide +kernel
    · exact part168446
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part168449
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8866 : scan (.fork 59 deck) 1 7 5 f8866 4 13051 1612 = true := by decide +kernel
theorem part8867 : scan (.fork 59 deck) 1 7 5 f8867 4 14051 1613 = true := by decide +kernel
theorem part8868 : scan (.fork 59 deck) 1 7 5 f8868 4 15051 1614 = true := by decide +kernel
theorem part8869 : scan (.fork 59 deck) 1 7 5 f8869 4 16051 1615 = true := by decide +kernel
theorem part8870 : scan (.fork 59 deck) 1 7 5 f8870 4 17051 1616 = true := by decide +kernel
theorem part466 : scan (.fork 59 deck) 1 7 6 f466 3 1051 160 = true := by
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
    · exact part8860
  · apply takeCell
    · decide +kernel
    · exact part8861
  · apply takeCell
    · decide +kernel
    · exact part8862
  · apply takeCell
    · decide +kernel
    · exact part8863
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

theorem part8879 : scan (.fork 59 deck) 1 7 5 f8879 4 7151 1616 = true := by decide +kernel
theorem part8880 : scan (.fork 59 deck) 1 7 5 f8880 4 8151 1617 = true := by decide +kernel
theorem part8881 : scan (.fork 59 deck) 1 7 5 f8881 4 9151 1618 = true := by decide +kernel
theorem part8882 : scan (.fork 59 deck) 1 7 5 f8882 4 10151 1619 = true := by decide +kernel
theorem part8883 : scan (.fork 59 deck) 1 7 5 f8883 4 11151 1620 = true := by decide +kernel
theorem part168801 : scan (.fork 59 deck) 1 7 4 f168801 5 62151 16215 = true := by decide +kernel
theorem part168802 : scan (.fork 59 deck) 1 7 4 f168802 5 72151 16216 = true := by decide +kernel
theorem part168805 : scan (.fork 59 deck) 1 7 4 f168805 5 102151 16219 = true := by decide +kernel
theorem part168807 : scan (.fork 59 deck) 1 7 4 f168807 5 122151 16221 = true := by decide +kernel
theorem part168808 : scan (.fork 59 deck) 1 7 4 f168808 5 132151 16222 = true := by decide +kernel
theorem part168810 : scan (.fork 59 deck) 1 7 4 f168810 5 152151 16224 = true := by decide +kernel
theorem part8884 : scan (.fork 59 deck) 1 7 5 f8884 4 12151 1621 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part168801
  · apply takeCell
    · decide +kernel
    · exact part168802
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part168805
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part168807
  · apply takeCell
    · decide +kernel
    · exact part168808
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part168810
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part168821 : scan (.fork 59 deck) 1 7 4 f168821 5 73151 16226 = true := by decide +kernel
theorem part168822 : scan (.fork 59 deck) 1 7 4 f168822 5 83151 16227 = true := by decide +kernel
theorem part168823 : scan (.fork 59 deck) 1 7 4 f168823 5 93151 16228 = true := by decide +kernel
theorem part168824 : scan (.fork 59 deck) 1 7 4 f168824 5 103151 16229 = true := by decide +kernel
theorem part168825 : scan (.fork 59 deck) 1 7 4 f168825 5 113151 16230 = true := by decide +kernel
theorem part168826 : scan (.fork 59 deck) 1 7 4 f168826 5 123151 16231 = true := by decide +kernel
theorem part168827 : scan (.fork 59 deck) 1 7 4 f168827 5 133151 16232 = true := by decide +kernel
theorem part8885 : scan (.fork 59 deck) 1 7 5 f8885 4 13151 1622 = true := by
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
    · exact part168821
  · apply takeCell
    · decide +kernel
    · exact part168822
  · apply takeCell
    · decide +kernel
    · exact part168823
  · apply takeCell
    · decide +kernel
    · exact part168824
  · apply takeCell
    · decide +kernel
    · exact part168825
  · apply takeCell
    · decide +kernel
    · exact part168826
  · apply takeCell
    · decide +kernel
    · exact part168827
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8886 : scan (.fork 59 deck) 1 7 5 f8886 4 14151 1623 = true := by decide +kernel
theorem part8887 : scan (.fork 59 deck) 1 7 5 f8887 4 15151 1624 = true := by decide +kernel
theorem part168881 : scan (.fork 59 deck) 1 7 4 f168881 5 106151 16259 = true := by decide +kernel
theorem part168882 : scan (.fork 59 deck) 1 7 4 f168882 5 116151 16260 = true := by decide +kernel
theorem part168883 : scan (.fork 59 deck) 1 7 4 f168883 5 126151 16261 = true := by decide +kernel
theorem part168884 : scan (.fork 59 deck) 1 7 4 f168884 5 136151 16262 = true := by decide +kernel
theorem part168886 : scan (.fork 59 deck) 1 7 4 f168886 5 156151 16264 = true := by decide +kernel
theorem part168887 : scan (.fork 59 deck) 1 7 4 f168887 5 166151 16265 = true := by decide +kernel
theorem part168888 : scan (.fork 59 deck) 1 7 4 f168888 5 176151 16266 = true := by decide +kernel
theorem part168889 : scan (.fork 59 deck) 1 7 4 f168889 5 186151 16267 = true := by decide +kernel
theorem part8888 : scan (.fork 59 deck) 1 7 5 f8888 4 16151 1625 = true := by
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
    · exact part168881
  · apply takeCell
    · decide +kernel
    · exact part168882
  · apply takeCell
    · decide +kernel
    · exact part168883
  · apply takeCell
    · decide +kernel
    · exact part168884
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part168886
  · apply takeCell
    · decide +kernel
    · exact part168887
  · apply takeCell
    · decide +kernel
    · exact part168888
  · apply takeCell
    · decide +kernel
    · exact part168889
  · decide +kernel

theorem part8889 : scan (.fork 59 deck) 1 7 5 f8889 4 17151 1626 = true := by decide +kernel
theorem part8890 : scan (.fork 59 deck) 1 7 5 f8890 4 18151 1627 = true := by decide +kernel
theorem part467 : scan (.fork 59 deck) 1 7 6 f467 3 1151 161 = true := by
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
    · exact part8879
  · apply takeCell
    · decide +kernel
    · exact part8880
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

theorem part8899 : scan (.fork 59 deck) 1 7 5 f8899 4 8251 1627 = true := by decide +kernel
theorem part8900 : scan (.fork 59 deck) 1 7 5 f8900 4 9251 1628 = true := by decide +kernel
theorem part169119 : scan (.fork 59 deck) 1 7 4 f169119 5 10251 16290 = true := by decide +kernel
theorem part169120 : scan (.fork 59 deck) 1 7 4 f169120 5 20251 16291 = true := by decide +kernel
theorem part169124 : scan (.fork 59 deck) 1 7 4 f169124 5 60251 16295 = true := by decide +kernel
theorem part169125 : scan (.fork 59 deck) 1 7 4 f169125 5 70251 16296 = true := by decide +kernel
theorem part169126 : scan (.fork 59 deck) 1 7 4 f169126 5 80251 16297 = true := by decide +kernel
theorem part169127 : scan (.fork 59 deck) 1 7 4 f169127 5 90251 16298 = true := by decide +kernel
theorem part169128 : scan (.fork 59 deck) 1 7 4 f169128 5 100251 16299 = true := by decide +kernel
theorem part8901 : scan (.fork 59 deck) 1 7 5 f8901 4 10251 1629 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part169119
  · apply takeCell
    · decide +kernel
    · exact part169120
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part169124
  · apply takeCell
    · decide +kernel
    · exact part169125
  · apply takeCell
    · decide +kernel
    · exact part169126
  · apply takeCell
    · decide +kernel
    · exact part169127
  · apply takeCell
    · decide +kernel
    · exact part169128
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part169141 : scan (.fork 59 deck) 1 7 4 f169141 5 41251 16303 = true := by decide +kernel
theorem part169142 : scan (.fork 59 deck) 1 7 4 f169142 5 51251 16304 = true := by decide +kernel
theorem part169143 : scan (.fork 59 deck) 1 7 4 f169143 5 61251 16305 = true := by decide +kernel
theorem part169144 : scan (.fork 59 deck) 1 7 4 f169144 5 71251 16306 = true := by decide +kernel
theorem part8902 : scan (.fork 59 deck) 1 7 5 f8902 4 11251 1630 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part169141
  · apply takeCell
    · decide +kernel
    · exact part169142
  · apply takeCell
    · decide +kernel
    · exact part169143
  · apply takeCell
    · decide +kernel
    · exact part169144
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part8903 : scan (.fork 59 deck) 1 7 5 f8903 4 12251 1631 = true := by decide +kernel
theorem part8904 : scan (.fork 59 deck) 1 7 5 f8904 4 13251 1632 = true := by decide +kernel
theorem part8905 : scan (.fork 59 deck) 1 7 5 f8905 4 14251 1633 = true := by decide +kernel
theorem part8906 : scan (.fork 59 deck) 1 7 5 f8906 4 15251 1634 = true := by decide +kernel
theorem part8907 : scan (.fork 59 deck) 1 7 5 f8907 4 16251 1635 = true := by decide +kernel
theorem part8908 : scan (.fork 59 deck) 1 7 5 f8908 4 17251 1636 = true := by decide +kernel
theorem part8909 : scan (.fork 59 deck) 1 7 5 f8909 4 18251 1637 = true := by decide +kernel
theorem part8910 : scan (.fork 59 deck) 1 7 5 f8910 4 19251 1638 = true := by decide +kernel
theorem part468 : scan (.fork 59 deck) 1 7 6 f468 3 1251 162 = true := by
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
    · exact part8899
  · apply takeCell
    · decide +kernel
    · exact part8900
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
  · apply takeCell
    · decide +kernel
    · exact part8907
  · apply takeCell
    · decide +kernel
    · exact part8908
  · apply takeCell
    · decide +kernel
    · exact part8909
  · apply takeCell
    · decide +kernel
    · exact part8910

theorem part8923 : scan (.fork 59 deck) 1 7 5 f8923 4 13351 1642 = true := by decide +kernel
theorem part8924 : scan (.fork 59 deck) 1 7 5 f8924 4 14351 1643 = true := by decide +kernel
theorem part8925 : scan (.fork 59 deck) 1 7 5 f8925 4 15351 1644 = true := by decide +kernel
theorem part8926 : scan (.fork 59 deck) 1 7 5 f8926 4 16351 1645 = true := by decide +kernel
theorem part8927 : scan (.fork 59 deck) 1 7 5 f8927 4 17351 1646 = true := by decide +kernel
theorem part8928 : scan (.fork 59 deck) 1 7 5 f8928 4 18351 1647 = true := by decide +kernel
theorem part8929 : scan (.fork 59 deck) 1 7 5 f8929 4 19351 1648 = true := by decide +kernel
theorem part469 : scan (.fork 59 deck) 1 7 6 f469 3 1351 163 = true := by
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
    · exact part8923
  · apply takeCell
    · decide +kernel
    · exact part8924
  · apply takeCell
    · decide +kernel
    · exact part8925
  · apply takeCell
    · decide +kernel
    · exact part8926
  · apply takeCell
    · decide +kernel
    · exact part8927
  · apply takeCell
    · decide +kernel
    · exact part8928
  · apply takeCell
    · decide +kernel
    · exact part8929

theorem part8930 : scan (.fork 59 deck) 1 7 5 f8930 4 1451 1640 = true := by decide +kernel
theorem part8931 : scan (.fork 59 deck) 1 7 5 f8931 4 2451 1641 = true := by decide +kernel
theorem part8932 : scan (.fork 59 deck) 1 7 5 f8932 4 3451 1642 = true := by decide +kernel
theorem part8933 : scan (.fork 59 deck) 1 7 5 f8933 4 4451 1643 = true := by decide +kernel
theorem part8934 : scan (.fork 59 deck) 1 7 5 f8934 4 5451 1644 = true := by decide +kernel
theorem part8939 : scan (.fork 59 deck) 1 7 5 f8939 4 10451 1649 = true := by decide +kernel
theorem part470 : scan (.fork 59 deck) 1 7 6 f470 3 1451 164 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part8930
  · apply takeCell
    · decide +kernel
    · exact part8931
  · apply takeCell
    · decide +kernel
    · exact part8932
  · apply takeCell
    · decide +kernel
    · exact part8933
  · apply takeCell
    · decide +kernel
    · exact part8934
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part8939
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part24 : scan (.fork 59 deck) 1 7 7 f24 2 51 15 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part459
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

theorem part479 : scan (.fork 59 deck) 1 7 6 f479 3 461 164 = true := by decide +kernel
theorem part173280 : scan (.fork 59 deck) 1 7 4 f173280 5 561 16500 = true := by decide +kernel
theorem part173281 : scan (.fork 59 deck) 1 7 4 f173281 5 10561 16501 = true := by decide +kernel
theorem part173284 : scan (.fork 59 deck) 1 7 4 f173284 5 40561 16504 = true := by decide +kernel
theorem part173286 : scan (.fork 59 deck) 1 7 4 f173286 5 60561 16506 = true := by decide +kernel
theorem part9120 : scan (.fork 59 deck) 1 7 5 f9120 4 561 1650 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part173280
  · apply takeCell
    · decide +kernel
    · exact part173281
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part173284
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part173286
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9121 : scan (.fork 59 deck) 1 7 5 f9121 4 1561 1651 = true := by decide +kernel
theorem part9122 : scan (.fork 59 deck) 1 7 5 f9122 4 2561 1652 = true := by decide +kernel
theorem part9123 : scan (.fork 59 deck) 1 7 5 f9123 4 3561 1653 = true := by decide +kernel
theorem part9124 : scan (.fork 59 deck) 1 7 5 f9124 4 4561 1654 = true := by decide +kernel
theorem part9126 : scan (.fork 59 deck) 1 7 5 f9126 4 6561 1656 = true := by decide +kernel
theorem part9127 : scan (.fork 59 deck) 1 7 5 f9127 4 7561 1657 = true := by decide +kernel
theorem part9129 : scan (.fork 59 deck) 1 7 5 f9129 4 9561 1659 = true := by decide +kernel
theorem part9130 : scan (.fork 59 deck) 1 7 5 f9130 4 10561 1660 = true := by decide +kernel
theorem part480 : scan (.fork 59 deck) 1 7 6 f480 3 561 165 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part9120
  · apply takeCell
    · decide +kernel
    · exact part9121
  · apply takeCell
    · decide +kernel
    · exact part9122
  · apply takeCell
    · decide +kernel
    · exact part9123
  · apply takeCell
    · decide +kernel
    · exact part9124
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9126
  · apply takeCell
    · decide +kernel
    · exact part9127
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9129
  · apply takeCell
    · decide +kernel
    · exact part9130
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9139 : scan (.fork 59 deck) 1 7 5 f9139 4 661 1660 = true := by decide +kernel
theorem part9140 : scan (.fork 59 deck) 1 7 5 f9140 4 1661 1661 = true := by decide +kernel
theorem part9141 : scan (.fork 59 deck) 1 7 5 f9141 4 2661 1662 = true := by decide +kernel
theorem part9142 : scan (.fork 59 deck) 1 7 5 f9142 4 3661 1663 = true := by decide +kernel
theorem part9143 : scan (.fork 59 deck) 1 7 5 f9143 4 4661 1664 = true := by decide +kernel
theorem part9144 : scan (.fork 59 deck) 1 7 5 f9144 4 5661 1665 = true := by decide +kernel
theorem part9145 : scan (.fork 59 deck) 1 7 5 f9145 4 6661 1666 = true := by decide +kernel
theorem part9146 : scan (.fork 59 deck) 1 7 5 f9146 4 7661 1667 = true := by decide +kernel
theorem part9147 : scan (.fork 59 deck) 1 7 5 f9147 4 8661 1668 = true := by decide +kernel
theorem part9148 : scan (.fork 59 deck) 1 7 5 f9148 4 9661 1669 = true := by decide +kernel
theorem part9149 : scan (.fork 59 deck) 1 7 5 f9149 4 10661 1670 = true := by decide +kernel
theorem part481 : scan (.fork 59 deck) 1 7 6 f481 3 661 166 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part9139
  · apply takeCell
    · decide +kernel
    · exact part9140
  · apply takeCell
    · decide +kernel
    · exact part9141
  · apply takeCell
    · decide +kernel
    · exact part9142
  · apply takeCell
    · decide +kernel
    · exact part9143
  · apply takeCell
    · decide +kernel
    · exact part9144
  · apply takeCell
    · decide +kernel
    · exact part9145
  · apply takeCell
    · decide +kernel
    · exact part9146
  · apply takeCell
    · decide +kernel
    · exact part9147
  · apply takeCell
    · decide +kernel
    · exact part9148
  · apply takeCell
    · decide +kernel
    · exact part9149
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9159 : scan (.fork 59 deck) 1 7 5 f9159 4 1761 1671 = true := by decide +kernel
theorem part9160 : scan (.fork 59 deck) 1 7 5 f9160 4 2761 1672 = true := by decide +kernel
theorem part9161 : scan (.fork 59 deck) 1 7 5 f9161 4 3761 1673 = true := by decide +kernel
theorem part9162 : scan (.fork 59 deck) 1 7 5 f9162 4 4761 1674 = true := by decide +kernel
theorem part9163 : scan (.fork 59 deck) 1 7 5 f9163 4 5761 1675 = true := by decide +kernel
theorem part9164 : scan (.fork 59 deck) 1 7 5 f9164 4 6761 1676 = true := by decide +kernel
theorem part9165 : scan (.fork 59 deck) 1 7 5 f9165 4 7761 1677 = true := by decide +kernel
theorem part9166 : scan (.fork 59 deck) 1 7 5 f9166 4 8761 1678 = true := by decide +kernel
theorem part174180 : scan (.fork 59 deck) 1 7 4 f174180 5 79761 16797 = true := by decide +kernel
theorem part174181 : scan (.fork 59 deck) 1 7 4 f174181 5 89761 16798 = true := by decide +kernel
theorem part174182 : scan (.fork 59 deck) 1 7 4 f174182 5 99761 16799 = true := by decide +kernel
theorem part174185 : scan (.fork 59 deck) 1 7 4 f174185 5 129761 16802 = true := by decide +kernel
theorem part174186 : scan (.fork 59 deck) 1 7 4 f174186 5 139761 16803 = true := by decide +kernel
theorem part174187 : scan (.fork 59 deck) 1 7 4 f174187 5 149761 16804 = true := by decide +kernel
theorem part174188 : scan (.fork 59 deck) 1 7 4 f174188 5 159761 16805 = true := by decide +kernel
theorem part9167 : scan (.fork 59 deck) 1 7 5 f9167 4 9761 1679 = true := by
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
    · exact part174180
  · apply takeCell
    · decide +kernel
    · exact part174181
  · apply takeCell
    · decide +kernel
    · exact part174182
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part174185
  · apply takeCell
    · decide +kernel
    · exact part174186
  · apply takeCell
    · decide +kernel
    · exact part174187
  · apply takeCell
    · decide +kernel
    · exact part174188
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9168 : scan (.fork 59 deck) 1 7 5 f9168 4 10761 1680 = true := by decide +kernel
theorem part9169 : scan (.fork 59 deck) 1 7 5 f9169 4 11761 1681 = true := by decide +kernel
theorem part9170 : scan (.fork 59 deck) 1 7 5 f9170 4 12761 1682 = true := by decide +kernel
theorem part482 : scan (.fork 59 deck) 1 7 6 f482 3 761 167 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9159
  · apply takeCell
    · decide +kernel
    · exact part9160
  · apply takeCell
    · decide +kernel
    · exact part9161
  · apply takeCell
    · decide +kernel
    · exact part9162
  · apply takeCell
    · decide +kernel
    · exact part9163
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
  · apply takeCell
    · decide +kernel
    · exact part9168
  · apply takeCell
    · decide +kernel
    · exact part9169
  · apply takeCell
    · decide +kernel
    · exact part9170
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9179 : scan (.fork 59 deck) 1 7 5 f9179 4 2861 1682 = true := by decide +kernel
theorem part9180 : scan (.fork 59 deck) 1 7 5 f9180 4 3861 1683 = true := by decide +kernel
theorem part174441 : scan (.fork 59 deck) 1 7 4 f174441 5 24861 16842 = true := by decide +kernel
theorem part174442 : scan (.fork 59 deck) 1 7 4 f174442 5 34861 16843 = true := by decide +kernel
theorem part174443 : scan (.fork 59 deck) 1 7 4 f174443 5 44861 16844 = true := by decide +kernel
theorem part174444 : scan (.fork 59 deck) 1 7 4 f174444 5 54861 16845 = true := by decide +kernel
theorem part174445 : scan (.fork 59 deck) 1 7 4 f174445 5 64861 16846 = true := by decide +kernel
theorem part174446 : scan (.fork 59 deck) 1 7 4 f174446 5 74861 16847 = true := by decide +kernel
theorem part174447 : scan (.fork 59 deck) 1 7 4 f174447 5 84861 16848 = true := by decide +kernel
theorem part174448 : scan (.fork 59 deck) 1 7 4 f174448 5 94861 16849 = true := by decide +kernel
theorem part9181 : scan (.fork 59 deck) 1 7 5 f9181 4 4861 1684 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part174441
  · apply takeCell
    · decide +kernel
    · exact part174442
  · apply takeCell
    · decide +kernel
    · exact part174443
  · apply takeCell
    · decide +kernel
    · exact part174444
  · apply takeCell
    · decide +kernel
    · exact part174445
  · apply takeCell
    · decide +kernel
    · exact part174446
  · apply takeCell
    · decide +kernel
    · exact part174447
  · apply takeCell
    · decide +kernel
    · exact part174448
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9182 : scan (.fork 59 deck) 1 7 5 f9182 4 5861 1685 = true := by decide +kernel
theorem part9183 : scan (.fork 59 deck) 1 7 5 f9183 4 6861 1686 = true := by decide +kernel
theorem part9184 : scan (.fork 59 deck) 1 7 5 f9184 4 7861 1687 = true := by decide +kernel
theorem part174520 : scan (.fork 59 deck) 1 7 4 f174520 5 58861 16885 = true := by decide +kernel
theorem part174521 : scan (.fork 59 deck) 1 7 4 f174521 5 68861 16886 = true := by decide +kernel
theorem part174522 : scan (.fork 59 deck) 1 7 4 f174522 5 78861 16887 = true := by decide +kernel
theorem part174523 : scan (.fork 59 deck) 1 7 4 f174523 5 88861 16888 = true := by decide +kernel
theorem part174524 : scan (.fork 59 deck) 1 7 4 f174524 5 98861 16889 = true := by decide +kernel
theorem part174525 : scan (.fork 59 deck) 1 7 4 f174525 5 108861 16890 = true := by decide +kernel
theorem part174526 : scan (.fork 59 deck) 1 7 4 f174526 5 118861 16891 = true := by decide +kernel
theorem part174529 : scan (.fork 59 deck) 1 7 4 f174529 5 148861 16894 = true := by decide +kernel
theorem part9185 : scan (.fork 59 deck) 1 7 5 f9185 4 8861 1688 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part174520
  · apply takeCell
    · decide +kernel
    · exact part174521
  · apply takeCell
    · decide +kernel
    · exact part174522
  · apply takeCell
    · decide +kernel
    · exact part174523
  · apply takeCell
    · decide +kernel
    · exact part174524
  · apply takeCell
    · decide +kernel
    · exact part174525
  · apply takeCell
    · decide +kernel
    · exact part174526
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part174529
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9186 : scan (.fork 59 deck) 1 7 5 f9186 4 9861 1689 = true := by decide +kernel
theorem part174563 : scan (.fork 59 deck) 1 7 4 f174563 5 110861 16910 = true := by decide +kernel
theorem part174567 : scan (.fork 59 deck) 1 7 4 f174567 5 150861 16914 = true := by decide +kernel
theorem part174568 : scan (.fork 59 deck) 1 7 4 f174568 5 160861 16915 = true := by decide +kernel
theorem part9187 : scan (.fork 59 deck) 1 7 5 f9187 4 10861 1690 = true := by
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
    · exact part174563
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part174567
  · apply takeCell
    · decide +kernel
    · exact part174568
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9188 : scan (.fork 59 deck) 1 7 5 f9188 4 11861 1691 = true := by decide +kernel
theorem part9189 : scan (.fork 59 deck) 1 7 5 f9189 4 12861 1692 = true := by decide +kernel
theorem part483 : scan (.fork 59 deck) 1 7 6 f483 3 861 168 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9179
  · apply takeCell
    · decide +kernel
    · exact part9180
  · apply takeCell
    · decide +kernel
    · exact part9181
  · apply takeCell
    · decide +kernel
    · exact part9182
  · apply takeCell
    · decide +kernel
    · exact part9183
  · apply takeCell
    · decide +kernel
    · exact part9184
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

theorem part9199 : scan (.fork 59 deck) 1 7 5 f9199 4 3961 1693 = true := by decide +kernel
theorem part9200 : scan (.fork 59 deck) 1 7 5 f9200 4 4961 1694 = true := by decide +kernel
theorem part9201 : scan (.fork 59 deck) 1 7 5 f9201 4 5961 1695 = true := by decide +kernel
theorem part9202 : scan (.fork 59 deck) 1 7 5 f9202 4 6961 1696 = true := by decide +kernel
theorem part9203 : scan (.fork 59 deck) 1 7 5 f9203 4 7961 1697 = true := by decide +kernel
theorem part9204 : scan (.fork 59 deck) 1 7 5 f9204 4 8961 1698 = true := by decide +kernel
theorem part9205 : scan (.fork 59 deck) 1 7 5 f9205 4 9961 1699 = true := by decide +kernel
theorem part9206 : scan (.fork 59 deck) 1 7 5 f9206 4 10961 1700 = true := by decide +kernel
theorem part9207 : scan (.fork 59 deck) 1 7 5 f9207 4 11961 1701 = true := by decide +kernel
theorem part9208 : scan (.fork 59 deck) 1 7 5 f9208 4 12961 1702 = true := by decide +kernel
theorem part9209 : scan (.fork 59 deck) 1 7 5 f9209 4 13961 1703 = true := by decide +kernel
theorem part9210 : scan (.fork 59 deck) 1 7 5 f9210 4 14961 1704 = true := by decide +kernel
theorem part484 : scan (.fork 59 deck) 1 7 6 f484 3 961 169 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9199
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
  · apply takeCell
    · decide +kernel
    · exact part9208
  · apply takeCell
    · decide +kernel
    · exact part9209
  · apply takeCell
    · decide +kernel
    · exact part9210
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9219 : scan (.fork 59 deck) 1 7 5 f9219 4 5061 1704 = true := by decide +kernel
theorem part9220 : scan (.fork 59 deck) 1 7 5 f9220 4 6061 1705 = true := by decide +kernel
theorem part9221 : scan (.fork 59 deck) 1 7 5 f9221 4 7061 1706 = true := by decide +kernel
theorem part9223 : scan (.fork 59 deck) 1 7 5 f9223 4 9061 1708 = true := by decide +kernel
theorem part9224 : scan (.fork 59 deck) 1 7 5 f9224 4 10061 1709 = true := by decide +kernel
theorem part9225 : scan (.fork 59 deck) 1 7 5 f9225 4 11061 1710 = true := by decide +kernel
theorem part9226 : scan (.fork 59 deck) 1 7 5 f9226 4 12061 1711 = true := by decide +kernel
theorem part9227 : scan (.fork 59 deck) 1 7 5 f9227 4 13061 1712 = true := by decide +kernel
theorem part9228 : scan (.fork 59 deck) 1 7 5 f9228 4 14061 1713 = true := by decide +kernel
theorem part9229 : scan (.fork 59 deck) 1 7 5 f9229 4 15061 1714 = true := by decide +kernel
theorem part9230 : scan (.fork 59 deck) 1 7 5 f9230 4 16061 1715 = true := by decide +kernel
theorem part485 : scan (.fork 59 deck) 1 7 6 f485 3 1061 170 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9219
  · apply takeCell
    · decide +kernel
    · exact part9220
  · apply takeCell
    · decide +kernel
    · exact part9221
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9223
  · apply takeCell
    · decide +kernel
    · exact part9224
  · apply takeCell
    · decide +kernel
    · exact part9225
  · apply takeCell
    · decide +kernel
    · exact part9226
  · apply takeCell
    · decide +kernel
    · exact part9227
  · apply takeCell
    · decide +kernel
    · exact part9228
  · apply takeCell
    · decide +kernel
    · exact part9229
  · apply takeCell
    · decide +kernel
    · exact part9230
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9239 : scan (.fork 59 deck) 1 7 5 f9239 4 6161 1715 = true := by decide +kernel
theorem part175560 : scan (.fork 59 deck) 1 7 4 f175560 5 7161 17160 = true := by decide +kernel
theorem part175561 : scan (.fork 59 deck) 1 7 4 f175561 5 17161 17161 = true := by decide +kernel
theorem part175564 : scan (.fork 59 deck) 1 7 4 f175564 5 47161 17164 = true := by decide +kernel
theorem part175568 : scan (.fork 59 deck) 1 7 4 f175568 5 87161 17168 = true := by decide +kernel
theorem part175569 : scan (.fork 59 deck) 1 7 4 f175569 5 97161 17169 = true := by decide +kernel
theorem part9240 : scan (.fork 59 deck) 1 7 5 f9240 4 7161 1716 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part175560
  · apply takeCell
    · decide +kernel
    · exact part175561
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part175564
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part175568
  · apply takeCell
    · decide +kernel
    · exact part175569
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9241 : scan (.fork 59 deck) 1 7 5 f9241 4 8161 1717 = true := by decide +kernel
theorem part9242 : scan (.fork 59 deck) 1 7 5 f9242 4 9161 1718 = true := by decide +kernel
theorem part9243 : scan (.fork 59 deck) 1 7 5 f9243 4 10161 1719 = true := by decide +kernel
theorem part9244 : scan (.fork 59 deck) 1 7 5 f9244 4 11161 1720 = true := by decide +kernel
theorem part9245 : scan (.fork 59 deck) 1 7 5 f9245 4 12161 1721 = true := by decide +kernel
theorem part9246 : scan (.fork 59 deck) 1 7 5 f9246 4 13161 1722 = true := by decide +kernel
theorem part9247 : scan (.fork 59 deck) 1 7 5 f9247 4 14161 1723 = true := by decide +kernel
theorem part9248 : scan (.fork 59 deck) 1 7 5 f9248 4 15161 1724 = true := by decide +kernel
theorem part9249 : scan (.fork 59 deck) 1 7 5 f9249 4 16161 1725 = true := by decide +kernel
theorem part9250 : scan (.fork 59 deck) 1 7 5 f9250 4 17161 1726 = true := by decide +kernel
theorem part486 : scan (.fork 59 deck) 1 7 6 f486 3 1161 171 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9239
  · apply takeCell
    · decide +kernel
    · exact part9240
  · apply takeCell
    · decide +kernel
    · exact part9241
  · apply takeCell
    · decide +kernel
    · exact part9242
  · apply takeCell
    · decide +kernel
    · exact part9243
  · apply takeCell
    · decide +kernel
    · exact part9244
  · apply takeCell
    · decide +kernel
    · exact part9245
  · apply takeCell
    · decide +kernel
    · exact part9246
  · apply takeCell
    · decide +kernel
    · exact part9247
  · apply takeCell
    · decide +kernel
    · exact part9248
  · apply takeCell
    · decide +kernel
    · exact part9249
  · apply takeCell
    · decide +kernel
    · exact part9250
  · decide +kernel
  · decide +kernel

theorem part9260 : scan (.fork 59 deck) 1 7 5 f9260 4 8261 1727 = true := by decide +kernel
theorem part9261 : scan (.fork 59 deck) 1 7 5 f9261 4 9261 1728 = true := by decide +kernel
theorem part9262 : scan (.fork 59 deck) 1 7 5 f9262 4 10261 1729 = true := by decide +kernel
theorem part9263 : scan (.fork 59 deck) 1 7 5 f9263 4 11261 1730 = true := by decide +kernel
theorem part9264 : scan (.fork 59 deck) 1 7 5 f9264 4 12261 1731 = true := by decide +kernel
theorem part176042 : scan (.fork 59 deck) 1 7 4 f176042 5 83261 17327 = true := by decide +kernel
theorem part176043 : scan (.fork 59 deck) 1 7 4 f176043 5 93261 17328 = true := by decide +kernel
theorem part176044 : scan (.fork 59 deck) 1 7 4 f176044 5 103261 17329 = true := by decide +kernel
theorem part176045 : scan (.fork 59 deck) 1 7 4 f176045 5 113261 17330 = true := by decide +kernel
theorem part176046 : scan (.fork 59 deck) 1 7 4 f176046 5 123261 17331 = true := by decide +kernel
theorem part176047 : scan (.fork 59 deck) 1 7 4 f176047 5 133261 17332 = true := by decide +kernel
theorem part9265 : scan (.fork 59 deck) 1 7 5 f9265 4 13261 1732 = true := by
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
    · exact part176042
  · apply takeCell
    · decide +kernel
    · exact part176043
  · apply takeCell
    · decide +kernel
    · exact part176044
  · apply takeCell
    · decide +kernel
    · exact part176045
  · apply takeCell
    · decide +kernel
    · exact part176046
  · apply takeCell
    · decide +kernel
    · exact part176047
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part176059 : scan (.fork 59 deck) 1 7 4 f176059 5 64261 17335 = true := by decide +kernel
theorem part176061 : scan (.fork 59 deck) 1 7 4 f176061 5 84261 17337 = true := by decide +kernel
theorem part176062 : scan (.fork 59 deck) 1 7 4 f176062 5 94261 17338 = true := by decide +kernel
theorem part176063 : scan (.fork 59 deck) 1 7 4 f176063 5 104261 17339 = true := by decide +kernel
theorem part176064 : scan (.fork 59 deck) 1 7 4 f176064 5 114261 17340 = true := by decide +kernel
theorem part176066 : scan (.fork 59 deck) 1 7 4 f176066 5 134261 17342 = true := by decide +kernel
theorem part176067 : scan (.fork 59 deck) 1 7 4 f176067 5 144261 17343 = true := by decide +kernel
theorem part176068 : scan (.fork 59 deck) 1 7 4 f176068 5 154261 17344 = true := by decide +kernel
theorem part9266 : scan (.fork 59 deck) 1 7 5 f9266 4 14261 1733 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176059
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176061
  · apply takeCell
    · decide +kernel
    · exact part176062
  · apply takeCell
    · decide +kernel
    · exact part176063
  · apply takeCell
    · decide +kernel
    · exact part176064
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176066
  · apply takeCell
    · decide +kernel
    · exact part176067
  · apply takeCell
    · decide +kernel
    · exact part176068
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9267 : scan (.fork 59 deck) 1 7 5 f9267 4 15261 1734 = true := by decide +kernel
theorem part9268 : scan (.fork 59 deck) 1 7 5 f9268 4 16261 1735 = true := by decide +kernel
theorem part9269 : scan (.fork 59 deck) 1 7 5 f9269 4 17261 1736 = true := by decide +kernel
theorem part9270 : scan (.fork 59 deck) 1 7 5 f9270 4 18261 1737 = true := by decide +kernel
theorem part487 : scan (.fork 59 deck) 1 7 6 f487 3 1261 172 = true := by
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
    · exact part9260
  · apply takeCell
    · decide +kernel
    · exact part9261
  · apply takeCell
    · decide +kernel
    · exact part9262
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
  · apply takeCell
    · decide +kernel
    · exact part9268
  · apply takeCell
    · decide +kernel
    · exact part9269
  · apply takeCell
    · decide +kernel
    · exact part9270
  · decide +kernel

theorem part9280 : scan (.fork 59 deck) 1 7 5 f9280 4 9361 1738 = true := by decide +kernel
theorem part9281 : scan (.fork 59 deck) 1 7 5 f9281 4 10361 1739 = true := by decide +kernel
theorem part176360 : scan (.fork 59 deck) 1 7 4 f176360 5 31361 17402 = true := by decide +kernel
theorem part176361 : scan (.fork 59 deck) 1 7 4 f176361 5 41361 17403 = true := by decide +kernel
theorem part176362 : scan (.fork 59 deck) 1 7 4 f176362 5 51361 17404 = true := by decide +kernel
theorem part176363 : scan (.fork 59 deck) 1 7 4 f176363 5 61361 17405 = true := by decide +kernel
theorem part176367 : scan (.fork 59 deck) 1 7 4 f176367 5 101361 17409 = true := by decide +kernel
theorem part176368 : scan (.fork 59 deck) 1 7 4 f176368 5 111361 17410 = true := by decide +kernel
theorem part176369 : scan (.fork 59 deck) 1 7 4 f176369 5 121361 17411 = true := by decide +kernel
theorem part9282 : scan (.fork 59 deck) 1 7 5 f9282 4 11361 1740 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176360
  · apply takeCell
    · decide +kernel
    · exact part176361
  · apply takeCell
    · decide +kernel
    · exact part176362
  · apply takeCell
    · decide +kernel
    · exact part176363
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176367
  · apply takeCell
    · decide +kernel
    · exact part176368
  · apply takeCell
    · decide +kernel
    · exact part176369
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9283 : scan (.fork 59 deck) 1 7 5 f9283 4 12361 1741 = true := by decide +kernel
theorem part9284 : scan (.fork 59 deck) 1 7 5 f9284 4 13361 1742 = true := by decide +kernel
theorem part9285 : scan (.fork 59 deck) 1 7 5 f9285 4 14361 1743 = true := by decide +kernel
theorem part9286 : scan (.fork 59 deck) 1 7 5 f9286 4 15361 1744 = true := by decide +kernel
theorem part9287 : scan (.fork 59 deck) 1 7 5 f9287 4 16361 1745 = true := by decide +kernel
theorem part9289 : scan (.fork 59 deck) 1 7 5 f9289 4 18361 1747 = true := by decide +kernel
theorem part488 : scan (.fork 59 deck) 1 7 6 f488 3 1361 173 = true := by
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
    · exact part9280
  · apply takeCell
    · decide +kernel
    · exact part9281
  · apply takeCell
    · decide +kernel
    · exact part9282
  · apply takeCell
    · decide +kernel
    · exact part9283
  · apply takeCell
    · decide +kernel
    · exact part9284
  · apply takeCell
    · decide +kernel
    · exact part9285
  · apply takeCell
    · decide +kernel
    · exact part9286
  · apply takeCell
    · decide +kernel
    · exact part9287
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9289
  · decide +kernel

theorem part9301 : scan (.fork 59 deck) 1 7 5 f9301 4 11461 1750 = true := by decide +kernel
theorem part9304 : scan (.fork 59 deck) 1 7 5 f9304 4 14461 1753 = true := by decide +kernel
theorem part176799 : scan (.fork 59 deck) 1 7 4 f176799 5 55461 17544 = true := by decide +kernel
theorem part176800 : scan (.fork 59 deck) 1 7 4 f176800 5 65461 17545 = true := by decide +kernel
theorem part176801 : scan (.fork 59 deck) 1 7 4 f176801 5 75461 17546 = true := by decide +kernel
theorem part176804 : scan (.fork 59 deck) 1 7 4 f176804 5 105461 17549 = true := by decide +kernel
theorem part176806 : scan (.fork 59 deck) 1 7 4 f176806 5 125461 17551 = true := by decide +kernel
theorem part176808 : scan (.fork 59 deck) 1 7 4 f176808 5 145461 17553 = true := by decide +kernel
theorem part9305 : scan (.fork 59 deck) 1 7 5 f9305 4 15461 1754 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176799
  · apply takeCell
    · decide +kernel
    · exact part176800
  · apply takeCell
    · decide +kernel
    · exact part176801
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176804
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176806
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part176808
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9306 : scan (.fork 59 deck) 1 7 5 f9306 4 16461 1755 = true := by decide +kernel
theorem part9307 : scan (.fork 59 deck) 1 7 5 f9307 4 17461 1756 = true := by decide +kernel
theorem part9308 : scan (.fork 59 deck) 1 7 5 f9308 4 18461 1757 = true := by decide +kernel
theorem part9309 : scan (.fork 59 deck) 1 7 5 f9309 4 19461 1758 = true := by decide +kernel
theorem part489 : scan (.fork 59 deck) 1 7 6 f489 3 1461 174 = true := by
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
    · exact part9301
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9304
  · apply takeCell
    · decide +kernel
    · exact part9305
  · apply takeCell
    · decide +kernel
    · exact part9306
  · apply takeCell
    · decide +kernel
    · exact part9307
  · apply takeCell
    · decide +kernel
    · exact part9308
  · apply takeCell
    · decide +kernel
    · exact part9309

theorem part9310 : scan (.fork 59 deck) 1 7 5 f9310 4 1561 1750 = true := by decide +kernel
theorem part9311 : scan (.fork 59 deck) 1 7 5 f9311 4 2561 1751 = true := by decide +kernel
theorem part9312 : scan (.fork 59 deck) 1 7 5 f9312 4 3561 1752 = true := by decide +kernel
theorem part9313 : scan (.fork 59 deck) 1 7 5 f9313 4 4561 1753 = true := by decide +kernel
theorem part9316 : scan (.fork 59 deck) 1 7 5 f9316 4 7561 1756 = true := by decide +kernel
theorem part9317 : scan (.fork 59 deck) 1 7 5 f9317 4 8561 1757 = true := by decide +kernel
theorem part9319 : scan (.fork 59 deck) 1 7 5 f9319 4 10561 1759 = true := by decide +kernel
theorem part490 : scan (.fork 59 deck) 1 7 6 f490 3 1561 175 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part9310
  · apply takeCell
    · decide +kernel
    · exact part9311
  · apply takeCell
    · decide +kernel
    · exact part9312
  · apply takeCell
    · decide +kernel
    · exact part9313
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9316
  · apply takeCell
    · decide +kernel
    · exact part9317
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9319
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part25 : scan (.fork 59 deck) 1 7 7 f25 2 61 16 = true := by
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

theorem part9490 : scan (.fork 59 deck) 1 7 5 f9490 4 9571 1759 = true := by decide +kernel
theorem part9491 : scan (.fork 59 deck) 1 7 5 f9491 4 10571 1760 = true := by decide +kernel
theorem part9492 : scan (.fork 59 deck) 1 7 5 f9492 4 11571 1761 = true := by decide +kernel
theorem part9493 : scan (.fork 59 deck) 1 7 5 f9493 4 12571 1762 = true := by decide +kernel
theorem part9494 : scan (.fork 59 deck) 1 7 5 f9494 4 13571 1763 = true := by decide +kernel
theorem part9496 : scan (.fork 59 deck) 1 7 5 f9496 4 15571 1765 = true := by decide +kernel
theorem part9497 : scan (.fork 59 deck) 1 7 5 f9497 4 16571 1766 = true := by decide +kernel
theorem part9499 : scan (.fork 59 deck) 1 7 5 f9499 4 18571 1768 = true := by decide +kernel
theorem part499 : scan (.fork 59 deck) 1 7 6 f499 3 571 175 = true := by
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
    · exact part9490
  · apply takeCell
    · decide +kernel
    · exact part9491
  · apply takeCell
    · decide +kernel
    · exact part9492
  · apply takeCell
    · decide +kernel
    · exact part9493
  · apply takeCell
    · decide +kernel
    · exact part9494
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9496
  · apply takeCell
    · decide +kernel
    · exact part9497
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9499

theorem part9500 : scan (.fork 59 deck) 1 7 5 f9500 4 671 1760 = true := by decide +kernel
theorem part9501 : scan (.fork 59 deck) 1 7 5 f9501 4 1671 1761 = true := by decide +kernel
theorem part180540 : scan (.fork 59 deck) 1 7 4 f180540 5 22671 17622 = true := by decide +kernel
theorem part180542 : scan (.fork 59 deck) 1 7 4 f180542 5 42671 17624 = true := by decide +kernel
theorem part180543 : scan (.fork 59 deck) 1 7 4 f180543 5 52671 17625 = true := by decide +kernel
theorem part180544 : scan (.fork 59 deck) 1 7 4 f180544 5 62671 17626 = true := by decide +kernel
theorem part180545 : scan (.fork 59 deck) 1 7 4 f180545 5 72671 17627 = true := by decide +kernel
theorem part180546 : scan (.fork 59 deck) 1 7 4 f180546 5 82671 17628 = true := by decide +kernel
theorem part9502 : scan (.fork 59 deck) 1 7 5 f9502 4 2671 1762 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part180540
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part180542
  · apply takeCell
    · decide +kernel
    · exact part180543
  · apply takeCell
    · decide +kernel
    · exact part180544
  · apply takeCell
    · decide +kernel
    · exact part180545
  · apply takeCell
    · decide +kernel
    · exact part180546
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9503 : scan (.fork 59 deck) 1 7 5 f9503 4 3671 1763 = true := by decide +kernel
theorem part9504 : scan (.fork 59 deck) 1 7 5 f9504 4 4671 1764 = true := by decide +kernel
theorem part9505 : scan (.fork 59 deck) 1 7 5 f9505 4 5671 1765 = true := by decide +kernel
theorem part9508 : scan (.fork 59 deck) 1 7 5 f9508 4 8671 1768 = true := by decide +kernel
theorem part9509 : scan (.fork 59 deck) 1 7 5 f9509 4 9671 1769 = true := by decide +kernel
theorem part9510 : scan (.fork 59 deck) 1 7 5 f9510 4 10671 1770 = true := by decide +kernel
theorem part500 : scan (.fork 59 deck) 1 7 6 f500 3 671 176 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part9503
  · apply takeCell
    · decide +kernel
    · exact part9504
  · apply takeCell
    · decide +kernel
    · exact part9505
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

theorem part180880 : scan (.fork 59 deck) 1 7 4 f180880 5 1771 17710 = true := by decide +kernel
theorem part180881 : scan (.fork 59 deck) 1 7 4 f180881 5 11771 17711 = true := by decide +kernel
theorem part180882 : scan (.fork 59 deck) 1 7 4 f180882 5 21771 17712 = true := by decide +kernel
theorem part180883 : scan (.fork 59 deck) 1 7 4 f180883 5 31771 17713 = true := by decide +kernel
theorem part180884 : scan (.fork 59 deck) 1 7 4 f180884 5 41771 17714 = true := by decide +kernel
theorem part9520 : scan (.fork 59 deck) 1 7 5 f9520 4 1771 1771 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part180880
  · apply takeCell
    · decide +kernel
    · exact part180881
  · apply takeCell
    · decide +kernel
    · exact part180882
  · apply takeCell
    · decide +kernel
    · exact part180883
  · apply takeCell
    · decide +kernel
    · exact part180884
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9521 : scan (.fork 59 deck) 1 7 5 f9521 4 2771 1772 = true := by decide +kernel
theorem part9522 : scan (.fork 59 deck) 1 7 5 f9522 4 3771 1773 = true := by decide +kernel
theorem part180942 : scan (.fork 59 deck) 1 7 4 f180942 5 54771 17745 = true := by decide +kernel
theorem part180943 : scan (.fork 59 deck) 1 7 4 f180943 5 64771 17746 = true := by decide +kernel
theorem part180944 : scan (.fork 59 deck) 1 7 4 f180944 5 74771 17747 = true := by decide +kernel
theorem part180945 : scan (.fork 59 deck) 1 7 4 f180945 5 84771 17748 = true := by decide +kernel
theorem part180946 : scan (.fork 59 deck) 1 7 4 f180946 5 94771 17749 = true := by decide +kernel
theorem part180947 : scan (.fork 59 deck) 1 7 4 f180947 5 104771 17750 = true := by decide +kernel
theorem part9523 : scan (.fork 59 deck) 1 7 5 f9523 4 4771 1774 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part180942
  · apply takeCell
    · decide +kernel
    · exact part180943
  · apply takeCell
    · decide +kernel
    · exact part180944
  · apply takeCell
    · decide +kernel
    · exact part180945
  · apply takeCell
    · decide +kernel
    · exact part180946
  · apply takeCell
    · decide +kernel
    · exact part180947
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9524 : scan (.fork 59 deck) 1 7 5 f9524 4 5771 1775 = true := by decide +kernel
theorem part180980 : scan (.fork 59 deck) 1 7 4 f180980 5 56771 17765 = true := by decide +kernel
theorem part180982 : scan (.fork 59 deck) 1 7 4 f180982 5 76771 17767 = true := by decide +kernel
theorem part180983 : scan (.fork 59 deck) 1 7 4 f180983 5 86771 17768 = true := by decide +kernel
theorem part180984 : scan (.fork 59 deck) 1 7 4 f180984 5 96771 17769 = true := by decide +kernel
theorem part180985 : scan (.fork 59 deck) 1 7 4 f180985 5 106771 17770 = true := by decide +kernel
theorem part9525 : scan (.fork 59 deck) 1 7 5 f9525 4 6771 1776 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part180980
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part180982
  · apply takeCell
    · decide +kernel
    · exact part180983
  · apply takeCell
    · decide +kernel
    · exact part180984
  · apply takeCell
    · decide +kernel
    · exact part180985
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9526 : scan (.fork 59 deck) 1 7 5 f9526 4 7771 1777 = true := by decide +kernel
theorem part9527 : scan (.fork 59 deck) 1 7 5 f9527 4 8771 1778 = true := by decide +kernel
theorem part9528 : scan (.fork 59 deck) 1 7 5 f9528 4 9771 1779 = true := by decide +kernel
theorem part501 : scan (.fork 59 deck) 1 7 6 f501 3 771 177 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part9526
  · apply takeCell
    · decide +kernel
    · exact part9527
  · apply takeCell
    · decide +kernel
    · exact part9528
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9540 : scan (.fork 59 deck) 1 7 5 f9540 4 2871 1782 = true := by decide +kernel
theorem part9541 : scan (.fork 59 deck) 1 7 5 f9541 4 3871 1783 = true := by decide +kernel
theorem part9542 : scan (.fork 59 deck) 1 7 5 f9542 4 4871 1784 = true := by decide +kernel
theorem part9543 : scan (.fork 59 deck) 1 7 5 f9543 4 5871 1785 = true := by decide +kernel
theorem part9545 : scan (.fork 59 deck) 1 7 5 f9545 4 7871 1787 = true := by decide +kernel
theorem part9546 : scan (.fork 59 deck) 1 7 5 f9546 4 8871 1788 = true := by decide +kernel
theorem part9547 : scan (.fork 59 deck) 1 7 5 f9547 4 9871 1789 = true := by decide +kernel
theorem part9548 : scan (.fork 59 deck) 1 7 5 f9548 4 10871 1790 = true := by decide +kernel
theorem part502 : scan (.fork 59 deck) 1 7 6 f502 3 871 178 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9540
  · apply takeCell
    · decide +kernel
    · exact part9541
  · apply takeCell
    · decide +kernel
    · exact part9542
  · apply takeCell
    · decide +kernel
    · exact part9543
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9545
  · apply takeCell
    · decide +kernel
    · exact part9546
  · apply takeCell
    · decide +kernel
    · exact part9547
  · apply takeCell
    · decide +kernel
    · exact part9548
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9559 : scan (.fork 59 deck) 1 7 5 f9559 4 2971 1792 = true := by decide +kernel
theorem part9560 : scan (.fork 59 deck) 1 7 5 f9560 4 3971 1793 = true := by decide +kernel
theorem part9561 : scan (.fork 59 deck) 1 7 5 f9561 4 4971 1794 = true := by decide +kernel
theorem part9562 : scan (.fork 59 deck) 1 7 5 f9562 4 5971 1795 = true := by decide +kernel
theorem part9563 : scan (.fork 59 deck) 1 7 5 f9563 4 6971 1796 = true := by decide +kernel
theorem part9564 : scan (.fork 59 deck) 1 7 5 f9564 4 7971 1797 = true := by decide +kernel
theorem part9565 : scan (.fork 59 deck) 1 7 5 f9565 4 8971 1798 = true := by decide +kernel
theorem part9566 : scan (.fork 59 deck) 1 7 5 f9566 4 9971 1799 = true := by decide +kernel
theorem part9567 : scan (.fork 59 deck) 1 7 5 f9567 4 10971 1800 = true := by decide +kernel
theorem part9568 : scan (.fork 59 deck) 1 7 5 f9568 4 11971 1801 = true := by decide +kernel
theorem part503 : scan (.fork 59 deck) 1 7 6 f503 3 971 179 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9559
  · apply takeCell
    · decide +kernel
    · exact part9560
  · apply takeCell
    · decide +kernel
    · exact part9561
  · apply takeCell
    · decide +kernel
    · exact part9562
  · apply takeCell
    · decide +kernel
    · exact part9563
  · apply takeCell
    · decide +kernel
    · exact part9564
  · apply takeCell
    · decide +kernel
    · exact part9565
  · apply takeCell
    · decide +kernel
    · exact part9566
  · apply takeCell
    · decide +kernel
    · exact part9567
  · apply takeCell
    · decide +kernel
    · exact part9568
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9579 : scan (.fork 59 deck) 1 7 5 f9579 4 4071 1803 = true := by decide +kernel
theorem part9580 : scan (.fork 59 deck) 1 7 5 f9580 4 5071 1804 = true := by decide +kernel
theorem part9581 : scan (.fork 59 deck) 1 7 5 f9581 4 6071 1805 = true := by decide +kernel
theorem part9582 : scan (.fork 59 deck) 1 7 5 f9582 4 7071 1806 = true := by decide +kernel
theorem part9583 : scan (.fork 59 deck) 1 7 5 f9583 4 8071 1807 = true := by decide +kernel
theorem part9584 : scan (.fork 59 deck) 1 7 5 f9584 4 9071 1808 = true := by decide +kernel
theorem part9585 : scan (.fork 59 deck) 1 7 5 f9585 4 10071 1809 = true := by decide +kernel
theorem part9586 : scan (.fork 59 deck) 1 7 5 f9586 4 11071 1810 = true := by decide +kernel
theorem part9588 : scan (.fork 59 deck) 1 7 5 f9588 4 13071 1812 = true := by decide +kernel
theorem part504 : scan (.fork 59 deck) 1 7 6 f504 3 1071 180 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9579
  · apply takeCell
    · decide +kernel
    · exact part9580
  · apply takeCell
    · decide +kernel
    · exact part9581
  · apply takeCell
    · decide +kernel
    · exact part9582
  · apply takeCell
    · decide +kernel
    · exact part9583
  · apply takeCell
    · decide +kernel
    · exact part9584
  · apply takeCell
    · decide +kernel
    · exact part9585
  · apply takeCell
    · decide +kernel
    · exact part9586
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9588
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part505 : scan (.fork 59 deck) 1 7 6 f505 3 1171 181 = true := by decide +kernel
theorem part9619 : scan (.fork 59 deck) 1 7 5 f9619 4 6271 1825 = true := by decide +kernel
theorem part9621 : scan (.fork 59 deck) 1 7 5 f9621 4 8271 1827 = true := by decide +kernel
theorem part9622 : scan (.fork 59 deck) 1 7 5 f9622 4 9271 1828 = true := by decide +kernel
theorem part9623 : scan (.fork 59 deck) 1 7 5 f9623 4 10271 1829 = true := by decide +kernel
theorem part9627 : scan (.fork 59 deck) 1 7 5 f9627 4 14271 1833 = true := by decide +kernel
theorem part506 : scan (.fork 59 deck) 1 7 6 f506 3 1271 182 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9619
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9621
  · apply takeCell
    · decide +kernel
    · exact part9622
  · apply takeCell
    · decide +kernel
    · exact part9623
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9627
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part507 : scan (.fork 59 deck) 1 7 6 f507 3 1371 183 = true := by decide +kernel
theorem part508 : scan (.fork 59 deck) 1 7 6 f508 3 1471 184 = true := by decide +kernel
theorem part509 : scan (.fork 59 deck) 1 7 6 f509 3 1571 185 = true := by decide +kernel
theorem part510 : scan (.fork 59 deck) 1 7 6 f510 3 1671 186 = true := by decide +kernel
theorem part26 : scan (.fork 59 deck) 1 7 7 f26 2 71 17 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part507
  · apply takeCell
    · decide +kernel
    · exact part508
  · apply takeCell
    · decide +kernel
    · exact part509
  · apply takeCell
    · decide +kernel
    · exact part510
  · decide +kernel
  · decide +kernel

theorem part519 : scan (.fork 59 deck) 1 7 6 f519 3 681 186 = true := by decide +kernel
theorem part9900 : scan (.fork 59 deck) 1 7 5 f9900 4 1881 1881 = true := by decide +kernel
theorem part9902 : scan (.fork 59 deck) 1 7 5 f9902 4 3881 1883 = true := by decide +kernel
theorem part9903 : scan (.fork 59 deck) 1 7 5 f9903 4 4881 1884 = true := by decide +kernel
theorem part9905 : scan (.fork 59 deck) 1 7 5 f9905 4 6881 1886 = true := by decide +kernel
theorem part9906 : scan (.fork 59 deck) 1 7 5 f9906 4 7881 1887 = true := by decide +kernel
theorem part9907 : scan (.fork 59 deck) 1 7 5 f9907 4 8881 1888 = true := by decide +kernel
theorem part9908 : scan (.fork 59 deck) 1 7 5 f9908 4 9881 1889 = true := by decide +kernel
theorem part521 : scan (.fork 59 deck) 1 7 6 f521 3 881 188 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9900
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9902
  · apply takeCell
    · decide +kernel
    · exact part9903
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9905
  · apply takeCell
    · decide +kernel
    · exact part9906
  · apply takeCell
    · decide +kernel
    · exact part9907
  · apply takeCell
    · decide +kernel
    · exact part9908
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9920 : scan (.fork 59 deck) 1 7 5 f9920 4 2981 1892 = true := by decide +kernel
theorem part9921 : scan (.fork 59 deck) 1 7 5 f9921 4 3981 1893 = true := by decide +kernel
theorem part9922 : scan (.fork 59 deck) 1 7 5 f9922 4 4981 1894 = true := by decide +kernel
theorem part9923 : scan (.fork 59 deck) 1 7 5 f9923 4 5981 1895 = true := by decide +kernel
theorem part9924 : scan (.fork 59 deck) 1 7 5 f9924 4 6981 1896 = true := by decide +kernel
theorem part522 : scan (.fork 59 deck) 1 7 6 f522 3 981 189 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9920
  · apply takeCell
    · decide +kernel
    · exact part9921
  · apply takeCell
    · decide +kernel
    · exact part9922
  · apply takeCell
    · decide +kernel
    · exact part9923
  · apply takeCell
    · decide +kernel
    · exact part9924
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9939 : scan (.fork 59 deck) 1 7 5 f9939 4 3081 1902 = true := by decide +kernel
theorem part9940 : scan (.fork 59 deck) 1 7 5 f9940 4 4081 1903 = true := by decide +kernel
theorem part9941 : scan (.fork 59 deck) 1 7 5 f9941 4 5081 1904 = true := by decide +kernel
theorem part9942 : scan (.fork 59 deck) 1 7 5 f9942 4 6081 1905 = true := by decide +kernel
theorem part9943 : scan (.fork 59 deck) 1 7 5 f9943 4 7081 1906 = true := by decide +kernel
theorem part9944 : scan (.fork 59 deck) 1 7 5 f9944 4 8081 1907 = true := by decide +kernel
theorem part9945 : scan (.fork 59 deck) 1 7 5 f9945 4 9081 1908 = true := by decide +kernel
theorem part9946 : scan (.fork 59 deck) 1 7 5 f9946 4 10081 1909 = true := by decide +kernel
theorem part9947 : scan (.fork 59 deck) 1 7 5 f9947 4 11081 1910 = true := by decide +kernel
theorem part9948 : scan (.fork 59 deck) 1 7 5 f9948 4 12081 1911 = true := by decide +kernel
theorem part523 : scan (.fork 59 deck) 1 7 6 f523 3 1081 190 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9939
  · apply takeCell
    · decide +kernel
    · exact part9940
  · apply takeCell
    · decide +kernel
    · exact part9941
  · apply takeCell
    · decide +kernel
    · exact part9942
  · apply takeCell
    · decide +kernel
    · exact part9943
  · apply takeCell
    · decide +kernel
    · exact part9944
  · apply takeCell
    · decide +kernel
    · exact part9945
  · apply takeCell
    · decide +kernel
    · exact part9946
  · apply takeCell
    · decide +kernel
    · exact part9947
  · apply takeCell
    · decide +kernel
    · exact part9948
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9959 : scan (.fork 59 deck) 1 7 5 f9959 4 4181 1913 = true := by decide +kernel
theorem part9960 : scan (.fork 59 deck) 1 7 5 f9960 4 5181 1914 = true := by decide +kernel
theorem part189262 : scan (.fork 59 deck) 1 7 4 f189262 5 36181 19153 = true := by decide +kernel
theorem part189263 : scan (.fork 59 deck) 1 7 4 f189263 5 46181 19154 = true := by decide +kernel
theorem part189264 : scan (.fork 59 deck) 1 7 4 f189264 5 56181 19155 = true := by decide +kernel
theorem part189265 : scan (.fork 59 deck) 1 7 4 f189265 5 66181 19156 = true := by decide +kernel
theorem part189268 : scan (.fork 59 deck) 1 7 4 f189268 5 96181 19159 = true := by decide +kernel
theorem part9961 : scan (.fork 59 deck) 1 7 5 f9961 4 6181 1915 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part189262
  · apply takeCell
    · decide +kernel
    · exact part189263
  · apply takeCell
    · decide +kernel
    · exact part189264
  · apply takeCell
    · decide +kernel
    · exact part189265
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part189268
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9962 : scan (.fork 59 deck) 1 7 5 f9962 4 7181 1916 = true := by decide +kernel
theorem part9963 : scan (.fork 59 deck) 1 7 5 f9963 4 8181 1917 = true := by decide +kernel
theorem part9964 : scan (.fork 59 deck) 1 7 5 f9964 4 9181 1918 = true := by decide +kernel
theorem part9965 : scan (.fork 59 deck) 1 7 5 f9965 4 10181 1919 = true := by decide +kernel
theorem part9966 : scan (.fork 59 deck) 1 7 5 f9966 4 11181 1920 = true := by decide +kernel
theorem part9967 : scan (.fork 59 deck) 1 7 5 f9967 4 12181 1921 = true := by decide +kernel
theorem part524 : scan (.fork 59 deck) 1 7 6 f524 3 1181 191 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9959
  · apply takeCell
    · decide +kernel
    · exact part9960
  · apply takeCell
    · decide +kernel
    · exact part9961
  · apply takeCell
    · decide +kernel
    · exact part9962
  · apply takeCell
    · decide +kernel
    · exact part9963
  · apply takeCell
    · decide +kernel
    · exact part9964
  · apply takeCell
    · decide +kernel
    · exact part9965
  · apply takeCell
    · decide +kernel
    · exact part9966
  · apply takeCell
    · decide +kernel
    · exact part9967
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9985 : scan (.fork 59 deck) 1 7 5 f9985 4 11281 1930 = true := by decide +kernel
theorem part9986 : scan (.fork 59 deck) 1 7 5 f9986 4 12281 1931 = true := by decide +kernel
theorem part9987 : scan (.fork 59 deck) 1 7 5 f9987 4 13281 1932 = true := by decide +kernel
theorem part9988 : scan (.fork 59 deck) 1 7 5 f9988 4 14281 1933 = true := by decide +kernel
theorem part525 : scan (.fork 59 deck) 1 7 6 f525 3 1281 192 = true := by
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
    · exact part9985
  · apply takeCell
    · decide +kernel
    · exact part9986
  · apply takeCell
    · decide +kernel
    · exact part9987
  · apply takeCell
    · decide +kernel
    · exact part9988
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part9999 : scan (.fork 59 deck) 1 7 5 f9999 4 6381 1935 = true := by decide +kernel
theorem part10001 : scan (.fork 59 deck) 1 7 5 f10001 4 8381 1937 = true := by decide +kernel
theorem part10002 : scan (.fork 59 deck) 1 7 5 f10002 4 9381 1938 = true := by decide +kernel
theorem part10003 : scan (.fork 59 deck) 1 7 5 f10003 4 10381 1939 = true := by decide +kernel
theorem part10004 : scan (.fork 59 deck) 1 7 5 f10004 4 11381 1940 = true := by decide +kernel
theorem part10005 : scan (.fork 59 deck) 1 7 5 f10005 4 12381 1941 = true := by decide +kernel
theorem part10006 : scan (.fork 59 deck) 1 7 5 f10006 4 13381 1942 = true := by decide +kernel
theorem part10007 : scan (.fork 59 deck) 1 7 5 f10007 4 14381 1943 = true := by decide +kernel
theorem part10008 : scan (.fork 59 deck) 1 7 5 f10008 4 15381 1944 = true := by decide +kernel
theorem part10009 : scan (.fork 59 deck) 1 7 5 f10009 4 16381 1945 = true := by decide +kernel
theorem part526 : scan (.fork 59 deck) 1 7 6 f526 3 1381 193 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part9999
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10001
  · apply takeCell
    · decide +kernel
    · exact part10002
  · apply takeCell
    · decide +kernel
    · exact part10003
  · apply takeCell
    · decide +kernel
    · exact part10004
  · apply takeCell
    · decide +kernel
    · exact part10005
  · apply takeCell
    · decide +kernel
    · exact part10006
  · apply takeCell
    · decide +kernel
    · exact part10007
  · apply takeCell
    · decide +kernel
    · exact part10008
  · apply takeCell
    · decide +kernel
    · exact part10009
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10019 : scan (.fork 59 deck) 1 7 5 f10019 4 7481 1946 = true := by decide +kernel
theorem part10022 : scan (.fork 59 deck) 1 7 5 f10022 4 10481 1949 = true := by decide +kernel
theorem part10023 : scan (.fork 59 deck) 1 7 5 f10023 4 11481 1950 = true := by decide +kernel
theorem part10024 : scan (.fork 59 deck) 1 7 5 f10024 4 12481 1951 = true := by decide +kernel
theorem part10025 : scan (.fork 59 deck) 1 7 5 f10025 4 13481 1952 = true := by decide +kernel
theorem part10026 : scan (.fork 59 deck) 1 7 5 f10026 4 14481 1953 = true := by decide +kernel
theorem part10027 : scan (.fork 59 deck) 1 7 5 f10027 4 15481 1954 = true := by decide +kernel
theorem part10029 : scan (.fork 59 deck) 1 7 5 f10029 4 17481 1956 = true := by decide +kernel
theorem part527 : scan (.fork 59 deck) 1 7 6 f527 3 1481 194 = true := by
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
    · exact part10019
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10022
  · apply takeCell
    · decide +kernel
    · exact part10023
  · apply takeCell
    · decide +kernel
    · exact part10024
  · apply takeCell
    · decide +kernel
    · exact part10025
  · apply takeCell
    · decide +kernel
    · exact part10026
  · apply takeCell
    · decide +kernel
    · exact part10027
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10029
  · decide +kernel
  · decide +kernel

theorem part10040 : scan (.fork 59 deck) 1 7 5 f10040 4 9581 1958 = true := by decide +kernel
theorem part10042 : scan (.fork 59 deck) 1 7 5 f10042 4 11581 1960 = true := by decide +kernel
theorem part10044 : scan (.fork 59 deck) 1 7 5 f10044 4 13581 1962 = true := by decide +kernel
theorem part10045 : scan (.fork 59 deck) 1 7 5 f10045 4 14581 1963 = true := by decide +kernel
theorem part10048 : scan (.fork 59 deck) 1 7 5 f10048 4 17581 1966 = true := by decide +kernel
theorem part10049 : scan (.fork 59 deck) 1 7 5 f10049 4 18581 1967 = true := by decide +kernel
theorem part528 : scan (.fork 59 deck) 1 7 6 f528 3 1581 195 = true := by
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
    · exact part10040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10044
  · apply takeCell
    · decide +kernel
    · exact part10045
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10048
  · apply takeCell
    · decide +kernel
    · exact part10049
  · decide +kernel

theorem part529 : scan (.fork 59 deck) 1 7 6 f529 3 1681 196 = true := by decide +kernel
theorem part530 : scan (.fork 59 deck) 1 7 6 f530 3 1781 197 = true := by decide +kernel
theorem part27 : scan (.fork 59 deck) 1 7 7 f27 2 81 18 = true := by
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
    · exact part519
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

theorem part540 : scan (.fork 59 deck) 1 7 6 f540 3 891 198 = true := by decide +kernel
theorem part10280 : scan (.fork 59 deck) 1 7 5 f10280 4 1991 1991 = true := by decide +kernel
theorem part10281 : scan (.fork 59 deck) 1 7 5 f10281 4 2991 1992 = true := by decide +kernel
theorem part10282 : scan (.fork 59 deck) 1 7 5 f10282 4 3991 1993 = true := by decide +kernel
theorem part10283 : scan (.fork 59 deck) 1 7 5 f10283 4 4991 1994 = true := by decide +kernel
theorem part10284 : scan (.fork 59 deck) 1 7 5 f10284 4 5991 1995 = true := by decide +kernel
theorem part10285 : scan (.fork 59 deck) 1 7 5 f10285 4 6991 1996 = true := by decide +kernel
theorem part10286 : scan (.fork 59 deck) 1 7 5 f10286 4 7991 1997 = true := by decide +kernel
theorem part10287 : scan (.fork 59 deck) 1 7 5 f10287 4 8991 1998 = true := by decide +kernel
theorem part10288 : scan (.fork 59 deck) 1 7 5 f10288 4 9991 1999 = true := by decide +kernel
theorem part541 : scan (.fork 59 deck) 1 7 6 f541 3 991 199 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10280
  · apply takeCell
    · decide +kernel
    · exact part10281
  · apply takeCell
    · decide +kernel
    · exact part10282
  · apply takeCell
    · decide +kernel
    · exact part10283
  · apply takeCell
    · decide +kernel
    · exact part10284
  · apply takeCell
    · decide +kernel
    · exact part10285
  · apply takeCell
    · decide +kernel
    · exact part10286
  · apply takeCell
    · decide +kernel
    · exact part10287
  · apply takeCell
    · decide +kernel
    · exact part10288
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10299 : scan (.fork 59 deck) 1 7 5 f10299 4 2091 2001 = true := by decide +kernel
theorem part10300 : scan (.fork 59 deck) 1 7 5 f10300 4 3091 2002 = true := by decide +kernel
theorem part10301 : scan (.fork 59 deck) 1 7 5 f10301 4 4091 2003 = true := by decide +kernel
theorem part10302 : scan (.fork 59 deck) 1 7 5 f10302 4 5091 2004 = true := by decide +kernel
theorem part10303 : scan (.fork 59 deck) 1 7 5 f10303 4 6091 2005 = true := by decide +kernel
theorem part10304 : scan (.fork 59 deck) 1 7 5 f10304 4 7091 2006 = true := by decide +kernel
theorem part10305 : scan (.fork 59 deck) 1 7 5 f10305 4 8091 2007 = true := by decide +kernel
theorem part10306 : scan (.fork 59 deck) 1 7 5 f10306 4 9091 2008 = true := by decide +kernel
theorem part10307 : scan (.fork 59 deck) 1 7 5 f10307 4 10091 2009 = true := by decide +kernel
theorem part10308 : scan (.fork 59 deck) 1 7 5 f10308 4 11091 2010 = true := by decide +kernel
theorem part542 : scan (.fork 59 deck) 1 7 6 f542 3 1091 200 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10299
  · apply takeCell
    · decide +kernel
    · exact part10300
  · apply takeCell
    · decide +kernel
    · exact part10301
  · apply takeCell
    · decide +kernel
    · exact part10302
  · apply takeCell
    · decide +kernel
    · exact part10303
  · apply takeCell
    · decide +kernel
    · exact part10304
  · apply takeCell
    · decide +kernel
    · exact part10305
  · apply takeCell
    · decide +kernel
    · exact part10306
  · apply takeCell
    · decide +kernel
    · exact part10307
  · apply takeCell
    · decide +kernel
    · exact part10308
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10319 : scan (.fork 59 deck) 1 7 5 f10319 4 3191 2012 = true := by decide +kernel
theorem part10320 : scan (.fork 59 deck) 1 7 5 f10320 4 4191 2013 = true := by decide +kernel
theorem part10322 : scan (.fork 59 deck) 1 7 5 f10322 4 6191 2015 = true := by decide +kernel
theorem part10324 : scan (.fork 59 deck) 1 7 5 f10324 4 8191 2017 = true := by decide +kernel
theorem part10326 : scan (.fork 59 deck) 1 7 5 f10326 4 10191 2019 = true := by decide +kernel
theorem part10327 : scan (.fork 59 deck) 1 7 5 f10327 4 11191 2020 = true := by decide +kernel
theorem part10328 : scan (.fork 59 deck) 1 7 5 f10328 4 12191 2021 = true := by decide +kernel
theorem part543 : scan (.fork 59 deck) 1 7 6 f543 3 1191 201 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10319
  · apply takeCell
    · decide +kernel
    · exact part10320
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10322
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10324
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10326
  · apply takeCell
    · decide +kernel
    · exact part10327
  · apply takeCell
    · decide +kernel
    · exact part10328
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10340 : scan (.fork 59 deck) 1 7 5 f10340 4 5291 2024 = true := by decide +kernel
theorem part10341 : scan (.fork 59 deck) 1 7 5 f10341 4 6291 2025 = true := by decide +kernel
theorem part10342 : scan (.fork 59 deck) 1 7 5 f10342 4 7291 2026 = true := by decide +kernel
theorem part10343 : scan (.fork 59 deck) 1 7 5 f10343 4 8291 2027 = true := by decide +kernel
theorem part10344 : scan (.fork 59 deck) 1 7 5 f10344 4 9291 2028 = true := by decide +kernel
theorem part10345 : scan (.fork 59 deck) 1 7 5 f10345 4 10291 2029 = true := by decide +kernel
theorem part10346 : scan (.fork 59 deck) 1 7 5 f10346 4 11291 2030 = true := by decide +kernel
theorem part10347 : scan (.fork 59 deck) 1 7 5 f10347 4 12291 2031 = true := by decide +kernel
theorem part10348 : scan (.fork 59 deck) 1 7 5 f10348 4 13291 2032 = true := by decide +kernel
theorem part10350 : scan (.fork 59 deck) 1 7 5 f10350 4 15291 2034 = true := by decide +kernel
theorem part544 : scan (.fork 59 deck) 1 7 6 f544 3 1291 202 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10340
  · apply takeCell
    · decide +kernel
    · exact part10341
  · apply takeCell
    · decide +kernel
    · exact part10342
  · apply takeCell
    · decide +kernel
    · exact part10343
  · apply takeCell
    · decide +kernel
    · exact part10344
  · apply takeCell
    · decide +kernel
    · exact part10345
  · apply takeCell
    · decide +kernel
    · exact part10346
  · apply takeCell
    · decide +kernel
    · exact part10347
  · apply takeCell
    · decide +kernel
    · exact part10348
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10350
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10361 : scan (.fork 59 deck) 1 7 5 f10361 4 7391 2036 = true := by decide +kernel
theorem part10364 : scan (.fork 59 deck) 1 7 5 f10364 4 10391 2039 = true := by decide +kernel
theorem part10365 : scan (.fork 59 deck) 1 7 5 f10365 4 11391 2040 = true := by decide +kernel
theorem part10366 : scan (.fork 59 deck) 1 7 5 f10366 4 12391 2041 = true := by decide +kernel
theorem part10367 : scan (.fork 59 deck) 1 7 5 f10367 4 13391 2042 = true := by decide +kernel
theorem part10368 : scan (.fork 59 deck) 1 7 5 f10368 4 14391 2043 = true := by decide +kernel
theorem part545 : scan (.fork 59 deck) 1 7 6 f545 3 1391 203 = true := by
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
    · exact part10361
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10364
  · apply takeCell
    · decide +kernel
    · exact part10365
  · apply takeCell
    · decide +kernel
    · exact part10366
  · apply takeCell
    · decide +kernel
    · exact part10367
  · apply takeCell
    · decide +kernel
    · exact part10368
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10381 : scan (.fork 59 deck) 1 7 5 f10381 4 8491 2047 = true := by decide +kernel
theorem part10382 : scan (.fork 59 deck) 1 7 5 f10382 4 9491 2048 = true := by decide +kernel
theorem part10383 : scan (.fork 59 deck) 1 7 5 f10383 4 10491 2049 = true := by decide +kernel
theorem part10384 : scan (.fork 59 deck) 1 7 5 f10384 4 11491 2050 = true := by decide +kernel
theorem part10385 : scan (.fork 59 deck) 1 7 5 f10385 4 12491 2051 = true := by decide +kernel
theorem part10386 : scan (.fork 59 deck) 1 7 5 f10386 4 13491 2052 = true := by decide +kernel
theorem part10387 : scan (.fork 59 deck) 1 7 5 f10387 4 14491 2053 = true := by decide +kernel
theorem part10388 : scan (.fork 59 deck) 1 7 5 f10388 4 15491 2054 = true := by decide +kernel
theorem part10389 : scan (.fork 59 deck) 1 7 5 f10389 4 16491 2055 = true := by decide +kernel
theorem part546 : scan (.fork 59 deck) 1 7 6 f546 3 1491 204 = true := by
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
    · exact part10381
  · apply takeCell
    · decide +kernel
    · exact part10382
  · apply takeCell
    · decide +kernel
    · exact part10383
  · apply takeCell
    · decide +kernel
    · exact part10384
  · apply takeCell
    · decide +kernel
    · exact part10385
  · apply takeCell
    · decide +kernel
    · exact part10386
  · apply takeCell
    · decide +kernel
    · exact part10387
  · apply takeCell
    · decide +kernel
    · exact part10388
  · apply takeCell
    · decide +kernel
    · exact part10389
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10401 : scan (.fork 59 deck) 1 7 5 f10401 4 9591 2058 = true := by decide +kernel
theorem part10402 : scan (.fork 59 deck) 1 7 5 f10402 4 10591 2059 = true := by decide +kernel
theorem part10403 : scan (.fork 59 deck) 1 7 5 f10403 4 11591 2060 = true := by decide +kernel
theorem part10405 : scan (.fork 59 deck) 1 7 5 f10405 4 13591 2062 = true := by decide +kernel
theorem part10406 : scan (.fork 59 deck) 1 7 5 f10406 4 14591 2063 = true := by decide +kernel
theorem part10408 : scan (.fork 59 deck) 1 7 5 f10408 4 16591 2065 = true := by decide +kernel
theorem part547 : scan (.fork 59 deck) 1 7 6 f547 3 1591 205 = true := by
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
    · exact part10401
  · apply takeCell
    · decide +kernel
    · exact part10402
  · apply takeCell
    · decide +kernel
    · exact part10403
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10405
  · apply takeCell
    · decide +kernel
    · exact part10406
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10408
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10421 : scan (.fork 59 deck) 1 7 5 f10421 4 10691 2069 = true := by decide +kernel
theorem part10422 : scan (.fork 59 deck) 1 7 5 f10422 4 11691 2070 = true := by decide +kernel
theorem part10423 : scan (.fork 59 deck) 1 7 5 f10423 4 12691 2071 = true := by decide +kernel
theorem part10426 : scan (.fork 59 deck) 1 7 5 f10426 4 15691 2074 = true := by decide +kernel
theorem part10427 : scan (.fork 59 deck) 1 7 5 f10427 4 16691 2075 = true := by decide +kernel
theorem part10428 : scan (.fork 59 deck) 1 7 5 f10428 4 17691 2076 = true := by decide +kernel
theorem part10429 : scan (.fork 59 deck) 1 7 5 f10429 4 18691 2077 = true := by decide +kernel
theorem part548 : scan (.fork 59 deck) 1 7 6 f548 3 1691 206 = true := by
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
    · exact part10421
  · apply takeCell
    · decide +kernel
    · exact part10422
  · apply takeCell
    · decide +kernel
    · exact part10423
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10426
  · apply takeCell
    · decide +kernel
    · exact part10427
  · apply takeCell
    · decide +kernel
    · exact part10428
  · apply takeCell
    · decide +kernel
    · exact part10429
  · decide +kernel

theorem part10440 : scan (.fork 59 deck) 1 7 5 f10440 4 10791 2079 = true := by decide +kernel
theorem part10441 : scan (.fork 59 deck) 1 7 5 f10441 4 11791 2080 = true := by decide +kernel
theorem part10442 : scan (.fork 59 deck) 1 7 5 f10442 4 12791 2081 = true := by decide +kernel
theorem part10443 : scan (.fork 59 deck) 1 7 5 f10443 4 13791 2082 = true := by decide +kernel
theorem part10444 : scan (.fork 59 deck) 1 7 5 f10444 4 14791 2083 = true := by decide +kernel
theorem part10445 : scan (.fork 59 deck) 1 7 5 f10445 4 15791 2084 = true := by decide +kernel
theorem part10446 : scan (.fork 59 deck) 1 7 5 f10446 4 16791 2085 = true := by decide +kernel
theorem part10447 : scan (.fork 59 deck) 1 7 5 f10447 4 17791 2086 = true := by decide +kernel
theorem part10448 : scan (.fork 59 deck) 1 7 5 f10448 4 18791 2087 = true := by decide +kernel
theorem part10449 : scan (.fork 59 deck) 1 7 5 f10449 4 19791 2088 = true := by decide +kernel
theorem part549 : scan (.fork 59 deck) 1 7 6 f549 3 1791 207 = true := by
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
    · exact part10440
  · apply takeCell
    · decide +kernel
    · exact part10441
  · apply takeCell
    · decide +kernel
    · exact part10442
  · apply takeCell
    · decide +kernel
    · exact part10443
  · apply takeCell
    · decide +kernel
    · exact part10444
  · apply takeCell
    · decide +kernel
    · exact part10445
  · apply takeCell
    · decide +kernel
    · exact part10446
  · apply takeCell
    · decide +kernel
    · exact part10447
  · apply takeCell
    · decide +kernel
    · exact part10448
  · apply takeCell
    · decide +kernel
    · exact part10449

theorem part28 : scan (.fork 59 deck) 1 7 7 f28 2 91 19 = true := by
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
    · exact part540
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

theorem part559 : scan (.fork 59 deck) 1 7 6 f559 3 901 208 = true := by decide +kernel
theorem part560 : scan (.fork 59 deck) 1 7 6 f560 3 1001 209 = true := by decide +kernel
theorem part10661 : scan (.fork 59 deck) 1 7 5 f10661 4 3101 2102 = true := by decide +kernel
theorem part10662 : scan (.fork 59 deck) 1 7 5 f10662 4 4101 2103 = true := by decide +kernel
theorem part10663 : scan (.fork 59 deck) 1 7 5 f10663 4 5101 2104 = true := by decide +kernel
theorem part10664 : scan (.fork 59 deck) 1 7 5 f10664 4 6101 2105 = true := by decide +kernel
theorem part10669 : scan (.fork 59 deck) 1 7 5 f10669 4 11101 2110 = true := by decide +kernel
theorem part561 : scan (.fork 59 deck) 1 7 6 f561 3 1101 210 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10661
  · apply takeCell
    · decide +kernel
    · exact part10662
  · apply takeCell
    · decide +kernel
    · exact part10663
  · apply takeCell
    · decide +kernel
    · exact part10664
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10669
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10679 : scan (.fork 59 deck) 1 7 5 f10679 4 2201 2111 = true := by decide +kernel
theorem part202921 : scan (.fork 59 deck) 1 7 4 f202921 5 13201 21121 = true := by decide +kernel
theorem part202922 : scan (.fork 59 deck) 1 7 4 f202922 5 23201 21122 = true := by decide +kernel
theorem part202923 : scan (.fork 59 deck) 1 7 4 f202923 5 33201 21123 = true := by decide +kernel
theorem part202924 : scan (.fork 59 deck) 1 7 4 f202924 5 43201 21124 = true := by decide +kernel
theorem part202930 : scan (.fork 59 deck) 1 7 4 f202930 5 103201 21130 = true := by decide +kernel
theorem part10680 : scan (.fork 59 deck) 1 7 5 f10680 4 3201 2112 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part202921
  · apply takeCell
    · decide +kernel
    · exact part202922
  · apply takeCell
    · decide +kernel
    · exact part202923
  · apply takeCell
    · decide +kernel
    · exact part202924
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part202930
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10681 : scan (.fork 59 deck) 1 7 5 f10681 4 4201 2113 = true := by decide +kernel
theorem part10682 : scan (.fork 59 deck) 1 7 5 f10682 4 5201 2114 = true := by decide +kernel
theorem part10687 : scan (.fork 59 deck) 1 7 5 f10687 4 10201 2119 = true := by decide +kernel
theorem part10688 : scan (.fork 59 deck) 1 7 5 f10688 4 11201 2120 = true := by decide +kernel
theorem part562 : scan (.fork 59 deck) 1 7 6 f562 3 1201 211 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10679
  · apply takeCell
    · decide +kernel
    · exact part10680
  · apply takeCell
    · decide +kernel
    · exact part10681
  · apply takeCell
    · decide +kernel
    · exact part10682
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10687
  · apply takeCell
    · decide +kernel
    · exact part10688
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part563 : scan (.fork 59 deck) 1 7 6 f563 3 1301 212 = true := by decide +kernel
theorem part564 : scan (.fork 59 deck) 1 7 6 f564 3 1401 213 = true := by decide +kernel
theorem part565 : scan (.fork 59 deck) 1 7 6 f565 3 1501 214 = true := by decide +kernel
theorem part10760 : scan (.fork 59 deck) 1 7 5 f10760 4 7601 2156 = true := by decide +kernel
theorem part10761 : scan (.fork 59 deck) 1 7 5 f10761 4 8601 2157 = true := by decide +kernel
theorem part10762 : scan (.fork 59 deck) 1 7 5 f10762 4 9601 2158 = true := by decide +kernel
theorem part10763 : scan (.fork 59 deck) 1 7 5 f10763 4 10601 2159 = true := by decide +kernel
theorem part10764 : scan (.fork 59 deck) 1 7 5 f10764 4 11601 2160 = true := by decide +kernel
theorem part10765 : scan (.fork 59 deck) 1 7 5 f10765 4 12601 2161 = true := by decide +kernel
theorem part10769 : scan (.fork 59 deck) 1 7 5 f10769 4 16601 2165 = true := by decide +kernel
theorem part566 : scan (.fork 59 deck) 1 7 6 f566 3 1601 215 = true := by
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
    · exact part10760
  · apply takeCell
    · decide +kernel
    · exact part10761
  · apply takeCell
    · decide +kernel
    · exact part10762
  · apply takeCell
    · decide +kernel
    · exact part10763
  · apply takeCell
    · decide +kernel
    · exact part10764
  · apply takeCell
    · decide +kernel
    · exact part10765
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10769
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10780 : scan (.fork 59 deck) 1 7 5 f10780 4 8701 2167 = true := by decide +kernel
theorem part10781 : scan (.fork 59 deck) 1 7 5 f10781 4 9701 2168 = true := by decide +kernel
theorem part10782 : scan (.fork 59 deck) 1 7 5 f10782 4 10701 2169 = true := by decide +kernel
theorem part10783 : scan (.fork 59 deck) 1 7 5 f10783 4 11701 2170 = true := by decide +kernel
theorem part10787 : scan (.fork 59 deck) 1 7 5 f10787 4 15701 2174 = true := by decide +kernel
theorem part10788 : scan (.fork 59 deck) 1 7 5 f10788 4 16701 2175 = true := by decide +kernel
theorem part567 : scan (.fork 59 deck) 1 7 6 f567 3 1701 216 = true := by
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
    · exact part10780
  · apply takeCell
    · decide +kernel
    · exact part10781
  · apply takeCell
    · decide +kernel
    · exact part10782
  · apply takeCell
    · decide +kernel
    · exact part10783
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10787
  · apply takeCell
    · decide +kernel
    · exact part10788
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10799 : scan (.fork 59 deck) 1 7 5 f10799 4 8801 2177 = true := by decide +kernel
theorem part10800 : scan (.fork 59 deck) 1 7 5 f10800 4 9801 2178 = true := by decide +kernel
theorem part10801 : scan (.fork 59 deck) 1 7 5 f10801 4 10801 2179 = true := by decide +kernel
theorem part10802 : scan (.fork 59 deck) 1 7 5 f10802 4 11801 2180 = true := by decide +kernel
theorem part10804 : scan (.fork 59 deck) 1 7 5 f10804 4 13801 2182 = true := by decide +kernel
theorem part10805 : scan (.fork 59 deck) 1 7 5 f10805 4 14801 2183 = true := by decide +kernel
theorem part10806 : scan (.fork 59 deck) 1 7 5 f10806 4 15801 2184 = true := by decide +kernel
theorem part10807 : scan (.fork 59 deck) 1 7 5 f10807 4 16801 2185 = true := by decide +kernel
theorem part568 : scan (.fork 59 deck) 1 7 6 f568 3 1801 217 = true := by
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
    · exact part10799
  · apply takeCell
    · decide +kernel
    · exact part10800
  · apply takeCell
    · decide +kernel
    · exact part10801
  · apply takeCell
    · decide +kernel
    · exact part10802
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10804
  · apply takeCell
    · decide +kernel
    · exact part10805
  · apply takeCell
    · decide +kernel
    · exact part10806
  · apply takeCell
    · decide +kernel
    · exact part10807
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10820 : scan (.fork 59 deck) 1 7 5 f10820 4 10901 2189 = true := by decide +kernel
theorem part10821 : scan (.fork 59 deck) 1 7 5 f10821 4 11901 2190 = true := by decide +kernel
theorem part205619 : scan (.fork 59 deck) 1 7 4 f205619 5 22901 21911 = true := by decide +kernel
theorem part205620 : scan (.fork 59 deck) 1 7 4 f205620 5 32901 21912 = true := by decide +kernel
theorem part205625 : scan (.fork 59 deck) 1 7 4 f205625 5 82901 21917 = true := by decide +kernel
theorem part205626 : scan (.fork 59 deck) 1 7 4 f205626 5 92901 21918 = true := by decide +kernel
theorem part205627 : scan (.fork 59 deck) 1 7 4 f205627 5 102901 21919 = true := by decide +kernel
theorem part205628 : scan (.fork 59 deck) 1 7 4 f205628 5 112901 21920 = true := by decide +kernel
theorem part10822 : scan (.fork 59 deck) 1 7 5 f10822 4 12901 2191 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part205619
  · apply takeCell
    · decide +kernel
    · exact part205620
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part205625
  · apply takeCell
    · decide +kernel
    · exact part205626
  · apply takeCell
    · decide +kernel
    · exact part205627
  · apply takeCell
    · decide +kernel
    · exact part205628
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part10823 : scan (.fork 59 deck) 1 7 5 f10823 4 13901 2192 = true := by decide +kernel
theorem part10824 : scan (.fork 59 deck) 1 7 5 f10824 4 14901 2193 = true := by decide +kernel
theorem part10826 : scan (.fork 59 deck) 1 7 5 f10826 4 16901 2195 = true := by decide +kernel
theorem part10827 : scan (.fork 59 deck) 1 7 5 f10827 4 17901 2196 = true := by decide +kernel
theorem part10828 : scan (.fork 59 deck) 1 7 5 f10828 4 18901 2197 = true := by decide +kernel
theorem part10829 : scan (.fork 59 deck) 1 7 5 f10829 4 19901 2198 = true := by decide +kernel
theorem part569 : scan (.fork 59 deck) 1 7 6 f569 3 1901 218 = true := by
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
    · exact part10820
  · apply takeCell
    · decide +kernel
    · exact part10821
  · apply takeCell
    · decide +kernel
    · exact part10822
  · apply takeCell
    · decide +kernel
    · exact part10823
  · apply takeCell
    · decide +kernel
    · exact part10824
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part10826
  · apply takeCell
    · decide +kernel
    · exact part10827
  · apply takeCell
    · decide +kernel
    · exact part10828
  · apply takeCell
    · decide +kernel
    · exact part10829

theorem part29 : scan (.fork 59 deck) 1 7 7 f29 2 101 20 = true := by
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
    · exact part559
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

theorem part1 : scan (.fork 59 deck) 1 7 8 f1 1 1 1 = true := by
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

end FourPhase.Prefix.Numeric.CardsSeven
