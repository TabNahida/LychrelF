import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part38 : scan (.fork 59 deck) 1 7 7 f38 2 2 20 = true := by decide +kernel
theorem part14080 : scan (.fork 59 deck) 1 7 5 f14080 4 1012 2101 = true := by decide +kernel
theorem part14082 : scan (.fork 59 deck) 1 7 5 f14082 4 3012 2103 = true := by decide +kernel
theorem part14083 : scan (.fork 59 deck) 1 7 5 f14083 4 4012 2104 = true := by decide +kernel
theorem part14084 : scan (.fork 59 deck) 1 7 5 f14084 4 5012 2105 = true := by decide +kernel
theorem part14085 : scan (.fork 59 deck) 1 7 5 f14085 4 6012 2106 = true := by decide +kernel
theorem part14087 : scan (.fork 59 deck) 1 7 5 f14087 4 8012 2108 = true := by decide +kernel
theorem part14090 : scan (.fork 59 deck) 1 7 5 f14090 4 11012 2111 = true := by decide +kernel
theorem part14091 : scan (.fork 59 deck) 1 7 5 f14091 4 12012 2112 = true := by decide +kernel
theorem part14095 : scan (.fork 59 deck) 1 7 5 f14095 4 16012 2116 = true := by decide +kernel
theorem part14097 : scan (.fork 59 deck) 1 7 5 f14097 4 18012 2118 = true := by decide +kernel
theorem part741 : scan (.fork 59 deck) 1 7 6 f741 3 12 210 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14082
  · apply takeCell
    · decide +kernel
    · exact part14083
  · apply takeCell
    · decide +kernel
    · exact part14084
  · apply takeCell
    · decide +kernel
    · exact part14085
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14087
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14090
  · apply takeCell
    · decide +kernel
    · exact part14091
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14095
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14097

theorem part742 : scan (.fork 59 deck) 1 7 6 f742 3 112 211 = true := by decide +kernel
theorem part743 : scan (.fork 59 deck) 1 7 6 f743 3 212 212 = true := by decide +kernel
theorem part14250 : scan (.fork 59 deck) 1 7 5 f14250 4 912 2190 = true := by decide +kernel
theorem part14251 : scan (.fork 59 deck) 1 7 5 f14251 4 1912 2191 = true := by decide +kernel
theorem part14252 : scan (.fork 59 deck) 1 7 5 f14252 4 2912 2192 = true := by decide +kernel
theorem part14255 : scan (.fork 59 deck) 1 7 5 f14255 4 5912 2195 = true := by decide +kernel
theorem part14258 : scan (.fork 59 deck) 1 7 5 f14258 4 8912 2198 = true := by decide +kernel
theorem part14259 : scan (.fork 59 deck) 1 7 5 f14259 4 9912 2199 = true := by decide +kernel
theorem part14260 : scan (.fork 59 deck) 1 7 5 f14260 4 10912 2200 = true := by decide +kernel
theorem part14261 : scan (.fork 59 deck) 1 7 5 f14261 4 11912 2201 = true := by decide +kernel
theorem part14262 : scan (.fork 59 deck) 1 7 5 f14262 4 12912 2202 = true := by decide +kernel
theorem part14263 : scan (.fork 59 deck) 1 7 5 f14263 4 13912 2203 = true := by decide +kernel
theorem part14265 : scan (.fork 59 deck) 1 7 5 f14265 4 15912 2205 = true := by decide +kernel
theorem part14266 : scan (.fork 59 deck) 1 7 5 f14266 4 16912 2206 = true := by decide +kernel
theorem part14267 : scan (.fork 59 deck) 1 7 5 f14267 4 17912 2207 = true := by decide +kernel
theorem part750 : scan (.fork 59 deck) 1 7 6 f750 3 912 219 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part14250
  · apply takeCell
    · decide +kernel
    · exact part14251
  · apply takeCell
    · decide +kernel
    · exact part14252
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14255
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14258
  · apply takeCell
    · decide +kernel
    · exact part14259
  · apply takeCell
    · decide +kernel
    · exact part14260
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
  · apply takeCell
    · decide +kernel
    · exact part14265
  · apply takeCell
    · decide +kernel
    · exact part14266
  · apply takeCell
    · decide +kernel
    · exact part14267
  · decide +kernel

theorem part14269 : scan (.fork 59 deck) 1 7 5 f14269 4 1012 2200 = true := by decide +kernel
theorem part14273 : scan (.fork 59 deck) 1 7 5 f14273 4 5012 2204 = true := by decide +kernel
theorem part271211 : scan (.fork 59 deck) 1 7 4 f271211 5 56012 22055 = true := by decide +kernel
theorem part271212 : scan (.fork 59 deck) 1 7 4 f271212 5 66012 22056 = true := by decide +kernel
theorem part271213 : scan (.fork 59 deck) 1 7 4 f271213 5 76012 22057 = true := by decide +kernel
theorem part271215 : scan (.fork 59 deck) 1 7 4 f271215 5 96012 22059 = true := by decide +kernel
theorem part271216 : scan (.fork 59 deck) 1 7 4 f271216 5 106012 22060 = true := by decide +kernel
theorem part271217 : scan (.fork 59 deck) 1 7 4 f271217 5 116012 22061 = true := by decide +kernel
theorem part271218 : scan (.fork 59 deck) 1 7 4 f271218 5 126012 22062 = true := by decide +kernel
theorem part271219 : scan (.fork 59 deck) 1 7 4 f271219 5 136012 22063 = true := by decide +kernel
theorem part14274 : scan (.fork 59 deck) 1 7 5 f14274 4 6012 2205 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part271211
  · apply takeCell
    · decide +kernel
    · exact part271212
  · apply takeCell
    · decide +kernel
    · exact part271213
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part271215
  · apply takeCell
    · decide +kernel
    · exact part271216
  · apply takeCell
    · decide +kernel
    · exact part271217
  · apply takeCell
    · decide +kernel
    · exact part271218
  · apply takeCell
    · decide +kernel
    · exact part271219
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14275 : scan (.fork 59 deck) 1 7 5 f14275 4 7012 2206 = true := by decide +kernel
theorem part14277 : scan (.fork 59 deck) 1 7 5 f14277 4 9012 2208 = true := by decide +kernel
theorem part14278 : scan (.fork 59 deck) 1 7 5 f14278 4 10012 2209 = true := by decide +kernel
theorem part751 : scan (.fork 59 deck) 1 7 6 f751 3 1012 220 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part14269
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14273
  · apply takeCell
    · decide +kernel
    · exact part14274
  · apply takeCell
    · decide +kernel
    · exact part14275
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14277
  · apply takeCell
    · decide +kernel
    · exact part14278
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14288 : scan (.fork 59 deck) 1 7 5 f14288 4 1112 2210 = true := by decide +kernel
theorem part14290 : scan (.fork 59 deck) 1 7 5 f14290 4 3112 2212 = true := by decide +kernel
theorem part14291 : scan (.fork 59 deck) 1 7 5 f14291 4 4112 2213 = true := by decide +kernel
theorem part14292 : scan (.fork 59 deck) 1 7 5 f14292 4 5112 2214 = true := by decide +kernel
theorem part14293 : scan (.fork 59 deck) 1 7 5 f14293 4 6112 2215 = true := by decide +kernel
theorem part14294 : scan (.fork 59 deck) 1 7 5 f14294 4 7112 2216 = true := by decide +kernel
theorem part14298 : scan (.fork 59 deck) 1 7 5 f14298 4 11112 2220 = true := by decide +kernel
theorem part14299 : scan (.fork 59 deck) 1 7 5 f14299 4 12112 2221 = true := by decide +kernel
theorem part752 : scan (.fork 59 deck) 1 7 6 f752 3 1112 221 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part14288
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14290
  · apply takeCell
    · decide +kernel
    · exact part14291
  · apply takeCell
    · decide +kernel
    · exact part14292
  · apply takeCell
    · decide +kernel
    · exact part14293
  · apply takeCell
    · decide +kernel
    · exact part14294
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14298
  · apply takeCell
    · decide +kernel
    · exact part14299
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part753 : scan (.fork 59 deck) 1 7 6 f753 3 1212 222 = true := by decide +kernel
theorem part14329 : scan (.fork 59 deck) 1 7 5 f14329 4 4312 2233 = true := by decide +kernel
theorem part14330 : scan (.fork 59 deck) 1 7 5 f14330 4 5312 2234 = true := by decide +kernel
theorem part14331 : scan (.fork 59 deck) 1 7 5 f14331 4 6312 2235 = true := by decide +kernel
theorem part14334 : scan (.fork 59 deck) 1 7 5 f14334 4 9312 2238 = true := by decide +kernel
theorem part14335 : scan (.fork 59 deck) 1 7 5 f14335 4 10312 2239 = true := by decide +kernel
theorem part14336 : scan (.fork 59 deck) 1 7 5 f14336 4 11312 2240 = true := by decide +kernel
theorem part14339 : scan (.fork 59 deck) 1 7 5 f14339 4 14312 2243 = true := by decide +kernel
theorem part754 : scan (.fork 59 deck) 1 7 6 f754 3 1312 223 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14329
  · apply takeCell
    · decide +kernel
    · exact part14330
  · apply takeCell
    · decide +kernel
    · exact part14331
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14334
  · apply takeCell
    · decide +kernel
    · exact part14335
  · apply takeCell
    · decide +kernel
    · exact part14336
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14339
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14350 : scan (.fork 59 deck) 1 7 5 f14350 4 6412 2245 = true := by decide +kernel
theorem part14351 : scan (.fork 59 deck) 1 7 5 f14351 4 7412 2246 = true := by decide +kernel
theorem part14352 : scan (.fork 59 deck) 1 7 5 f14352 4 8412 2247 = true := by decide +kernel
theorem part14353 : scan (.fork 59 deck) 1 7 5 f14353 4 9412 2248 = true := by decide +kernel
theorem part14354 : scan (.fork 59 deck) 1 7 5 f14354 4 10412 2249 = true := by decide +kernel
theorem part14355 : scan (.fork 59 deck) 1 7 5 f14355 4 11412 2250 = true := by decide +kernel
theorem part14356 : scan (.fork 59 deck) 1 7 5 f14356 4 12412 2251 = true := by decide +kernel
theorem part755 : scan (.fork 59 deck) 1 7 6 f755 3 1412 224 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14350
  · apply takeCell
    · decide +kernel
    · exact part14351
  · apply takeCell
    · decide +kernel
    · exact part14352
  · apply takeCell
    · decide +kernel
    · exact part14353
  · apply takeCell
    · decide +kernel
    · exact part14354
  · apply takeCell
    · decide +kernel
    · exact part14355
  · apply takeCell
    · decide +kernel
    · exact part14356
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14365 : scan (.fork 59 deck) 1 7 5 f14365 4 2512 2251 = true := by decide +kernel
theorem part14368 : scan (.fork 59 deck) 1 7 5 f14368 4 5512 2254 = true := by decide +kernel
theorem part14370 : scan (.fork 59 deck) 1 7 5 f14370 4 7512 2256 = true := by decide +kernel
theorem part14371 : scan (.fork 59 deck) 1 7 5 f14371 4 8512 2257 = true := by decide +kernel
theorem part14373 : scan (.fork 59 deck) 1 7 5 f14373 4 10512 2259 = true := by decide +kernel
theorem part756 : scan (.fork 59 deck) 1 7 6 f756 3 1512 225 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14365
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14368
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14370
  · apply takeCell
    · decide +kernel
    · exact part14371
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14373
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14391 : scan (.fork 59 deck) 1 7 5 f14391 4 9612 2268 = true := by decide +kernel
theorem part14392 : scan (.fork 59 deck) 1 7 5 f14392 4 10612 2269 = true := by decide +kernel
theorem part14393 : scan (.fork 59 deck) 1 7 5 f14393 4 11612 2270 = true := by decide +kernel
theorem part14398 : scan (.fork 59 deck) 1 7 5 f14398 4 16612 2275 = true := by decide +kernel
theorem part14399 : scan (.fork 59 deck) 1 7 5 f14399 4 17612 2276 = true := by decide +kernel
theorem part757 : scan (.fork 59 deck) 1 7 6 f757 3 1612 226 = true := by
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
    · exact part14391
  · apply takeCell
    · decide +kernel
    · exact part14392
  · apply takeCell
    · decide +kernel
    · exact part14393
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14398
  · apply takeCell
    · decide +kernel
    · exact part14399
  · decide +kernel
  · decide +kernel

theorem part14403 : scan (.fork 59 deck) 1 7 5 f14403 4 2712 2271 = true := by decide +kernel
theorem part14411 : scan (.fork 59 deck) 1 7 5 f14411 4 10712 2279 = true := by decide +kernel
theorem part14414 : scan (.fork 59 deck) 1 7 5 f14414 4 13712 2282 = true := by decide +kernel
theorem part14415 : scan (.fork 59 deck) 1 7 5 f14415 4 14712 2283 = true := by decide +kernel
theorem part14417 : scan (.fork 59 deck) 1 7 5 f14417 4 16712 2285 = true := by decide +kernel
theorem part14418 : scan (.fork 59 deck) 1 7 5 f14418 4 17712 2286 = true := by decide +kernel
theorem part758 : scan (.fork 59 deck) 1 7 6 f758 3 1712 227 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14403
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14411
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14414
  · apply takeCell
    · decide +kernel
    · exact part14415
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14417
  · apply takeCell
    · decide +kernel
    · exact part14418
  · decide +kernel
  · decide +kernel

theorem part759 : scan (.fork 59 deck) 1 7 6 f759 3 1812 228 = true := by decide +kernel
theorem part39 : scan (.fork 59 deck) 1 7 7 f39 2 12 21 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part741
  · apply takeCell
    · decide +kernel
    · exact part742
  · apply takeCell
    · decide +kernel
    · exact part743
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

theorem part274360 : scan (.fork 59 deck) 1 7 4 f274360 5 22 22000 = true := by decide +kernel
theorem part274361 : scan (.fork 59 deck) 1 7 4 f274361 5 10022 22001 = true := by decide +kernel
theorem part274362 : scan (.fork 59 deck) 1 7 4 f274362 5 20022 22002 = true := by decide +kernel
theorem part274364 : scan (.fork 59 deck) 1 7 4 f274364 5 40022 22004 = true := by decide +kernel
theorem part274365 : scan (.fork 59 deck) 1 7 4 f274365 5 50022 22005 = true := by decide +kernel
theorem part274366 : scan (.fork 59 deck) 1 7 4 f274366 5 60022 22006 = true := by decide +kernel
theorem part274369 : scan (.fork 59 deck) 1 7 4 f274369 5 90022 22009 = true := by decide +kernel
theorem part14440 : scan (.fork 59 deck) 1 7 5 f14440 4 22 2200 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part274360
  · apply takeCell
    · decide +kernel
    · exact part274361
  · apply takeCell
    · decide +kernel
    · exact part274362
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part274364
  · apply takeCell
    · decide +kernel
    · exact part274365
  · apply takeCell
    · decide +kernel
    · exact part274366
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part274369
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14441 : scan (.fork 59 deck) 1 7 5 f14441 4 1022 2201 = true := by decide +kernel
theorem part14442 : scan (.fork 59 deck) 1 7 5 f14442 4 2022 2202 = true := by decide +kernel
theorem part14443 : scan (.fork 59 deck) 1 7 5 f14443 4 3022 2203 = true := by decide +kernel
theorem part14444 : scan (.fork 59 deck) 1 7 5 f14444 4 4022 2204 = true := by decide +kernel
theorem part14445 : scan (.fork 59 deck) 1 7 5 f14445 4 5022 2205 = true := by decide +kernel
theorem part14446 : scan (.fork 59 deck) 1 7 5 f14446 4 6022 2206 = true := by decide +kernel
theorem part14447 : scan (.fork 59 deck) 1 7 5 f14447 4 7022 2207 = true := by decide +kernel
theorem part14448 : scan (.fork 59 deck) 1 7 5 f14448 4 8022 2208 = true := by decide +kernel
theorem part14449 : scan (.fork 59 deck) 1 7 5 f14449 4 9022 2209 = true := by decide +kernel
theorem part14450 : scan (.fork 59 deck) 1 7 5 f14450 4 10022 2210 = true := by decide +kernel
theorem part14451 : scan (.fork 59 deck) 1 7 5 f14451 4 11022 2211 = true := by decide +kernel
theorem part14452 : scan (.fork 59 deck) 1 7 5 f14452 4 12022 2212 = true := by decide +kernel
theorem part14453 : scan (.fork 59 deck) 1 7 5 f14453 4 13022 2213 = true := by decide +kernel
theorem part14454 : scan (.fork 59 deck) 1 7 5 f14454 4 14022 2214 = true := by decide +kernel
theorem part14455 : scan (.fork 59 deck) 1 7 5 f14455 4 15022 2215 = true := by decide +kernel
theorem part760 : scan (.fork 59 deck) 1 7 6 f760 3 22 220 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part14443
  · apply takeCell
    · decide +kernel
    · exact part14444
  · apply takeCell
    · decide +kernel
    · exact part14445
  · apply takeCell
    · decide +kernel
    · exact part14446
  · apply takeCell
    · decide +kernel
    · exact part14447
  · apply takeCell
    · decide +kernel
    · exact part14448
  · apply takeCell
    · decide +kernel
    · exact part14449
  · apply takeCell
    · decide +kernel
    · exact part14450
  · apply takeCell
    · decide +kernel
    · exact part14451
  · apply takeCell
    · decide +kernel
    · exact part14452
  · apply takeCell
    · decide +kernel
    · exact part14453
  · apply takeCell
    · decide +kernel
    · exact part14454
  · apply takeCell
    · decide +kernel
    · exact part14455
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14459 : scan (.fork 59 deck) 1 7 5 f14459 4 122 2210 = true := by decide +kernel
theorem part14460 : scan (.fork 59 deck) 1 7 5 f14460 4 1122 2211 = true := by decide +kernel
theorem part14461 : scan (.fork 59 deck) 1 7 5 f14461 4 2122 2212 = true := by decide +kernel
theorem part14462 : scan (.fork 59 deck) 1 7 5 f14462 4 3122 2213 = true := by decide +kernel
theorem part14463 : scan (.fork 59 deck) 1 7 5 f14463 4 4122 2214 = true := by decide +kernel
theorem part14464 : scan (.fork 59 deck) 1 7 5 f14464 4 5122 2215 = true := by decide +kernel
theorem part14465 : scan (.fork 59 deck) 1 7 5 f14465 4 6122 2216 = true := by decide +kernel
theorem part14466 : scan (.fork 59 deck) 1 7 5 f14466 4 7122 2217 = true := by decide +kernel
theorem part14467 : scan (.fork 59 deck) 1 7 5 f14467 4 8122 2218 = true := by decide +kernel
theorem part14468 : scan (.fork 59 deck) 1 7 5 f14468 4 9122 2219 = true := by decide +kernel
theorem part761 : scan (.fork 59 deck) 1 7 6 f761 3 122 221 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part14459
  · apply takeCell
    · decide +kernel
    · exact part14460
  · apply takeCell
    · decide +kernel
    · exact part14461
  · apply takeCell
    · decide +kernel
    · exact part14462
  · apply takeCell
    · decide +kernel
    · exact part14463
  · apply takeCell
    · decide +kernel
    · exact part14464
  · apply takeCell
    · decide +kernel
    · exact part14465
  · apply takeCell
    · decide +kernel
    · exact part14466
  · apply takeCell
    · decide +kernel
    · exact part14467
  · apply takeCell
    · decide +kernel
    · exact part14468
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14480 : scan (.fork 59 deck) 1 7 5 f14480 4 2222 2222 = true := by decide +kernel
theorem part14481 : scan (.fork 59 deck) 1 7 5 f14481 4 3222 2223 = true := by decide +kernel
theorem part275160 : scan (.fork 59 deck) 1 7 4 f275160 5 24222 22242 = true := by decide +kernel
theorem part275161 : scan (.fork 59 deck) 1 7 4 f275161 5 34222 22243 = true := by decide +kernel
theorem part275162 : scan (.fork 59 deck) 1 7 4 f275162 5 44222 22244 = true := by decide +kernel
theorem part275166 : scan (.fork 59 deck) 1 7 4 f275166 5 84222 22248 = true := by decide +kernel
theorem part275168 : scan (.fork 59 deck) 1 7 4 f275168 5 104222 22250 = true := by decide +kernel
theorem part275170 : scan (.fork 59 deck) 1 7 4 f275170 5 124222 22252 = true := by decide +kernel
theorem part14482 : scan (.fork 59 deck) 1 7 5 f14482 4 4222 2224 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275160
  · apply takeCell
    · decide +kernel
    · exact part275161
  · apply takeCell
    · decide +kernel
    · exact part275162
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275166
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275168
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275170
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14483 : scan (.fork 59 deck) 1 7 5 f14483 4 5222 2225 = true := by decide +kernel
theorem part275202 : scan (.fork 59 deck) 1 7 4 f275202 5 66222 22266 = true := by decide +kernel
theorem part275203 : scan (.fork 59 deck) 1 7 4 f275203 5 76222 22267 = true := by decide +kernel
theorem part275204 : scan (.fork 59 deck) 1 7 4 f275204 5 86222 22268 = true := by decide +kernel
theorem part275206 : scan (.fork 59 deck) 1 7 4 f275206 5 106222 22270 = true := by decide +kernel
theorem part275208 : scan (.fork 59 deck) 1 7 4 f275208 5 126222 22272 = true := by decide +kernel
theorem part275210 : scan (.fork 59 deck) 1 7 4 f275210 5 146222 22274 = true := by decide +kernel
theorem part275211 : scan (.fork 59 deck) 1 7 4 f275211 5 156222 22275 = true := by decide +kernel
theorem part14484 : scan (.fork 59 deck) 1 7 5 f14484 4 6222 2226 = true := by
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
    · exact part275202
  · apply takeCell
    · decide +kernel
    · exact part275203
  · apply takeCell
    · decide +kernel
    · exact part275204
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275206
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275208
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275210
  · apply takeCell
    · decide +kernel
    · exact part275211
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14485 : scan (.fork 59 deck) 1 7 5 f14485 4 7222 2227 = true := by decide +kernel
theorem part14486 : scan (.fork 59 deck) 1 7 5 f14486 4 8222 2228 = true := by decide +kernel
theorem part14487 : scan (.fork 59 deck) 1 7 5 f14487 4 9222 2229 = true := by decide +kernel
theorem part14488 : scan (.fork 59 deck) 1 7 5 f14488 4 10222 2230 = true := by decide +kernel
theorem part14489 : scan (.fork 59 deck) 1 7 5 f14489 4 11222 2231 = true := by decide +kernel
theorem part14490 : scan (.fork 59 deck) 1 7 5 f14490 4 12222 2232 = true := by decide +kernel
theorem part14491 : scan (.fork 59 deck) 1 7 5 f14491 4 13222 2233 = true := by decide +kernel
theorem part14492 : scan (.fork 59 deck) 1 7 5 f14492 4 14222 2234 = true := by decide +kernel
theorem part14496 : scan (.fork 59 deck) 1 7 5 f14496 4 18222 2238 = true := by decide +kernel
theorem part762 : scan (.fork 59 deck) 1 7 6 f762 3 222 222 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14480
  · apply takeCell
    · decide +kernel
    · exact part14481
  · apply takeCell
    · decide +kernel
    · exact part14482
  · apply takeCell
    · decide +kernel
    · exact part14483
  · apply takeCell
    · decide +kernel
    · exact part14484
  · apply takeCell
    · decide +kernel
    · exact part14485
  · apply takeCell
    · decide +kernel
    · exact part14486
  · apply takeCell
    · decide +kernel
    · exact part14487
  · apply takeCell
    · decide +kernel
    · exact part14488
  · apply takeCell
    · decide +kernel
    · exact part14489
  · apply takeCell
    · decide +kernel
    · exact part14490
  · apply takeCell
    · decide +kernel
    · exact part14491
  · apply takeCell
    · decide +kernel
    · exact part14492
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14496

theorem part14499 : scan (.fork 59 deck) 1 7 5 f14499 4 2322 2232 = true := by decide +kernel
theorem part14500 : scan (.fork 59 deck) 1 7 5 f14500 4 3322 2233 = true := by decide +kernel
theorem part14502 : scan (.fork 59 deck) 1 7 5 f14502 4 5322 2235 = true := by decide +kernel
theorem part14503 : scan (.fork 59 deck) 1 7 5 f14503 4 6322 2236 = true := by decide +kernel
theorem part14504 : scan (.fork 59 deck) 1 7 5 f14504 4 7322 2237 = true := by decide +kernel
theorem part14505 : scan (.fork 59 deck) 1 7 5 f14505 4 8322 2238 = true := by decide +kernel
theorem part14506 : scan (.fork 59 deck) 1 7 5 f14506 4 9322 2239 = true := by decide +kernel
theorem part14507 : scan (.fork 59 deck) 1 7 5 f14507 4 10322 2240 = true := by decide +kernel
theorem part14508 : scan (.fork 59 deck) 1 7 5 f14508 4 11322 2241 = true := by decide +kernel
theorem part763 : scan (.fork 59 deck) 1 7 6 f763 3 322 223 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14499
  · apply takeCell
    · decide +kernel
    · exact part14500
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14502
  · apply takeCell
    · decide +kernel
    · exact part14503
  · apply takeCell
    · decide +kernel
    · exact part14504
  · apply takeCell
    · decide +kernel
    · exact part14505
  · apply takeCell
    · decide +kernel
    · exact part14506
  · apply takeCell
    · decide +kernel
    · exact part14507
  · apply takeCell
    · decide +kernel
    · exact part14508
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part275882 : scan (.fork 59 deck) 1 7 4 f275882 5 24422 22442 = true := by decide +kernel
theorem part275883 : scan (.fork 59 deck) 1 7 4 f275883 5 34422 22443 = true := by decide +kernel
theorem part275884 : scan (.fork 59 deck) 1 7 4 f275884 5 44422 22444 = true := by decide +kernel
theorem part275886 : scan (.fork 59 deck) 1 7 4 f275886 5 64422 22446 = true := by decide +kernel
theorem part275887 : scan (.fork 59 deck) 1 7 4 f275887 5 74422 22447 = true := by decide +kernel
theorem part275888 : scan (.fork 59 deck) 1 7 4 f275888 5 84422 22448 = true := by decide +kernel
theorem part275892 : scan (.fork 59 deck) 1 7 4 f275892 5 124422 22452 = true := by decide +kernel
theorem part275894 : scan (.fork 59 deck) 1 7 4 f275894 5 144422 22454 = true := by decide +kernel
theorem part14520 : scan (.fork 59 deck) 1 7 5 f14520 4 4422 2244 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275882
  · apply takeCell
    · decide +kernel
    · exact part275883
  · apply takeCell
    · decide +kernel
    · exact part275884
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275886
  · apply takeCell
    · decide +kernel
    · exact part275887
  · apply takeCell
    · decide +kernel
    · exact part275888
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275892
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275894
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14521 : scan (.fork 59 deck) 1 7 5 f14521 4 5422 2245 = true := by decide +kernel
theorem part14522 : scan (.fork 59 deck) 1 7 5 f14522 4 6422 2246 = true := by decide +kernel
theorem part14523 : scan (.fork 59 deck) 1 7 5 f14523 4 7422 2247 = true := by decide +kernel
theorem part275960 : scan (.fork 59 deck) 1 7 4 f275960 5 48422 22484 = true := by decide +kernel
theorem part275962 : scan (.fork 59 deck) 1 7 4 f275962 5 68422 22486 = true := by decide +kernel
theorem part275964 : scan (.fork 59 deck) 1 7 4 f275964 5 88422 22488 = true := by decide +kernel
theorem part275965 : scan (.fork 59 deck) 1 7 4 f275965 5 98422 22489 = true := by decide +kernel
theorem part275966 : scan (.fork 59 deck) 1 7 4 f275966 5 108422 22490 = true := by decide +kernel
theorem part275968 : scan (.fork 59 deck) 1 7 4 f275968 5 128422 22492 = true := by decide +kernel
theorem part14524 : scan (.fork 59 deck) 1 7 5 f14524 4 8422 2248 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275960
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275962
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275964
  · apply takeCell
    · decide +kernel
    · exact part275965
  · apply takeCell
    · decide +kernel
    · exact part275966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part275968
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14525 : scan (.fork 59 deck) 1 7 5 f14525 4 9422 2249 = true := by decide +kernel
theorem part14526 : scan (.fork 59 deck) 1 7 5 f14526 4 10422 2250 = true := by decide +kernel
theorem part14528 : scan (.fork 59 deck) 1 7 5 f14528 4 12422 2252 = true := by decide +kernel
theorem part14529 : scan (.fork 59 deck) 1 7 5 f14529 4 13422 2253 = true := by decide +kernel
theorem part14530 : scan (.fork 59 deck) 1 7 5 f14530 4 14422 2254 = true := by decide +kernel
theorem part14534 : scan (.fork 59 deck) 1 7 5 f14534 4 18422 2258 = true := by decide +kernel
theorem part764 : scan (.fork 59 deck) 1 7 6 f764 3 422 224 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14520
  · apply takeCell
    · decide +kernel
    · exact part14521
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
  · apply takeCell
    · decide +kernel
    · exact part14534

theorem part14535 : scan (.fork 59 deck) 1 7 5 f14535 4 522 2250 = true := by decide +kernel
theorem part14536 : scan (.fork 59 deck) 1 7 5 f14536 4 1522 2251 = true := by decide +kernel
theorem part14539 : scan (.fork 59 deck) 1 7 5 f14539 4 4522 2254 = true := by decide +kernel
theorem part14541 : scan (.fork 59 deck) 1 7 5 f14541 4 6522 2256 = true := by decide +kernel
theorem part14542 : scan (.fork 59 deck) 1 7 5 f14542 4 7522 2257 = true := by decide +kernel
theorem part14543 : scan (.fork 59 deck) 1 7 5 f14543 4 8522 2258 = true := by decide +kernel
theorem part14544 : scan (.fork 59 deck) 1 7 5 f14544 4 9522 2259 = true := by decide +kernel
theorem part14545 : scan (.fork 59 deck) 1 7 5 f14545 4 10522 2260 = true := by decide +kernel
theorem part14546 : scan (.fork 59 deck) 1 7 5 f14546 4 11522 2261 = true := by decide +kernel
theorem part14547 : scan (.fork 59 deck) 1 7 5 f14547 4 12522 2262 = true := by decide +kernel
theorem part765 : scan (.fork 59 deck) 1 7 6 f765 3 522 225 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part14535
  · apply takeCell
    · decide +kernel
    · exact part14536
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14539
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14541
  · apply takeCell
    · decide +kernel
    · exact part14542
  · apply takeCell
    · decide +kernel
    · exact part14543
  · apply takeCell
    · decide +kernel
    · exact part14544
  · apply takeCell
    · decide +kernel
    · exact part14545
  · apply takeCell
    · decide +kernel
    · exact part14546
  · apply takeCell
    · decide +kernel
    · exact part14547
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14559 : scan (.fork 59 deck) 1 7 5 f14559 4 5622 2265 = true := by decide +kernel
theorem part14560 : scan (.fork 59 deck) 1 7 5 f14560 4 6622 2266 = true := by decide +kernel
theorem part14561 : scan (.fork 59 deck) 1 7 5 f14561 4 7622 2267 = true := by decide +kernel
theorem part14562 : scan (.fork 59 deck) 1 7 5 f14562 4 8622 2268 = true := by decide +kernel
theorem part14563 : scan (.fork 59 deck) 1 7 5 f14563 4 9622 2269 = true := by decide +kernel
theorem part14564 : scan (.fork 59 deck) 1 7 5 f14564 4 10622 2270 = true := by decide +kernel
theorem part14565 : scan (.fork 59 deck) 1 7 5 f14565 4 11622 2271 = true := by decide +kernel
theorem part14566 : scan (.fork 59 deck) 1 7 5 f14566 4 12622 2272 = true := by decide +kernel
theorem part14567 : scan (.fork 59 deck) 1 7 5 f14567 4 13622 2273 = true := by decide +kernel
theorem part14568 : scan (.fork 59 deck) 1 7 5 f14568 4 14622 2274 = true := by decide +kernel
theorem part14569 : scan (.fork 59 deck) 1 7 5 f14569 4 15622 2275 = true := by decide +kernel
theorem part14570 : scan (.fork 59 deck) 1 7 5 f14570 4 16622 2276 = true := by decide +kernel
theorem part14572 : scan (.fork 59 deck) 1 7 5 f14572 4 18622 2278 = true := by decide +kernel
theorem part766 : scan (.fork 59 deck) 1 7 6 f766 3 622 226 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14559
  · apply takeCell
    · decide +kernel
    · exact part14560
  · apply takeCell
    · decide +kernel
    · exact part14561
  · apply takeCell
    · decide +kernel
    · exact part14562
  · apply takeCell
    · decide +kernel
    · exact part14563
  · apply takeCell
    · decide +kernel
    · exact part14564
  · apply takeCell
    · decide +kernel
    · exact part14565
  · apply takeCell
    · decide +kernel
    · exact part14566
  · apply takeCell
    · decide +kernel
    · exact part14567
  · apply takeCell
    · decide +kernel
    · exact part14568
  · apply takeCell
    · decide +kernel
    · exact part14569
  · apply takeCell
    · decide +kernel
    · exact part14570
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14572

theorem part14574 : scan (.fork 59 deck) 1 7 5 f14574 4 1722 2271 = true := by decide +kernel
theorem part14575 : scan (.fork 59 deck) 1 7 5 f14575 4 2722 2272 = true := by decide +kernel
theorem part14579 : scan (.fork 59 deck) 1 7 5 f14579 4 6722 2276 = true := by decide +kernel
theorem part14580 : scan (.fork 59 deck) 1 7 5 f14580 4 7722 2277 = true := by decide +kernel
theorem part14581 : scan (.fork 59 deck) 1 7 5 f14581 4 8722 2278 = true := by decide +kernel
theorem part14582 : scan (.fork 59 deck) 1 7 5 f14582 4 9722 2279 = true := by decide +kernel
theorem part14585 : scan (.fork 59 deck) 1 7 5 f14585 4 12722 2282 = true := by decide +kernel
theorem part14586 : scan (.fork 59 deck) 1 7 5 f14586 4 13722 2283 = true := by decide +kernel
theorem part767 : scan (.fork 59 deck) 1 7 6 f767 3 722 227 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14574
  · apply takeCell
    · decide +kernel
    · exact part14575
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14579
  · apply takeCell
    · decide +kernel
    · exact part14580
  · apply takeCell
    · decide +kernel
    · exact part14581
  · apply takeCell
    · decide +kernel
    · exact part14582
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14585
  · apply takeCell
    · decide +kernel
    · exact part14586
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14599 : scan (.fork 59 deck) 1 7 5 f14599 4 7822 2287 = true := by decide +kernel
theorem part14600 : scan (.fork 59 deck) 1 7 5 f14600 4 8822 2288 = true := by decide +kernel
theorem part14601 : scan (.fork 59 deck) 1 7 5 f14601 4 9822 2289 = true := by decide +kernel
theorem part14602 : scan (.fork 59 deck) 1 7 5 f14602 4 10822 2290 = true := by decide +kernel
theorem part14605 : scan (.fork 59 deck) 1 7 5 f14605 4 13822 2293 = true := by decide +kernel
theorem part14606 : scan (.fork 59 deck) 1 7 5 f14606 4 14822 2294 = true := by decide +kernel
theorem part14607 : scan (.fork 59 deck) 1 7 5 f14607 4 15822 2295 = true := by decide +kernel
theorem part14608 : scan (.fork 59 deck) 1 7 5 f14608 4 16822 2296 = true := by decide +kernel
theorem part14609 : scan (.fork 59 deck) 1 7 5 f14609 4 17822 2297 = true := by decide +kernel
theorem part14610 : scan (.fork 59 deck) 1 7 5 f14610 4 18822 2298 = true := by decide +kernel
theorem part768 : scan (.fork 59 deck) 1 7 6 f768 3 822 228 = true := by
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
    · exact part14599
  · apply takeCell
    · decide +kernel
    · exact part14600
  · apply takeCell
    · decide +kernel
    · exact part14601
  · apply takeCell
    · decide +kernel
    · exact part14602
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14605
  · apply takeCell
    · decide +kernel
    · exact part14606
  · apply takeCell
    · decide +kernel
    · exact part14607
  · apply takeCell
    · decide +kernel
    · exact part14608
  · apply takeCell
    · decide +kernel
    · exact part14609
  · apply takeCell
    · decide +kernel
    · exact part14610

theorem part14612 : scan (.fork 59 deck) 1 7 5 f14612 4 1922 2291 = true := by decide +kernel
theorem part14614 : scan (.fork 59 deck) 1 7 5 f14614 4 3922 2293 = true := by decide +kernel
theorem part14619 : scan (.fork 59 deck) 1 7 5 f14619 4 8922 2298 = true := by decide +kernel
theorem part14620 : scan (.fork 59 deck) 1 7 5 f14620 4 9922 2299 = true := by decide +kernel
theorem part14622 : scan (.fork 59 deck) 1 7 5 f14622 4 11922 2301 = true := by decide +kernel
theorem part14623 : scan (.fork 59 deck) 1 7 5 f14623 4 12922 2302 = true := by decide +kernel
theorem part14627 : scan (.fork 59 deck) 1 7 5 f14627 4 16922 2306 = true := by decide +kernel
theorem part14628 : scan (.fork 59 deck) 1 7 5 f14628 4 17922 2307 = true := by decide +kernel
theorem part769 : scan (.fork 59 deck) 1 7 6 f769 3 922 229 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14612
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14614
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14619
  · apply takeCell
    · decide +kernel
    · exact part14620
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14622
  · apply takeCell
    · decide +kernel
    · exact part14623
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14627
  · apply takeCell
    · decide +kernel
    · exact part14628
  · decide +kernel

theorem part14631 : scan (.fork 59 deck) 1 7 5 f14631 4 2022 2301 = true := by decide +kernel
theorem part14632 : scan (.fork 59 deck) 1 7 5 f14632 4 3022 2302 = true := by decide +kernel
theorem part14633 : scan (.fork 59 deck) 1 7 5 f14633 4 4022 2303 = true := by decide +kernel
theorem part14635 : scan (.fork 59 deck) 1 7 5 f14635 4 6022 2305 = true := by decide +kernel
theorem part14637 : scan (.fork 59 deck) 1 7 5 f14637 4 8022 2307 = true := by decide +kernel
theorem part14638 : scan (.fork 59 deck) 1 7 5 f14638 4 9022 2308 = true := by decide +kernel
theorem part14639 : scan (.fork 59 deck) 1 7 5 f14639 4 10022 2309 = true := by decide +kernel
theorem part278199 : scan (.fork 59 deck) 1 7 4 f278199 5 23022 23121 = true := by decide +kernel
theorem part278200 : scan (.fork 59 deck) 1 7 4 f278200 5 33022 23122 = true := by decide +kernel
theorem part278202 : scan (.fork 59 deck) 1 7 4 f278202 5 53022 23124 = true := by decide +kernel
theorem part278206 : scan (.fork 59 deck) 1 7 4 f278206 5 93022 23128 = true := by decide +kernel
theorem part278210 : scan (.fork 59 deck) 1 7 4 f278210 5 133022 23132 = true := by decide +kernel
theorem part14642 : scan (.fork 59 deck) 1 7 5 f14642 4 13022 2312 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part278199
  · apply takeCell
    · decide +kernel
    · exact part278200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part278202
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part278206
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part278210
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part14644 : scan (.fork 59 deck) 1 7 5 f14644 4 15022 2314 = true := by decide +kernel
theorem part14646 : scan (.fork 59 deck) 1 7 5 f14646 4 17022 2316 = true := by decide +kernel
theorem part770 : scan (.fork 59 deck) 1 7 6 f770 3 1022 230 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14631
  · apply takeCell
    · decide +kernel
    · exact part14632
  · apply takeCell
    · decide +kernel
    · exact part14633
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14635
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14637
  · apply takeCell
    · decide +kernel
    · exact part14638
  · apply takeCell
    · decide +kernel
    · exact part14639
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14642
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14644
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14646
  · decide +kernel
  · decide +kernel

theorem part14649 : scan (.fork 59 deck) 1 7 5 f14649 4 1122 2310 = true := by decide +kernel
theorem part14650 : scan (.fork 59 deck) 1 7 5 f14650 4 2122 2311 = true := by decide +kernel
theorem part14652 : scan (.fork 59 deck) 1 7 5 f14652 4 4122 2313 = true := by decide +kernel
theorem part14653 : scan (.fork 59 deck) 1 7 5 f14653 4 5122 2314 = true := by decide +kernel
theorem part14654 : scan (.fork 59 deck) 1 7 5 f14654 4 6122 2315 = true := by decide +kernel
theorem part14658 : scan (.fork 59 deck) 1 7 5 f14658 4 10122 2319 = true := by decide +kernel
theorem part771 : scan (.fork 59 deck) 1 7 6 f771 3 1122 231 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part14649
  · apply takeCell
    · decide +kernel
    · exact part14650
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14652
  · apply takeCell
    · decide +kernel
    · exact part14653
  · apply takeCell
    · decide +kernel
    · exact part14654
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14658
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part772 : scan (.fork 59 deck) 1 7 6 f772 3 1222 232 = true := by decide +kernel
theorem part773 : scan (.fork 59 deck) 1 7 6 f773 3 1322 233 = true := by decide +kernel
theorem part774 : scan (.fork 59 deck) 1 7 6 f774 3 1422 234 = true := by decide +kernel
theorem part775 : scan (.fork 59 deck) 1 7 6 f775 3 1522 235 = true := by decide +kernel
theorem part776 : scan (.fork 59 deck) 1 7 6 f776 3 1622 236 = true := by decide +kernel
theorem part777 : scan (.fork 59 deck) 1 7 6 f777 3 1722 237 = true := by decide +kernel
theorem part40 : scan (.fork 59 deck) 1 7 7 f40 2 22 22 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part772
  · apply takeCell
    · decide +kernel
    · exact part773
  · apply takeCell
    · decide +kernel
    · exact part774
  · apply takeCell
    · decide +kernel
    · exact part775
  · apply takeCell
    · decide +kernel
    · exact part776
  · apply takeCell
    · decide +kernel
    · exact part777
  · decide +kernel

theorem part779 : scan (.fork 59 deck) 1 7 6 f779 3 32 230 = true := by decide +kernel
theorem part780 : scan (.fork 59 deck) 1 7 6 f780 3 132 231 = true := by decide +kernel
theorem part781 : scan (.fork 59 deck) 1 7 6 f781 3 232 232 = true := by decide +kernel
theorem part14860 : scan (.fork 59 deck) 1 7 5 f14860 4 2332 2332 = true := by decide +kernel
theorem part14861 : scan (.fork 59 deck) 1 7 5 f14861 4 3332 2333 = true := by decide +kernel
theorem part14862 : scan (.fork 59 deck) 1 7 5 f14862 4 4332 2334 = true := by decide +kernel
theorem part782 : scan (.fork 59 deck) 1 7 6 f782 3 332 233 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14860
  · apply takeCell
    · decide +kernel
    · exact part14861
  · apply takeCell
    · decide +kernel
    · exact part14862
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part783 : scan (.fork 59 deck) 1 7 6 f783 3 432 234 = true := by decide +kernel
theorem part784 : scan (.fork 59 deck) 1 7 6 f784 3 532 235 = true := by decide +kernel
theorem part786 : scan (.fork 59 deck) 1 7 6 f786 3 732 237 = true := by decide +kernel
theorem part787 : scan (.fork 59 deck) 1 7 6 f787 3 832 238 = true := by decide +kernel
theorem part14981 : scan (.fork 59 deck) 1 7 5 f14981 4 9932 2399 = true := by decide +kernel
theorem part14982 : scan (.fork 59 deck) 1 7 5 f14982 4 10932 2400 = true := by decide +kernel
theorem part14983 : scan (.fork 59 deck) 1 7 5 f14983 4 11932 2401 = true := by decide +kernel
theorem part14984 : scan (.fork 59 deck) 1 7 5 f14984 4 12932 2402 = true := by decide +kernel
theorem part14986 : scan (.fork 59 deck) 1 7 5 f14986 4 14932 2404 = true := by decide +kernel
theorem part14987 : scan (.fork 59 deck) 1 7 5 f14987 4 15932 2405 = true := by decide +kernel
theorem part788 : scan (.fork 59 deck) 1 7 6 f788 3 932 239 = true := by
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
    · exact part14981
  · apply takeCell
    · decide +kernel
    · exact part14982
  · apply takeCell
    · decide +kernel
    · exact part14983
  · apply takeCell
    · decide +kernel
    · exact part14984
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part14986
  · apply takeCell
    · decide +kernel
    · exact part14987
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part789 : scan (.fork 59 deck) 1 7 6 f789 3 1032 240 = true := by decide +kernel
theorem part41 : scan (.fork 59 deck) 1 7 7 f41 2 32 23 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part779
  · apply takeCell
    · decide +kernel
    · exact part780
  · apply takeCell
    · decide +kernel
    · exact part781
  · apply takeCell
    · decide +kernel
    · exact part782
  · apply takeCell
    · decide +kernel
    · exact part783
  · apply takeCell
    · decide +kernel
    · exact part784
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part786
  · apply takeCell
    · decide +kernel
    · exact part787
  · apply takeCell
    · decide +kernel
    · exact part788
  · apply takeCell
    · decide +kernel
    · exact part789
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part800 : scan (.fork 59 deck) 1 7 6 f800 3 242 242 = true := by decide +kernel
theorem part801 : scan (.fork 59 deck) 1 7 6 f801 3 342 243 = true := by decide +kernel
theorem part15239 : scan (.fork 59 deck) 1 7 5 f15239 4 1442 2441 = true := by decide +kernel
theorem part15240 : scan (.fork 59 deck) 1 7 5 f15240 4 2442 2442 = true := by decide +kernel
theorem part15242 : scan (.fork 59 deck) 1 7 5 f15242 4 4442 2444 = true := by decide +kernel
theorem part15243 : scan (.fork 59 deck) 1 7 5 f15243 4 5442 2445 = true := by decide +kernel
theorem part15244 : scan (.fork 59 deck) 1 7 5 f15244 4 6442 2446 = true := by decide +kernel
theorem part15246 : scan (.fork 59 deck) 1 7 5 f15246 4 8442 2448 = true := by decide +kernel
theorem part15248 : scan (.fork 59 deck) 1 7 5 f15248 4 10442 2450 = true := by decide +kernel
theorem part15249 : scan (.fork 59 deck) 1 7 5 f15249 4 11442 2451 = true := by decide +kernel
theorem part15250 : scan (.fork 59 deck) 1 7 5 f15250 4 12442 2452 = true := by decide +kernel
theorem part802 : scan (.fork 59 deck) 1 7 6 f802 3 442 244 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15239
  · apply takeCell
    · decide +kernel
    · exact part15240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15242
  · apply takeCell
    · decide +kernel
    · exact part15243
  · apply takeCell
    · decide +kernel
    · exact part15244
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15246
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15248
  · apply takeCell
    · decide +kernel
    · exact part15249
  · apply takeCell
    · decide +kernel
    · exact part15250
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part803 : scan (.fork 59 deck) 1 7 6 f803 3 542 245 = true := by decide +kernel
theorem part15279 : scan (.fork 59 deck) 1 7 5 f15279 4 3642 2463 = true := by decide +kernel
theorem part15280 : scan (.fork 59 deck) 1 7 5 f15280 4 4642 2464 = true := by decide +kernel
theorem part15282 : scan (.fork 59 deck) 1 7 5 f15282 4 6642 2466 = true := by decide +kernel
theorem part15283 : scan (.fork 59 deck) 1 7 5 f15283 4 7642 2467 = true := by decide +kernel
theorem part15284 : scan (.fork 59 deck) 1 7 5 f15284 4 8642 2468 = true := by decide +kernel
theorem part15285 : scan (.fork 59 deck) 1 7 5 f15285 4 9642 2469 = true := by decide +kernel
theorem part15286 : scan (.fork 59 deck) 1 7 5 f15286 4 10642 2470 = true := by decide +kernel
theorem part15287 : scan (.fork 59 deck) 1 7 5 f15287 4 11642 2471 = true := by decide +kernel
theorem part15288 : scan (.fork 59 deck) 1 7 5 f15288 4 12642 2472 = true := by decide +kernel
theorem part15292 : scan (.fork 59 deck) 1 7 5 f15292 4 16642 2476 = true := by decide +kernel
theorem part15294 : scan (.fork 59 deck) 1 7 5 f15294 4 18642 2478 = true := by decide +kernel
theorem part804 : scan (.fork 59 deck) 1 7 6 f804 3 642 246 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15279
  · apply takeCell
    · decide +kernel
    · exact part15280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15282
  · apply takeCell
    · decide +kernel
    · exact part15283
  · apply takeCell
    · decide +kernel
    · exact part15284
  · apply takeCell
    · decide +kernel
    · exact part15285
  · apply takeCell
    · decide +kernel
    · exact part15286
  · apply takeCell
    · decide +kernel
    · exact part15287
  · apply takeCell
    · decide +kernel
    · exact part15288
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15292
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15294

theorem part805 : scan (.fork 59 deck) 1 7 6 f805 3 742 247 = true := by decide +kernel
theorem part15320 : scan (.fork 59 deck) 1 7 5 f15320 4 6842 2486 = true := by decide +kernel
theorem part15322 : scan (.fork 59 deck) 1 7 5 f15322 4 8842 2488 = true := by decide +kernel
theorem part15323 : scan (.fork 59 deck) 1 7 5 f15323 4 9842 2489 = true := by decide +kernel
theorem part15324 : scan (.fork 59 deck) 1 7 5 f15324 4 10842 2490 = true := by decide +kernel
theorem part15326 : scan (.fork 59 deck) 1 7 5 f15326 4 12842 2492 = true := by decide +kernel
theorem part15328 : scan (.fork 59 deck) 1 7 5 f15328 4 14842 2494 = true := by decide +kernel
theorem part15330 : scan (.fork 59 deck) 1 7 5 f15330 4 16842 2496 = true := by decide +kernel
theorem part806 : scan (.fork 59 deck) 1 7 6 f806 3 842 248 = true := by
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
    · exact part15320
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15322
  · apply takeCell
    · decide +kernel
    · exact part15323
  · apply takeCell
    · decide +kernel
    · exact part15324
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15326
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15328
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15330
  · decide +kernel
  · decide +kernel

theorem part807 : scan (.fork 59 deck) 1 7 6 f807 3 942 249 = true := by decide +kernel
theorem part15359 : scan (.fork 59 deck) 1 7 5 f15359 4 8042 2507 = true := by decide +kernel
theorem part15360 : scan (.fork 59 deck) 1 7 5 f15360 4 9042 2508 = true := by decide +kernel
theorem part15361 : scan (.fork 59 deck) 1 7 5 f15361 4 10042 2509 = true := by decide +kernel
theorem part15362 : scan (.fork 59 deck) 1 7 5 f15362 4 11042 2510 = true := by decide +kernel
theorem part15363 : scan (.fork 59 deck) 1 7 5 f15363 4 12042 2511 = true := by decide +kernel
theorem part15364 : scan (.fork 59 deck) 1 7 5 f15364 4 13042 2512 = true := by decide +kernel
theorem part15365 : scan (.fork 59 deck) 1 7 5 f15365 4 14042 2513 = true := by decide +kernel
theorem part15366 : scan (.fork 59 deck) 1 7 5 f15366 4 15042 2514 = true := by decide +kernel
theorem part808 : scan (.fork 59 deck) 1 7 6 f808 3 1042 250 = true := by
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
    · exact part15359
  · apply takeCell
    · decide +kernel
    · exact part15360
  · apply takeCell
    · decide +kernel
    · exact part15361
  · apply takeCell
    · decide +kernel
    · exact part15362
  · apply takeCell
    · decide +kernel
    · exact part15363
  · apply takeCell
    · decide +kernel
    · exact part15364
  · apply takeCell
    · decide +kernel
    · exact part15365
  · apply takeCell
    · decide +kernel
    · exact part15366
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part809 : scan (.fork 59 deck) 1 7 6 f809 3 1142 251 = true := by decide +kernel
theorem part810 : scan (.fork 59 deck) 1 7 6 f810 3 1242 252 = true := by decide +kernel
theorem part811 : scan (.fork 59 deck) 1 7 6 f811 3 1342 253 = true := by decide +kernel
theorem part15440 : scan (.fork 59 deck) 1 7 5 f15440 4 13442 2552 = true := by decide +kernel
theorem part15442 : scan (.fork 59 deck) 1 7 5 f15442 4 15442 2554 = true := by decide +kernel
theorem part15444 : scan (.fork 59 deck) 1 7 5 f15444 4 17442 2556 = true := by decide +kernel
theorem part15445 : scan (.fork 59 deck) 1 7 5 f15445 4 18442 2557 = true := by decide +kernel
theorem part15446 : scan (.fork 59 deck) 1 7 5 f15446 4 19442 2558 = true := by decide +kernel
theorem part812 : scan (.fork 59 deck) 1 7 6 f812 3 1442 254 = true := by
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
    · exact part15440
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15442
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15444
  · apply takeCell
    · decide +kernel
    · exact part15445
  · apply takeCell
    · decide +kernel
    · exact part15446

theorem part15448 : scan (.fork 59 deck) 1 7 5 f15448 4 2542 2551 = true := by decide +kernel
theorem part15449 : scan (.fork 59 deck) 1 7 5 f15449 4 3542 2552 = true := by decide +kernel
theorem part15450 : scan (.fork 59 deck) 1 7 5 f15450 4 4542 2553 = true := by decide +kernel
theorem part15451 : scan (.fork 59 deck) 1 7 5 f15451 4 5542 2554 = true := by decide +kernel
theorem part15452 : scan (.fork 59 deck) 1 7 5 f15452 4 6542 2555 = true := by decide +kernel
theorem part15454 : scan (.fork 59 deck) 1 7 5 f15454 4 8542 2557 = true := by decide +kernel
theorem part15456 : scan (.fork 59 deck) 1 7 5 f15456 4 10542 2559 = true := by decide +kernel
theorem part15458 : scan (.fork 59 deck) 1 7 5 f15458 4 12542 2561 = true := by decide +kernel
theorem part15459 : scan (.fork 59 deck) 1 7 5 f15459 4 13542 2562 = true := by decide +kernel
theorem part813 : scan (.fork 59 deck) 1 7 6 f813 3 1542 255 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15448
  · apply takeCell
    · decide +kernel
    · exact part15449
  · apply takeCell
    · decide +kernel
    · exact part15450
  · apply takeCell
    · decide +kernel
    · exact part15451
  · apply takeCell
    · decide +kernel
    · exact part15452
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15454
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15456
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15458
  · apply takeCell
    · decide +kernel
    · exact part15459
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part15480 : scan (.fork 59 deck) 1 7 5 f15480 4 15642 2574 = true := by decide +kernel
theorem part15482 : scan (.fork 59 deck) 1 7 5 f15482 4 17642 2576 = true := by decide +kernel
theorem part814 : scan (.fork 59 deck) 1 7 6 f814 3 1642 256 = true := by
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
    · exact part15480
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15482
  · decide +kernel
  · decide +kernel

theorem part15485 : scan (.fork 59 deck) 1 7 5 f15485 4 1742 2570 = true := by decide +kernel
theorem part15491 : scan (.fork 59 deck) 1 7 5 f15491 4 7742 2576 = true := by decide +kernel
theorem part15492 : scan (.fork 59 deck) 1 7 5 f15492 4 8742 2577 = true := by decide +kernel
theorem part15494 : scan (.fork 59 deck) 1 7 5 f15494 4 10742 2579 = true := by decide +kernel
theorem part15495 : scan (.fork 59 deck) 1 7 5 f15495 4 11742 2580 = true := by decide +kernel
theorem part15496 : scan (.fork 59 deck) 1 7 5 f15496 4 12742 2581 = true := by decide +kernel
theorem part15498 : scan (.fork 59 deck) 1 7 5 f15498 4 14742 2583 = true := by decide +kernel
theorem part15499 : scan (.fork 59 deck) 1 7 5 f15499 4 15742 2584 = true := by decide +kernel
theorem part815 : scan (.fork 59 deck) 1 7 6 f815 3 1742 257 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part15485
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15491
  · apply takeCell
    · decide +kernel
    · exact part15492
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15494
  · apply takeCell
    · decide +kernel
    · exact part15495
  · apply takeCell
    · decide +kernel
    · exact part15496
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15498
  · apply takeCell
    · decide +kernel
    · exact part15499
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part816 : scan (.fork 59 deck) 1 7 6 f816 3 1842 258 = true := by decide +kernel
theorem part42 : scan (.fork 59 deck) 1 7 7 f42 2 42 24 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part800
  · apply takeCell
    · decide +kernel
    · exact part801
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
  · apply takeCell
    · decide +kernel
    · exact part811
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

theorem part818 : scan (.fork 59 deck) 1 7 6 f818 3 152 251 = true := by decide +kernel
theorem part15562 : scan (.fork 59 deck) 1 7 5 f15562 4 1252 2521 = true := by decide +kernel
theorem part15564 : scan (.fork 59 deck) 1 7 5 f15564 4 3252 2523 = true := by decide +kernel
theorem part15566 : scan (.fork 59 deck) 1 7 5 f15566 4 5252 2525 = true := by decide +kernel
theorem part15567 : scan (.fork 59 deck) 1 7 5 f15567 4 6252 2526 = true := by decide +kernel
theorem part15568 : scan (.fork 59 deck) 1 7 5 f15568 4 7252 2527 = true := by decide +kernel
theorem part15569 : scan (.fork 59 deck) 1 7 5 f15569 4 8252 2528 = true := by decide +kernel
theorem part15570 : scan (.fork 59 deck) 1 7 5 f15570 4 9252 2529 = true := by decide +kernel
theorem part15572 : scan (.fork 59 deck) 1 7 5 f15572 4 11252 2531 = true := by decide +kernel
theorem part819 : scan (.fork 59 deck) 1 7 6 f819 3 252 252 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15564
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15566
  · apply takeCell
    · decide +kernel
    · exact part15567
  · apply takeCell
    · decide +kernel
    · exact part15568
  · apply takeCell
    · decide +kernel
    · exact part15569
  · apply takeCell
    · decide +kernel
    · exact part15570
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15572
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part820 : scan (.fork 59 deck) 1 7 6 f820 3 352 253 = true := by decide +kernel
theorem part821 : scan (.fork 59 deck) 1 7 6 f821 3 452 254 = true := by decide +kernel
theorem part822 : scan (.fork 59 deck) 1 7 6 f822 3 552 255 = true := by decide +kernel
theorem part15694 : scan (.fork 59 deck) 1 7 5 f15694 4 952 2590 = true := by decide +kernel
theorem part15695 : scan (.fork 59 deck) 1 7 5 f15695 4 1952 2591 = true := by decide +kernel
theorem part15696 : scan (.fork 59 deck) 1 7 5 f15696 4 2952 2592 = true := by decide +kernel
theorem part15697 : scan (.fork 59 deck) 1 7 5 f15697 4 3952 2593 = true := by decide +kernel
theorem part15698 : scan (.fork 59 deck) 1 7 5 f15698 4 4952 2594 = true := by decide +kernel
theorem part15699 : scan (.fork 59 deck) 1 7 5 f15699 4 5952 2595 = true := by decide +kernel
theorem part15701 : scan (.fork 59 deck) 1 7 5 f15701 4 7952 2597 = true := by decide +kernel
theorem part15703 : scan (.fork 59 deck) 1 7 5 f15703 4 9952 2599 = true := by decide +kernel
theorem part15704 : scan (.fork 59 deck) 1 7 5 f15704 4 10952 2600 = true := by decide +kernel
theorem part15706 : scan (.fork 59 deck) 1 7 5 f15706 4 12952 2602 = true := by decide +kernel
theorem part15707 : scan (.fork 59 deck) 1 7 5 f15707 4 13952 2603 = true := by decide +kernel
theorem part15709 : scan (.fork 59 deck) 1 7 5 f15709 4 15952 2605 = true := by decide +kernel
theorem part15710 : scan (.fork 59 deck) 1 7 5 f15710 4 16952 2606 = true := by decide +kernel
theorem part826 : scan (.fork 59 deck) 1 7 6 f826 3 952 259 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part15694
  · apply takeCell
    · decide +kernel
    · exact part15695
  · apply takeCell
    · decide +kernel
    · exact part15696
  · apply takeCell
    · decide +kernel
    · exact part15697
  · apply takeCell
    · decide +kernel
    · exact part15698
  · apply takeCell
    · decide +kernel
    · exact part15699
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15701
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15703
  · apply takeCell
    · decide +kernel
    · exact part15704
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15706
  · apply takeCell
    · decide +kernel
    · exact part15707
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15709
  · apply takeCell
    · decide +kernel
    · exact part15710
  · decide +kernel
  · decide +kernel

theorem part828 : scan (.fork 59 deck) 1 7 6 f828 3 1152 261 = true := by decide +kernel
theorem part830 : scan (.fork 59 deck) 1 7 6 f830 3 1352 263 = true := by decide +kernel
theorem part43 : scan (.fork 59 deck) 1 7 7 f43 2 52 25 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part818
  · apply takeCell
    · decide +kernel
    · exact part819
  · apply takeCell
    · decide +kernel
    · exact part820
  · apply takeCell
    · decide +kernel
    · exact part821
  · apply takeCell
    · decide +kernel
    · exact part822
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part826
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part828
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part830
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part15941 : scan (.fork 59 deck) 1 7 5 f15941 4 362 2630 = true := by decide +kernel
theorem part15943 : scan (.fork 59 deck) 1 7 5 f15943 4 2362 2632 = true := by decide +kernel
theorem part15944 : scan (.fork 59 deck) 1 7 5 f15944 4 3362 2633 = true := by decide +kernel
theorem part15945 : scan (.fork 59 deck) 1 7 5 f15945 4 4362 2634 = true := by decide +kernel
theorem part15946 : scan (.fork 59 deck) 1 7 5 f15946 4 5362 2635 = true := by decide +kernel
theorem part15950 : scan (.fork 59 deck) 1 7 5 f15950 4 9362 2639 = true := by decide +kernel
theorem part15953 : scan (.fork 59 deck) 1 7 5 f15953 4 12362 2642 = true := by decide +kernel
theorem part15954 : scan (.fork 59 deck) 1 7 5 f15954 4 13362 2643 = true := by decide +kernel
theorem part15955 : scan (.fork 59 deck) 1 7 5 f15955 4 14362 2644 = true := by decide +kernel
theorem part15956 : scan (.fork 59 deck) 1 7 5 f15956 4 15362 2645 = true := by decide +kernel
theorem part15958 : scan (.fork 59 deck) 1 7 5 f15958 4 17362 2647 = true := by decide +kernel
theorem part839 : scan (.fork 59 deck) 1 7 6 f839 3 362 263 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part15941
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15943
  · apply takeCell
    · decide +kernel
    · exact part15944
  · apply takeCell
    · decide +kernel
    · exact part15945
  · apply takeCell
    · decide +kernel
    · exact part15946
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15950
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15953
  · apply takeCell
    · decide +kernel
    · exact part15954
  · apply takeCell
    · decide +kernel
    · exact part15955
  · apply takeCell
    · decide +kernel
    · exact part15956
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15958
  · decide +kernel

theorem part303240 : scan (.fork 59 deck) 1 7 4 f303240 5 462 26400 = true := by decide +kernel
theorem part303242 : scan (.fork 59 deck) 1 7 4 f303242 5 20462 26402 = true := by decide +kernel
theorem part303244 : scan (.fork 59 deck) 1 7 4 f303244 5 40462 26404 = true := by decide +kernel
theorem part303246 : scan (.fork 59 deck) 1 7 4 f303246 5 60462 26406 = true := by decide +kernel
theorem part303248 : scan (.fork 59 deck) 1 7 4 f303248 5 80462 26408 = true := by decide +kernel
theorem part303249 : scan (.fork 59 deck) 1 7 4 f303249 5 90462 26409 = true := by decide +kernel
theorem part15960 : scan (.fork 59 deck) 1 7 5 f15960 4 462 2640 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part303240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part303242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part303244
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part303246
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part303248
  · apply takeCell
    · decide +kernel
    · exact part303249
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part303280 : scan (.fork 59 deck) 1 7 4 f303280 5 22462 26422 = true := by decide +kernel
theorem part303282 : scan (.fork 59 deck) 1 7 4 f303282 5 42462 26424 = true := by decide +kernel
theorem part303283 : scan (.fork 59 deck) 1 7 4 f303283 5 52462 26425 = true := by decide +kernel
theorem part303284 : scan (.fork 59 deck) 1 7 4 f303284 5 62462 26426 = true := by decide +kernel
theorem part303285 : scan (.fork 59 deck) 1 7 4 f303285 5 72462 26427 = true := by decide +kernel
theorem part303286 : scan (.fork 59 deck) 1 7 4 f303286 5 82462 26428 = true := by decide +kernel
theorem part15962 : scan (.fork 59 deck) 1 7 5 f15962 4 2462 2642 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part303280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part303282
  · apply takeCell
    · decide +kernel
    · exact part303283
  · apply takeCell
    · decide +kernel
    · exact part303284
  · apply takeCell
    · decide +kernel
    · exact part303285
  · apply takeCell
    · decide +kernel
    · exact part303286
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part15963 : scan (.fork 59 deck) 1 7 5 f15963 4 3462 2643 = true := by decide +kernel
theorem part15964 : scan (.fork 59 deck) 1 7 5 f15964 4 4462 2644 = true := by decide +kernel
theorem part15965 : scan (.fork 59 deck) 1 7 5 f15965 4 5462 2645 = true := by decide +kernel
theorem part15966 : scan (.fork 59 deck) 1 7 5 f15966 4 6462 2646 = true := by decide +kernel
theorem part15968 : scan (.fork 59 deck) 1 7 5 f15968 4 8462 2648 = true := by decide +kernel
theorem part15969 : scan (.fork 59 deck) 1 7 5 f15969 4 9462 2649 = true := by decide +kernel
theorem part15970 : scan (.fork 59 deck) 1 7 5 f15970 4 10462 2650 = true := by decide +kernel
theorem part15971 : scan (.fork 59 deck) 1 7 5 f15971 4 11462 2651 = true := by decide +kernel
theorem part15972 : scan (.fork 59 deck) 1 7 5 f15972 4 12462 2652 = true := by decide +kernel
theorem part15973 : scan (.fork 59 deck) 1 7 5 f15973 4 13462 2653 = true := by decide +kernel
theorem part15974 : scan (.fork 59 deck) 1 7 5 f15974 4 14462 2654 = true := by decide +kernel
theorem part15975 : scan (.fork 59 deck) 1 7 5 f15975 4 15462 2655 = true := by decide +kernel
theorem part15976 : scan (.fork 59 deck) 1 7 5 f15976 4 16462 2656 = true := by decide +kernel
theorem part15977 : scan (.fork 59 deck) 1 7 5 f15977 4 17462 2657 = true := by decide +kernel
theorem part15978 : scan (.fork 59 deck) 1 7 5 f15978 4 18462 2658 = true := by decide +kernel
theorem part840 : scan (.fork 59 deck) 1 7 6 f840 3 462 264 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part15960
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15962
  · apply takeCell
    · decide +kernel
    · exact part15963
  · apply takeCell
    · decide +kernel
    · exact part15964
  · apply takeCell
    · decide +kernel
    · exact part15965
  · apply takeCell
    · decide +kernel
    · exact part15966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part15968
  · apply takeCell
    · decide +kernel
    · exact part15969
  · apply takeCell
    · decide +kernel
    · exact part15970
  · apply takeCell
    · decide +kernel
    · exact part15971
  · apply takeCell
    · decide +kernel
    · exact part15972
  · apply takeCell
    · decide +kernel
    · exact part15973
  · apply takeCell
    · decide +kernel
    · exact part15974
  · apply takeCell
    · decide +kernel
    · exact part15975
  · apply takeCell
    · decide +kernel
    · exact part15976
  · apply takeCell
    · decide +kernel
    · exact part15977
  · apply takeCell
    · decide +kernel
    · exact part15978

theorem part841 : scan (.fork 59 deck) 1 7 6 f841 3 562 265 = true := by decide +kernel
theorem part15999 : scan (.fork 59 deck) 1 7 5 f15999 4 1662 2661 = true := by decide +kernel
theorem part16000 : scan (.fork 59 deck) 1 7 5 f16000 4 2662 2662 = true := by decide +kernel
theorem part16002 : scan (.fork 59 deck) 1 7 5 f16002 4 4662 2664 = true := by decide +kernel
theorem part16003 : scan (.fork 59 deck) 1 7 5 f16003 4 5662 2665 = true := by decide +kernel
theorem part304080 : scan (.fork 59 deck) 1 7 4 f304080 5 46662 26664 = true := by decide +kernel
theorem part304082 : scan (.fork 59 deck) 1 7 4 f304082 5 66662 26666 = true := by decide +kernel
theorem part304084 : scan (.fork 59 deck) 1 7 4 f304084 5 86662 26668 = true := by decide +kernel
theorem part304086 : scan (.fork 59 deck) 1 7 4 f304086 5 106662 26670 = true := by decide +kernel
theorem part16004 : scan (.fork 59 deck) 1 7 5 f16004 4 6662 2666 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304082
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304084
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304086
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16005 : scan (.fork 59 deck) 1 7 5 f16005 4 7662 2667 = true := by decide +kernel
theorem part16006 : scan (.fork 59 deck) 1 7 5 f16006 4 8662 2668 = true := by decide +kernel
theorem part16008 : scan (.fork 59 deck) 1 7 5 f16008 4 10662 2670 = true := by decide +kernel
theorem part16010 : scan (.fork 59 deck) 1 7 5 f16010 4 12662 2672 = true := by decide +kernel
theorem part16012 : scan (.fork 59 deck) 1 7 5 f16012 4 14662 2674 = true := by decide +kernel
theorem part16014 : scan (.fork 59 deck) 1 7 5 f16014 4 16662 2676 = true := by decide +kernel
theorem part16015 : scan (.fork 59 deck) 1 7 5 f16015 4 17662 2677 = true := by decide +kernel
theorem part16016 : scan (.fork 59 deck) 1 7 5 f16016 4 18662 2678 = true := by decide +kernel
theorem part842 : scan (.fork 59 deck) 1 7 6 f842 3 662 266 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part16005
  · apply takeCell
    · decide +kernel
    · exact part16006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16008
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16010
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16012
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16014
  · apply takeCell
    · decide +kernel
    · exact part16015
  · apply takeCell
    · decide +kernel
    · exact part16016

theorem part16017 : scan (.fork 59 deck) 1 7 5 f16017 4 762 2670 = true := by decide +kernel
theorem part304342 : scan (.fork 59 deck) 1 7 4 f304342 5 1762 26710 = true := by decide +kernel
theorem part304343 : scan (.fork 59 deck) 1 7 4 f304343 5 11762 26711 = true := by decide +kernel
theorem part304344 : scan (.fork 59 deck) 1 7 4 f304344 5 21762 26712 = true := by decide +kernel
theorem part304345 : scan (.fork 59 deck) 1 7 4 f304345 5 31762 26713 = true := by decide +kernel
theorem part304348 : scan (.fork 59 deck) 1 7 4 f304348 5 61762 26716 = true := by decide +kernel
theorem part304358 : scan (.fork 59 deck) 1 7 4 f304358 5 161762 26726 = true := by decide +kernel
theorem part304360 : scan (.fork 59 deck) 1 7 4 f304360 5 181762 26728 = true := by decide +kernel
theorem part16018 : scan (.fork 59 deck) 1 7 5 f16018 4 1762 2671 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part304342
  · apply takeCell
    · decide +kernel
    · exact part304343
  · apply takeCell
    · decide +kernel
    · exact part304344
  · apply takeCell
    · decide +kernel
    · exact part304345
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304348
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
    · exact part304358
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304360

theorem part16019 : scan (.fork 59 deck) 1 7 5 f16019 4 2762 2672 = true := by decide +kernel
theorem part16026 : scan (.fork 59 deck) 1 7 5 f16026 4 9762 2679 = true := by decide +kernel
theorem part843 : scan (.fork 59 deck) 1 7 6 f843 3 762 267 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16017
  · apply takeCell
    · decide +kernel
    · exact part16018
  · apply takeCell
    · decide +kernel
    · exact part16019
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16026
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16039 : scan (.fork 59 deck) 1 7 5 f16039 4 3862 2683 = true := by decide +kernel
theorem part16040 : scan (.fork 59 deck) 1 7 5 f16040 4 4862 2684 = true := by decide +kernel
theorem part16042 : scan (.fork 59 deck) 1 7 5 f16042 4 6862 2686 = true := by decide +kernel
theorem part16043 : scan (.fork 59 deck) 1 7 5 f16043 4 7862 2687 = true := by decide +kernel
theorem part16044 : scan (.fork 59 deck) 1 7 5 f16044 4 8862 2688 = true := by decide +kernel
theorem part16046 : scan (.fork 59 deck) 1 7 5 f16046 4 10862 2690 = true := by decide +kernel
theorem part304920 : scan (.fork 59 deck) 1 7 4 f304920 5 92862 26928 = true := by decide +kernel
theorem part304922 : scan (.fork 59 deck) 1 7 4 f304922 5 112862 26930 = true := by decide +kernel
theorem part304924 : scan (.fork 59 deck) 1 7 4 f304924 5 132862 26932 = true := by decide +kernel
theorem part304926 : scan (.fork 59 deck) 1 7 4 f304926 5 152862 26934 = true := by decide +kernel
theorem part304928 : scan (.fork 59 deck) 1 7 4 f304928 5 172862 26936 = true := by decide +kernel
theorem part304930 : scan (.fork 59 deck) 1 7 4 f304930 5 192862 26938 = true := by decide +kernel
theorem part16048 : scan (.fork 59 deck) 1 7 5 f16048 4 12862 2692 = true := by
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
    · exact part304920
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304922
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304924
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304926
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304928
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part304930

theorem part16050 : scan (.fork 59 deck) 1 7 5 f16050 4 14862 2694 = true := by decide +kernel
theorem part16052 : scan (.fork 59 deck) 1 7 5 f16052 4 16862 2696 = true := by decide +kernel
theorem part16053 : scan (.fork 59 deck) 1 7 5 f16053 4 17862 2697 = true := by decide +kernel
theorem part16054 : scan (.fork 59 deck) 1 7 5 f16054 4 18862 2698 = true := by decide +kernel
theorem part844 : scan (.fork 59 deck) 1 7 6 f844 3 862 268 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16039
  · apply takeCell
    · decide +kernel
    · exact part16040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16042
  · apply takeCell
    · decide +kernel
    · exact part16043
  · apply takeCell
    · decide +kernel
    · exact part16044
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16046
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16048
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16050
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16052
  · apply takeCell
    · decide +kernel
    · exact part16053
  · apply takeCell
    · decide +kernel
    · exact part16054

theorem part16055 : scan (.fork 59 deck) 1 7 5 f16055 4 962 2690 = true := by decide +kernel
theorem part16056 : scan (.fork 59 deck) 1 7 5 f16056 4 1962 2691 = true := by decide +kernel
theorem part16058 : scan (.fork 59 deck) 1 7 5 f16058 4 3962 2693 = true := by decide +kernel
theorem part16059 : scan (.fork 59 deck) 1 7 5 f16059 4 4962 2694 = true := by decide +kernel
theorem part16064 : scan (.fork 59 deck) 1 7 5 f16064 4 9962 2699 = true := by decide +kernel
theorem part845 : scan (.fork 59 deck) 1 7 6 f845 3 962 269 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16055
  · apply takeCell
    · decide +kernel
    · exact part16056
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16058
  · apply takeCell
    · decide +kernel
    · exact part16059
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16064
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16079 : scan (.fork 59 deck) 1 7 5 f16079 4 6062 2705 = true := by decide +kernel
theorem part305520 : scan (.fork 59 deck) 1 7 4 f305520 5 7062 27060 = true := by decide +kernel
theorem part305526 : scan (.fork 59 deck) 1 7 4 f305526 5 67062 27066 = true := by decide +kernel
theorem part305534 : scan (.fork 59 deck) 1 7 4 f305534 5 147062 27074 = true := by decide +kernel
theorem part305535 : scan (.fork 59 deck) 1 7 4 f305535 5 157062 27075 = true := by decide +kernel
theorem part305536 : scan (.fork 59 deck) 1 7 4 f305536 5 167062 27076 = true := by decide +kernel
theorem part16080 : scan (.fork 59 deck) 1 7 5 f16080 4 7062 2706 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part305520
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part305526
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part305534
  · apply takeCell
    · decide +kernel
    · exact part305535
  · apply takeCell
    · decide +kernel
    · exact part305536
  · decide +kernel
  · decide +kernel

theorem part16082 : scan (.fork 59 deck) 1 7 5 f16082 4 9062 2708 = true := by decide +kernel
theorem part16084 : scan (.fork 59 deck) 1 7 5 f16084 4 11062 2710 = true := by decide +kernel
theorem part16085 : scan (.fork 59 deck) 1 7 5 f16085 4 12062 2711 = true := by decide +kernel
theorem part16086 : scan (.fork 59 deck) 1 7 5 f16086 4 13062 2712 = true := by decide +kernel
theorem part305680 : scan (.fork 59 deck) 1 7 4 f305680 5 95062 27148 = true := by decide +kernel
theorem part305682 : scan (.fork 59 deck) 1 7 4 f305682 5 115062 27150 = true := by decide +kernel
theorem part305684 : scan (.fork 59 deck) 1 7 4 f305684 5 135062 27152 = true := by decide +kernel
theorem part305686 : scan (.fork 59 deck) 1 7 4 f305686 5 155062 27154 = true := by decide +kernel
theorem part305687 : scan (.fork 59 deck) 1 7 4 f305687 5 165062 27155 = true := by decide +kernel
theorem part305688 : scan (.fork 59 deck) 1 7 4 f305688 5 175062 27156 = true := by decide +kernel
theorem part305690 : scan (.fork 59 deck) 1 7 4 f305690 5 195062 27158 = true := by decide +kernel
theorem part16088 : scan (.fork 59 deck) 1 7 5 f16088 4 15062 2714 = true := by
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
    · exact part305680
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part305682
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part305684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part305686
  · apply takeCell
    · decide +kernel
    · exact part305687
  · apply takeCell
    · decide +kernel
    · exact part305688
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part305690

theorem part16089 : scan (.fork 59 deck) 1 7 5 f16089 4 16062 2715 = true := by decide +kernel
theorem part16090 : scan (.fork 59 deck) 1 7 5 f16090 4 17062 2716 = true := by decide +kernel
theorem part16091 : scan (.fork 59 deck) 1 7 5 f16091 4 18062 2717 = true := by decide +kernel
theorem part846 : scan (.fork 59 deck) 1 7 6 f846 3 1062 270 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16079
  · apply takeCell
    · decide +kernel
    · exact part16080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16082
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16084
  · apply takeCell
    · decide +kernel
    · exact part16085
  · apply takeCell
    · decide +kernel
    · exact part16086
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16088
  · apply takeCell
    · decide +kernel
    · exact part16089
  · apply takeCell
    · decide +kernel
    · exact part16090
  · apply takeCell
    · decide +kernel
    · exact part16091
  · decide +kernel

theorem part16093 : scan (.fork 59 deck) 1 7 5 f16093 4 1162 2710 = true := by decide +kernel
theorem part16094 : scan (.fork 59 deck) 1 7 5 f16094 4 2162 2711 = true := by decide +kernel
theorem part16096 : scan (.fork 59 deck) 1 7 5 f16096 4 4162 2713 = true := by decide +kernel
theorem part16098 : scan (.fork 59 deck) 1 7 5 f16098 4 6162 2715 = true := by decide +kernel
theorem part16099 : scan (.fork 59 deck) 1 7 5 f16099 4 7162 2716 = true := by decide +kernel
theorem part16102 : scan (.fork 59 deck) 1 7 5 f16102 4 10162 2719 = true := by decide +kernel
theorem part847 : scan (.fork 59 deck) 1 7 6 f847 3 1162 271 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16093
  · apply takeCell
    · decide +kernel
    · exact part16094
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16096
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16098
  · apply takeCell
    · decide +kernel
    · exact part16099
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16102
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16120 : scan (.fork 59 deck) 1 7 5 f16120 4 9262 2728 = true := by decide +kernel
theorem part16122 : scan (.fork 59 deck) 1 7 5 f16122 4 11262 2730 = true := by decide +kernel
theorem part16124 : scan (.fork 59 deck) 1 7 5 f16124 4 13262 2732 = true := by decide +kernel
theorem part306402 : scan (.fork 59 deck) 1 7 4 f306402 5 95262 27348 = true := by decide +kernel
theorem part306404 : scan (.fork 59 deck) 1 7 4 f306404 5 115262 27350 = true := by decide +kernel
theorem part306406 : scan (.fork 59 deck) 1 7 4 f306406 5 135262 27352 = true := by decide +kernel
theorem part306408 : scan (.fork 59 deck) 1 7 4 f306408 5 155262 27354 = true := by decide +kernel
theorem part16126 : scan (.fork 59 deck) 1 7 5 f16126 4 15262 2734 = true := by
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
    · exact part306402
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part306404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part306406
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part306408
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16127 : scan (.fork 59 deck) 1 7 5 f16127 4 16262 2735 = true := by decide +kernel
theorem part306440 : scan (.fork 59 deck) 1 7 4 f306440 5 97262 27368 = true := by decide +kernel
theorem part306442 : scan (.fork 59 deck) 1 7 4 f306442 5 117262 27370 = true := by decide +kernel
theorem part306444 : scan (.fork 59 deck) 1 7 4 f306444 5 137262 27372 = true := by decide +kernel
theorem part306446 : scan (.fork 59 deck) 1 7 4 f306446 5 157262 27374 = true := by decide +kernel
theorem part306448 : scan (.fork 59 deck) 1 7 4 f306448 5 177262 27376 = true := by decide +kernel
theorem part306450 : scan (.fork 59 deck) 1 7 4 f306450 5 197262 27378 = true := by decide +kernel
theorem part16128 : scan (.fork 59 deck) 1 7 5 f16128 4 17262 2736 = true := by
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
    · exact part306440
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part306442
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part306444
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part306446
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part306448
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part306450

theorem part16129 : scan (.fork 59 deck) 1 7 5 f16129 4 18262 2737 = true := by decide +kernel
theorem part16130 : scan (.fork 59 deck) 1 7 5 f16130 4 19262 2738 = true := by decide +kernel
theorem part848 : scan (.fork 59 deck) 1 7 6 f848 3 1262 272 = true := by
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
    · exact part16120
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16122
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16124
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16126
  · apply takeCell
    · decide +kernel
    · exact part16127
  · apply takeCell
    · decide +kernel
    · exact part16128
  · apply takeCell
    · decide +kernel
    · exact part16129
  · apply takeCell
    · decide +kernel
    · exact part16130

theorem part849 : scan (.fork 59 deck) 1 7 6 f849 3 1362 273 = true := by decide +kernel
theorem part307042 : scan (.fork 59 deck) 1 7 4 f307042 5 31462 27502 = true := by decide +kernel
theorem part307044 : scan (.fork 59 deck) 1 7 4 f307044 5 51462 27504 = true := by decide +kernel
theorem part307046 : scan (.fork 59 deck) 1 7 4 f307046 5 71462 27506 = true := by decide +kernel
theorem part307047 : scan (.fork 59 deck) 1 7 4 f307047 5 81462 27507 = true := by decide +kernel
theorem part307050 : scan (.fork 59 deck) 1 7 4 f307050 5 111462 27510 = true := by decide +kernel
theorem part16160 : scan (.fork 59 deck) 1 7 5 f16160 4 11462 2750 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307044
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307046
  · apply takeCell
    · decide +kernel
    · exact part307047
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307050
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16161 : scan (.fork 59 deck) 1 7 5 f16161 4 12462 2751 = true := by decide +kernel
theorem part16162 : scan (.fork 59 deck) 1 7 5 f16162 4 13462 2752 = true := by decide +kernel
theorem part307120 : scan (.fork 59 deck) 1 7 4 f307120 5 55462 27544 = true := by decide +kernel
theorem part307122 : scan (.fork 59 deck) 1 7 4 f307122 5 75462 27546 = true := by decide +kernel
theorem part307124 : scan (.fork 59 deck) 1 7 4 f307124 5 95462 27548 = true := by decide +kernel
theorem part307125 : scan (.fork 59 deck) 1 7 4 f307125 5 105462 27549 = true := by decide +kernel
theorem part307126 : scan (.fork 59 deck) 1 7 4 f307126 5 115462 27550 = true := by decide +kernel
theorem part16164 : scan (.fork 59 deck) 1 7 5 f16164 4 15462 2754 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307120
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307122
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307124
  · apply takeCell
    · decide +kernel
    · exact part307125
  · apply takeCell
    · decide +kernel
    · exact part307126
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16165 : scan (.fork 59 deck) 1 7 5 f16165 4 16462 2755 = true := by decide +kernel
theorem part307160 : scan (.fork 59 deck) 1 7 4 f307160 5 77462 27566 = true := by decide +kernel
theorem part307162 : scan (.fork 59 deck) 1 7 4 f307162 5 97462 27568 = true := by decide +kernel
theorem part307164 : scan (.fork 59 deck) 1 7 4 f307164 5 117462 27570 = true := by decide +kernel
theorem part307166 : scan (.fork 59 deck) 1 7 4 f307166 5 137462 27572 = true := by decide +kernel
theorem part307167 : scan (.fork 59 deck) 1 7 4 f307167 5 147462 27573 = true := by decide +kernel
theorem part307168 : scan (.fork 59 deck) 1 7 4 f307168 5 157462 27574 = true := by decide +kernel
theorem part307170 : scan (.fork 59 deck) 1 7 4 f307170 5 177462 27576 = true := by decide +kernel
theorem part307171 : scan (.fork 59 deck) 1 7 4 f307171 5 187462 27577 = true := by decide +kernel
theorem part16166 : scan (.fork 59 deck) 1 7 5 f16166 4 17462 2756 = true := by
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
    · exact part307160
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307162
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307164
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307166
  · apply takeCell
    · decide +kernel
    · exact part307167
  · apply takeCell
    · decide +kernel
    · exact part307168
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307170
  · apply takeCell
    · decide +kernel
    · exact part307171
  · decide +kernel

theorem part16167 : scan (.fork 59 deck) 1 7 5 f16167 4 18462 2757 = true := by decide +kernel
theorem part16168 : scan (.fork 59 deck) 1 7 5 f16168 4 19462 2758 = true := by decide +kernel
theorem part850 : scan (.fork 59 deck) 1 7 6 f850 3 1462 274 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part16161
  · apply takeCell
    · decide +kernel
    · exact part16162
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16164
  · apply takeCell
    · decide +kernel
    · exact part16165
  · apply takeCell
    · decide +kernel
    · exact part16166
  · apply takeCell
    · decide +kernel
    · exact part16167
  · apply takeCell
    · decide +kernel
    · exact part16168

theorem part16169 : scan (.fork 59 deck) 1 7 5 f16169 4 1562 2750 = true := by decide +kernel
theorem part16170 : scan (.fork 59 deck) 1 7 5 f16170 4 2562 2751 = true := by decide +kernel
theorem part16171 : scan (.fork 59 deck) 1 7 5 f16171 4 3562 2752 = true := by decide +kernel
theorem part16172 : scan (.fork 59 deck) 1 7 5 f16172 4 4562 2753 = true := by decide +kernel
theorem part16173 : scan (.fork 59 deck) 1 7 5 f16173 4 5562 2754 = true := by decide +kernel
theorem part16174 : scan (.fork 59 deck) 1 7 5 f16174 4 6562 2755 = true := by decide +kernel
theorem part16175 : scan (.fork 59 deck) 1 7 5 f16175 4 7562 2756 = true := by decide +kernel
theorem part16176 : scan (.fork 59 deck) 1 7 5 f16176 4 8562 2757 = true := by decide +kernel
theorem part16178 : scan (.fork 59 deck) 1 7 5 f16178 4 10562 2759 = true := by decide +kernel
theorem part16179 : scan (.fork 59 deck) 1 7 5 f16179 4 11562 2760 = true := by decide +kernel
theorem part851 : scan (.fork 59 deck) 1 7 6 f851 3 1562 275 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16169
  · apply takeCell
    · decide +kernel
    · exact part16170
  · apply takeCell
    · decide +kernel
    · exact part16171
  · apply takeCell
    · decide +kernel
    · exact part16172
  · apply takeCell
    · decide +kernel
    · exact part16173
  · apply takeCell
    · decide +kernel
    · exact part16174
  · apply takeCell
    · decide +kernel
    · exact part16175
  · apply takeCell
    · decide +kernel
    · exact part16176
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16178
  · apply takeCell
    · decide +kernel
    · exact part16179
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16199 : scan (.fork 59 deck) 1 7 5 f16199 4 12662 2771 = true := by decide +kernel
theorem part16200 : scan (.fork 59 deck) 1 7 5 f16200 4 13662 2772 = true := by decide +kernel
theorem part16202 : scan (.fork 59 deck) 1 7 5 f16202 4 15662 2774 = true := by decide +kernel
theorem part307880 : scan (.fork 59 deck) 1 7 4 f307880 5 57662 27764 = true := by decide +kernel
theorem part307882 : scan (.fork 59 deck) 1 7 4 f307882 5 77662 27766 = true := by decide +kernel
theorem part307886 : scan (.fork 59 deck) 1 7 4 f307886 5 117662 27770 = true := by decide +kernel
theorem part307887 : scan (.fork 59 deck) 1 7 4 f307887 5 127662 27771 = true := by decide +kernel
theorem part307888 : scan (.fork 59 deck) 1 7 4 f307888 5 137662 27772 = true := by decide +kernel
theorem part16204 : scan (.fork 59 deck) 1 7 5 f16204 4 17662 2776 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307882
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part307886
  · apply takeCell
    · decide +kernel
    · exact part307887
  · apply takeCell
    · decide +kernel
    · exact part307888
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16205 : scan (.fork 59 deck) 1 7 5 f16205 4 18662 2777 = true := by decide +kernel
theorem part16206 : scan (.fork 59 deck) 1 7 5 f16206 4 19662 2778 = true := by decide +kernel
theorem part852 : scan (.fork 59 deck) 1 7 6 f852 3 1662 276 = true := by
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
    · exact part16199
  · apply takeCell
    · decide +kernel
    · exact part16200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16202
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16204
  · apply takeCell
    · decide +kernel
    · exact part16205
  · apply takeCell
    · decide +kernel
    · exact part16206

theorem part16207 : scan (.fork 59 deck) 1 7 5 f16207 4 1762 2770 = true := by decide +kernel
theorem part16208 : scan (.fork 59 deck) 1 7 5 f16208 4 2762 2771 = true := by decide +kernel
theorem part16211 : scan (.fork 59 deck) 1 7 5 f16211 4 5762 2774 = true := by decide +kernel
theorem part16212 : scan (.fork 59 deck) 1 7 5 f16212 4 6762 2775 = true := by decide +kernel
theorem part16214 : scan (.fork 59 deck) 1 7 5 f16214 4 8762 2777 = true := by decide +kernel
theorem part16216 : scan (.fork 59 deck) 1 7 5 f16216 4 10762 2779 = true := by decide +kernel
theorem part16218 : scan (.fork 59 deck) 1 7 5 f16218 4 12762 2781 = true := by decide +kernel
theorem part16219 : scan (.fork 59 deck) 1 7 5 f16219 4 13762 2782 = true := by decide +kernel
theorem part853 : scan (.fork 59 deck) 1 7 6 f853 3 1762 277 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16207
  · apply takeCell
    · decide +kernel
    · exact part16208
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16211
  · apply takeCell
    · decide +kernel
    · exact part16212
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16214
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16216
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16218
  · apply takeCell
    · decide +kernel
    · exact part16219
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16240 : scan (.fork 59 deck) 1 7 5 f16240 4 15862 2794 = true := by decide +kernel
theorem part16242 : scan (.fork 59 deck) 1 7 5 f16242 4 17862 2796 = true := by decide +kernel
theorem part16244 : scan (.fork 59 deck) 1 7 5 f16244 4 19862 2798 = true := by decide +kernel
theorem part854 : scan (.fork 59 deck) 1 7 6 f854 3 1862 278 = true := by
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
    · exact part16240
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16244

theorem part44 : scan (.fork 59 deck) 1 7 7 f44 2 62 26 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part841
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

theorem part855 : scan (.fork 59 deck) 1 7 6 f855 3 72 270 = true := by decide +kernel
theorem part16264 : scan (.fork 59 deck) 1 7 5 f16264 4 172 2710 = true := by decide +kernel
theorem part16265 : scan (.fork 59 deck) 1 7 5 f16265 4 1172 2711 = true := by decide +kernel
theorem part16266 : scan (.fork 59 deck) 1 7 5 f16266 4 2172 2712 = true := by decide +kernel
theorem part16270 : scan (.fork 59 deck) 1 7 5 f16270 4 6172 2716 = true := by decide +kernel
theorem part16272 : scan (.fork 59 deck) 1 7 5 f16272 4 8172 2718 = true := by decide +kernel
theorem part16273 : scan (.fork 59 deck) 1 7 5 f16273 4 9172 2719 = true := by decide +kernel
theorem part16274 : scan (.fork 59 deck) 1 7 5 f16274 4 10172 2720 = true := by decide +kernel
theorem part16275 : scan (.fork 59 deck) 1 7 5 f16275 4 11172 2721 = true := by decide +kernel
theorem part16276 : scan (.fork 59 deck) 1 7 5 f16276 4 12172 2722 = true := by decide +kernel
theorem part16278 : scan (.fork 59 deck) 1 7 5 f16278 4 14172 2724 = true := by decide +kernel
theorem part16279 : scan (.fork 59 deck) 1 7 5 f16279 4 15172 2725 = true := by decide +kernel
theorem part16280 : scan (.fork 59 deck) 1 7 5 f16280 4 16172 2726 = true := by decide +kernel
theorem part856 : scan (.fork 59 deck) 1 7 6 f856 3 172 271 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16264
  · apply takeCell
    · decide +kernel
    · exact part16265
  · apply takeCell
    · decide +kernel
    · exact part16266
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16270
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16272
  · apply takeCell
    · decide +kernel
    · exact part16273
  · apply takeCell
    · decide +kernel
    · exact part16274
  · apply takeCell
    · decide +kernel
    · exact part16275
  · apply takeCell
    · decide +kernel
    · exact part16276
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16278
  · apply takeCell
    · decide +kernel
    · exact part16279
  · apply takeCell
    · decide +kernel
    · exact part16280
  · decide +kernel
  · decide +kernel

theorem part858 : scan (.fork 59 deck) 1 7 6 f858 3 372 273 = true := by decide +kernel
theorem part859 : scan (.fork 59 deck) 1 7 6 f859 3 472 274 = true := by decide +kernel
theorem part16417 : scan (.fork 59 deck) 1 7 5 f16417 4 1972 2791 = true := by decide +kernel
theorem part16418 : scan (.fork 59 deck) 1 7 5 f16418 4 2972 2792 = true := by decide +kernel
theorem part16419 : scan (.fork 59 deck) 1 7 5 f16419 4 3972 2793 = true := by decide +kernel
theorem part16421 : scan (.fork 59 deck) 1 7 5 f16421 4 5972 2795 = true := by decide +kernel
theorem part16423 : scan (.fork 59 deck) 1 7 5 f16423 4 7972 2797 = true := by decide +kernel
theorem part16425 : scan (.fork 59 deck) 1 7 5 f16425 4 9972 2799 = true := by decide +kernel
theorem part16426 : scan (.fork 59 deck) 1 7 5 f16426 4 10972 2800 = true := by decide +kernel
theorem part16427 : scan (.fork 59 deck) 1 7 5 f16427 4 11972 2801 = true := by decide +kernel
theorem part16428 : scan (.fork 59 deck) 1 7 5 f16428 4 12972 2802 = true := by decide +kernel
theorem part16429 : scan (.fork 59 deck) 1 7 5 f16429 4 13972 2803 = true := by decide +kernel
theorem part864 : scan (.fork 59 deck) 1 7 6 f864 3 972 279 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16417
  · apply takeCell
    · decide +kernel
    · exact part16418
  · apply takeCell
    · decide +kernel
    · exact part16419
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16421
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16423
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16425
  · apply takeCell
    · decide +kernel
    · exact part16426
  · apply takeCell
    · decide +kernel
    · exact part16427
  · apply takeCell
    · decide +kernel
    · exact part16428
  · apply takeCell
    · decide +kernel
    · exact part16429
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part865 : scan (.fork 59 deck) 1 7 6 f865 3 1072 280 = true := by decide +kernel
theorem part45 : scan (.fork 59 deck) 1 7 7 f45 2 72 27 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part865
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part879 : scan (.fork 59 deck) 1 7 6 f879 3 582 285 = true := by decide +kernel
theorem part16720 : scan (.fork 59 deck) 1 7 5 f16720 4 682 2860 = true := by decide +kernel
theorem part16722 : scan (.fork 59 deck) 1 7 5 f16722 4 2682 2862 = true := by decide +kernel
theorem part16726 : scan (.fork 59 deck) 1 7 5 f16726 4 6682 2866 = true := by decide +kernel
theorem part16727 : scan (.fork 59 deck) 1 7 5 f16727 4 7682 2867 = true := by decide +kernel
theorem part16728 : scan (.fork 59 deck) 1 7 5 f16728 4 8682 2868 = true := by decide +kernel
theorem part16729 : scan (.fork 59 deck) 1 7 5 f16729 4 9682 2869 = true := by decide +kernel
theorem part16730 : scan (.fork 59 deck) 1 7 5 f16730 4 10682 2870 = true := by decide +kernel
theorem part16732 : scan (.fork 59 deck) 1 7 5 f16732 4 12682 2872 = true := by decide +kernel
theorem part880 : scan (.fork 59 deck) 1 7 6 f880 3 682 286 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16722
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16726
  · apply takeCell
    · decide +kernel
    · exact part16727
  · apply takeCell
    · decide +kernel
    · exact part16728
  · apply takeCell
    · decide +kernel
    · exact part16729
  · apply takeCell
    · decide +kernel
    · exact part16730
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16732
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part881 : scan (.fork 59 deck) 1 7 6 f881 3 782 287 = true := by decide +kernel
theorem part16759 : scan (.fork 59 deck) 1 7 5 f16759 4 1882 2881 = true := by decide +kernel
theorem part16760 : scan (.fork 59 deck) 1 7 5 f16760 4 2882 2882 = true := by decide +kernel
theorem part16762 : scan (.fork 59 deck) 1 7 5 f16762 4 4882 2884 = true := by decide +kernel
theorem part318519 : scan (.fork 59 deck) 1 7 4 f318519 5 36882 28863 = true := by decide +kernel
theorem part318520 : scan (.fork 59 deck) 1 7 4 f318520 5 46882 28864 = true := by decide +kernel
theorem part318522 : scan (.fork 59 deck) 1 7 4 f318522 5 66882 28866 = true := by decide +kernel
theorem part318524 : scan (.fork 59 deck) 1 7 4 f318524 5 86882 28868 = true := by decide +kernel
theorem part318526 : scan (.fork 59 deck) 1 7 4 f318526 5 106882 28870 = true := by decide +kernel
theorem part16764 : scan (.fork 59 deck) 1 7 5 f16764 4 6882 2886 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part318519
  · apply takeCell
    · decide +kernel
    · exact part318520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part318522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part318524
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part318526
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16765 : scan (.fork 59 deck) 1 7 5 f16765 4 7882 2887 = true := by decide +kernel
theorem part16766 : scan (.fork 59 deck) 1 7 5 f16766 4 8882 2888 = true := by decide +kernel
theorem part16767 : scan (.fork 59 deck) 1 7 5 f16767 4 9882 2889 = true := by decide +kernel
theorem part16768 : scan (.fork 59 deck) 1 7 5 f16768 4 10882 2890 = true := by decide +kernel
theorem part16769 : scan (.fork 59 deck) 1 7 5 f16769 4 11882 2891 = true := by decide +kernel
theorem part16770 : scan (.fork 59 deck) 1 7 5 f16770 4 12882 2892 = true := by decide +kernel
theorem part16771 : scan (.fork 59 deck) 1 7 5 f16771 4 13882 2893 = true := by decide +kernel
theorem part16772 : scan (.fork 59 deck) 1 7 5 f16772 4 14882 2894 = true := by decide +kernel
theorem part16773 : scan (.fork 59 deck) 1 7 5 f16773 4 15882 2895 = true := by decide +kernel
theorem part16774 : scan (.fork 59 deck) 1 7 5 f16774 4 16882 2896 = true := by decide +kernel
theorem part16775 : scan (.fork 59 deck) 1 7 5 f16775 4 17882 2897 = true := by decide +kernel
theorem part16776 : scan (.fork 59 deck) 1 7 5 f16776 4 18882 2898 = true := by decide +kernel
theorem part882 : scan (.fork 59 deck) 1 7 6 f882 3 882 288 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16759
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
  · apply takeCell
    · decide +kernel
    · exact part16767
  · apply takeCell
    · decide +kernel
    · exact part16768
  · apply takeCell
    · decide +kernel
    · exact part16769
  · apply takeCell
    · decide +kernel
    · exact part16770
  · apply takeCell
    · decide +kernel
    · exact part16771
  · apply takeCell
    · decide +kernel
    · exact part16772
  · apply takeCell
    · decide +kernel
    · exact part16773
  · apply takeCell
    · decide +kernel
    · exact part16774
  · apply takeCell
    · decide +kernel
    · exact part16775
  · apply takeCell
    · decide +kernel
    · exact part16776

theorem part16777 : scan (.fork 59 deck) 1 7 5 f16777 4 982 2890 = true := by decide +kernel
theorem part16778 : scan (.fork 59 deck) 1 7 5 f16778 4 1982 2891 = true := by decide +kernel
theorem part16779 : scan (.fork 59 deck) 1 7 5 f16779 4 2982 2892 = true := by decide +kernel
theorem part16786 : scan (.fork 59 deck) 1 7 5 f16786 4 9982 2899 = true := by decide +kernel
theorem part883 : scan (.fork 59 deck) 1 7 6 f883 3 982 289 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16777
  · apply takeCell
    · decide +kernel
    · exact part16778
  · apply takeCell
    · decide +kernel
    · exact part16779
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16786
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16799 : scan (.fork 59 deck) 1 7 5 f16799 4 4082 2903 = true := by decide +kernel
theorem part16800 : scan (.fork 59 deck) 1 7 5 f16800 4 5082 2904 = true := by decide +kernel
theorem part16802 : scan (.fork 59 deck) 1 7 5 f16802 4 7082 2906 = true := by decide +kernel
theorem part319282 : scan (.fork 59 deck) 1 7 4 f319282 5 69082 29086 = true := by decide +kernel
theorem part319284 : scan (.fork 59 deck) 1 7 4 f319284 5 89082 29088 = true := by decide +kernel
theorem part319286 : scan (.fork 59 deck) 1 7 4 f319286 5 109082 29090 = true := by decide +kernel
theorem part319290 : scan (.fork 59 deck) 1 7 4 f319290 5 149082 29094 = true := by decide +kernel
theorem part16804 : scan (.fork 59 deck) 1 7 5 f16804 4 9082 2908 = true := by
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
    · exact part319282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part319284
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part319286
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part319290
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16806 : scan (.fork 59 deck) 1 7 5 f16806 4 11082 2910 = true := by decide +kernel
theorem part16808 : scan (.fork 59 deck) 1 7 5 f16808 4 13082 2912 = true := by decide +kernel
theorem part16810 : scan (.fork 59 deck) 1 7 5 f16810 4 15082 2914 = true := by decide +kernel
theorem part16811 : scan (.fork 59 deck) 1 7 5 f16811 4 16082 2915 = true := by decide +kernel
theorem part16812 : scan (.fork 59 deck) 1 7 5 f16812 4 17082 2916 = true := by decide +kernel
theorem part16814 : scan (.fork 59 deck) 1 7 5 f16814 4 19082 2918 = true := by decide +kernel
theorem part884 : scan (.fork 59 deck) 1 7 6 f884 3 1082 290 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16799
  · apply takeCell
    · decide +kernel
    · exact part16800
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16802
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16804
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16806
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16808
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16810
  · apply takeCell
    · decide +kernel
    · exact part16811
  · apply takeCell
    · decide +kernel
    · exact part16812
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16814

theorem part885 : scan (.fork 59 deck) 1 7 6 f885 3 1182 291 = true := by decide +kernel
theorem part16839 : scan (.fork 59 deck) 1 7 5 f16839 4 6282 2925 = true := by decide +kernel
theorem part16840 : scan (.fork 59 deck) 1 7 5 f16840 4 7282 2926 = true := by decide +kernel
theorem part16842 : scan (.fork 59 deck) 1 7 5 f16842 4 9282 2928 = true := by decide +kernel
theorem part16843 : scan (.fork 59 deck) 1 7 5 f16843 4 10282 2929 = true := by decide +kernel
theorem part320040 : scan (.fork 59 deck) 1 7 4 f320040 5 51282 29304 = true := by decide +kernel
theorem part320041 : scan (.fork 59 deck) 1 7 4 f320041 5 61282 29305 = true := by decide +kernel
theorem part320042 : scan (.fork 59 deck) 1 7 4 f320042 5 71282 29306 = true := by decide +kernel
theorem part320043 : scan (.fork 59 deck) 1 7 4 f320043 5 81282 29307 = true := by decide +kernel
theorem part16844 : scan (.fork 59 deck) 1 7 5 f16844 4 11282 2930 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320040
  · apply takeCell
    · decide +kernel
    · exact part320041
  · apply takeCell
    · decide +kernel
    · exact part320042
  · apply takeCell
    · decide +kernel
    · exact part320043
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16845 : scan (.fork 59 deck) 1 7 5 f16845 4 12282 2931 = true := by decide +kernel
theorem part320080 : scan (.fork 59 deck) 1 7 4 f320080 5 73282 29326 = true := by decide +kernel
theorem part320082 : scan (.fork 59 deck) 1 7 4 f320082 5 93282 29328 = true := by decide +kernel
theorem part320083 : scan (.fork 59 deck) 1 7 4 f320083 5 103282 29329 = true := by decide +kernel
theorem part320084 : scan (.fork 59 deck) 1 7 4 f320084 5 113282 29330 = true := by decide +kernel
theorem part320086 : scan (.fork 59 deck) 1 7 4 f320086 5 133282 29332 = true := by decide +kernel
theorem part320088 : scan (.fork 59 deck) 1 7 4 f320088 5 153282 29334 = true := by decide +kernel
theorem part320090 : scan (.fork 59 deck) 1 7 4 f320090 5 173282 29336 = true := by decide +kernel
theorem part320092 : scan (.fork 59 deck) 1 7 4 f320092 5 193282 29338 = true := by decide +kernel
theorem part16846 : scan (.fork 59 deck) 1 7 5 f16846 4 13282 2932 = true := by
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
    · exact part320080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320082
  · apply takeCell
    · decide +kernel
    · exact part320083
  · apply takeCell
    · decide +kernel
    · exact part320084
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320086
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320088
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320090
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320092

theorem part16847 : scan (.fork 59 deck) 1 7 5 f16847 4 14282 2933 = true := by decide +kernel
theorem part16848 : scan (.fork 59 deck) 1 7 5 f16848 4 15282 2934 = true := by decide +kernel
theorem part16849 : scan (.fork 59 deck) 1 7 5 f16849 4 16282 2935 = true := by decide +kernel
theorem part16850 : scan (.fork 59 deck) 1 7 5 f16850 4 17282 2936 = true := by decide +kernel
theorem part16851 : scan (.fork 59 deck) 1 7 5 f16851 4 18282 2937 = true := by decide +kernel
theorem part16852 : scan (.fork 59 deck) 1 7 5 f16852 4 19282 2938 = true := by decide +kernel
theorem part886 : scan (.fork 59 deck) 1 7 6 f886 3 1282 292 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16839
  · apply takeCell
    · decide +kernel
    · exact part16840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16842
  · apply takeCell
    · decide +kernel
    · exact part16843
  · apply takeCell
    · decide +kernel
    · exact part16844
  · apply takeCell
    · decide +kernel
    · exact part16845
  · apply takeCell
    · decide +kernel
    · exact part16846
  · apply takeCell
    · decide +kernel
    · exact part16847
  · apply takeCell
    · decide +kernel
    · exact part16848
  · apply takeCell
    · decide +kernel
    · exact part16849
  · apply takeCell
    · decide +kernel
    · exact part16850
  · apply takeCell
    · decide +kernel
    · exact part16851
  · apply takeCell
    · decide +kernel
    · exact part16852

theorem part16853 : scan (.fork 59 deck) 1 7 5 f16853 4 1382 2930 = true := by decide +kernel
theorem part16854 : scan (.fork 59 deck) 1 7 5 f16854 4 2382 2931 = true := by decide +kernel
theorem part16856 : scan (.fork 59 deck) 1 7 5 f16856 4 4382 2933 = true := by decide +kernel
theorem part16857 : scan (.fork 59 deck) 1 7 5 f16857 4 5382 2934 = true := by decide +kernel
theorem part16858 : scan (.fork 59 deck) 1 7 5 f16858 4 6382 2935 = true := by decide +kernel
theorem part16859 : scan (.fork 59 deck) 1 7 5 f16859 4 7382 2936 = true := by decide +kernel
theorem part16860 : scan (.fork 59 deck) 1 7 5 f16860 4 8382 2937 = true := by decide +kernel
theorem part16861 : scan (.fork 59 deck) 1 7 5 f16861 4 9382 2938 = true := by decide +kernel
theorem part320382 : scan (.fork 59 deck) 1 7 4 f320382 5 50382 29394 = true := by decide +kernel
theorem part320383 : scan (.fork 59 deck) 1 7 4 f320383 5 60382 29395 = true := by decide +kernel
theorem part320385 : scan (.fork 59 deck) 1 7 4 f320385 5 80382 29397 = true := by decide +kernel
theorem part320387 : scan (.fork 59 deck) 1 7 4 f320387 5 100382 29399 = true := by decide +kernel
theorem part16862 : scan (.fork 59 deck) 1 7 5 f16862 4 10382 2939 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320382
  · apply takeCell
    · decide +kernel
    · exact part320383
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320385
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320387
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16863 : scan (.fork 59 deck) 1 7 5 f16863 4 11382 2940 = true := by decide +kernel
theorem part16866 : scan (.fork 59 deck) 1 7 5 f16866 4 14382 2943 = true := by decide +kernel
theorem part320501 : scan (.fork 59 deck) 1 7 4 f320501 5 106382 29459 = true := by decide +kernel
theorem part320503 : scan (.fork 59 deck) 1 7 4 f320503 5 126382 29461 = true := by decide +kernel
theorem part320505 : scan (.fork 59 deck) 1 7 4 f320505 5 146382 29463 = true := by decide +kernel
theorem part320506 : scan (.fork 59 deck) 1 7 4 f320506 5 156382 29464 = true := by decide +kernel
theorem part320507 : scan (.fork 59 deck) 1 7 4 f320507 5 166382 29465 = true := by decide +kernel
theorem part16868 : scan (.fork 59 deck) 1 7 5 f16868 4 16382 2945 = true := by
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
    · exact part320501
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320503
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part320505
  · apply takeCell
    · decide +kernel
    · exact part320506
  · apply takeCell
    · decide +kernel
    · exact part320507
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16869 : scan (.fork 59 deck) 1 7 5 f16869 4 17382 2946 = true := by decide +kernel
theorem part887 : scan (.fork 59 deck) 1 7 6 f887 3 1382 293 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16853
  · apply takeCell
    · decide +kernel
    · exact part16854
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16856
  · apply takeCell
    · decide +kernel
    · exact part16857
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
  · apply takeCell
    · decide +kernel
    · exact part16863
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16866
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16868
  · apply takeCell
    · decide +kernel
    · exact part16869
  · decide +kernel
  · decide +kernel

theorem part16879 : scan (.fork 59 deck) 1 7 5 f16879 4 8482 2947 = true := by decide +kernel
theorem part16880 : scan (.fork 59 deck) 1 7 5 f16880 4 9482 2948 = true := by decide +kernel
theorem part16881 : scan (.fork 59 deck) 1 7 5 f16881 4 10482 2949 = true := by decide +kernel
theorem part16882 : scan (.fork 59 deck) 1 7 5 f16882 4 11482 2950 = true := by decide +kernel
theorem part16884 : scan (.fork 59 deck) 1 7 5 f16884 4 13482 2952 = true := by decide +kernel
theorem part16885 : scan (.fork 59 deck) 1 7 5 f16885 4 14482 2953 = true := by decide +kernel
theorem part16886 : scan (.fork 59 deck) 1 7 5 f16886 4 15482 2954 = true := by decide +kernel
theorem part16887 : scan (.fork 59 deck) 1 7 5 f16887 4 16482 2955 = true := by decide +kernel
theorem part16888 : scan (.fork 59 deck) 1 7 5 f16888 4 17482 2956 = true := by decide +kernel
theorem part16889 : scan (.fork 59 deck) 1 7 5 f16889 4 18482 2957 = true := by decide +kernel
theorem part16890 : scan (.fork 59 deck) 1 7 5 f16890 4 19482 2958 = true := by decide +kernel
theorem part888 : scan (.fork 59 deck) 1 7 6 f888 3 1482 294 = true := by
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
    · exact part16879
  · apply takeCell
    · decide +kernel
    · exact part16880
  · apply takeCell
    · decide +kernel
    · exact part16881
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
  · apply takeCell
    · decide +kernel
    · exact part16889
  · apply takeCell
    · decide +kernel
    · exact part16890

theorem part16895 : scan (.fork 59 deck) 1 7 5 f16895 4 5582 2954 = true := by decide +kernel
theorem part16896 : scan (.fork 59 deck) 1 7 5 f16896 4 6582 2955 = true := by decide +kernel
theorem part16897 : scan (.fork 59 deck) 1 7 5 f16897 4 7582 2956 = true := by decide +kernel
theorem part16898 : scan (.fork 59 deck) 1 7 5 f16898 4 8582 2957 = true := by decide +kernel
theorem part16900 : scan (.fork 59 deck) 1 7 5 f16900 4 10582 2959 = true := by decide +kernel
theorem part16901 : scan (.fork 59 deck) 1 7 5 f16901 4 11582 2960 = true := by decide +kernel
theorem part16902 : scan (.fork 59 deck) 1 7 5 f16902 4 12582 2961 = true := by decide +kernel
theorem part16903 : scan (.fork 59 deck) 1 7 5 f16903 4 13582 2962 = true := by decide +kernel
theorem part16904 : scan (.fork 59 deck) 1 7 5 f16904 4 14582 2963 = true := by decide +kernel
theorem part889 : scan (.fork 59 deck) 1 7 6 f889 3 1582 295 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16895
  · apply takeCell
    · decide +kernel
    · exact part16896
  · apply takeCell
    · decide +kernel
    · exact part16897
  · apply takeCell
    · decide +kernel
    · exact part16898
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16900
  · apply takeCell
    · decide +kernel
    · exact part16901
  · apply takeCell
    · decide +kernel
    · exact part16902
  · apply takeCell
    · decide +kernel
    · exact part16903
  · apply takeCell
    · decide +kernel
    · exact part16904
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16919 : scan (.fork 59 deck) 1 7 5 f16919 4 10682 2969 = true := by decide +kernel
theorem part16920 : scan (.fork 59 deck) 1 7 5 f16920 4 11682 2970 = true := by decide +kernel
theorem part16922 : scan (.fork 59 deck) 1 7 5 f16922 4 13682 2972 = true := by decide +kernel
theorem part16923 : scan (.fork 59 deck) 1 7 5 f16923 4 14682 2973 = true := by decide +kernel
theorem part16924 : scan (.fork 59 deck) 1 7 5 f16924 4 15682 2974 = true := by decide +kernel
theorem part16926 : scan (.fork 59 deck) 1 7 5 f16926 4 17682 2976 = true := by decide +kernel
theorem part16928 : scan (.fork 59 deck) 1 7 5 f16928 4 19682 2978 = true := by decide +kernel
theorem part890 : scan (.fork 59 deck) 1 7 6 f890 3 1682 296 = true := by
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
    · exact part16919
  · apply takeCell
    · decide +kernel
    · exact part16920
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16922
  · apply takeCell
    · decide +kernel
    · exact part16923
  · apply takeCell
    · decide +kernel
    · exact part16924
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16926
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16928

theorem part16929 : scan (.fork 59 deck) 1 7 5 f16929 4 1782 2970 = true := by decide +kernel
theorem part16930 : scan (.fork 59 deck) 1 7 5 f16930 4 2782 2971 = true := by decide +kernel
theorem part16931 : scan (.fork 59 deck) 1 7 5 f16931 4 3782 2972 = true := by decide +kernel
theorem part16932 : scan (.fork 59 deck) 1 7 5 f16932 4 4782 2973 = true := by decide +kernel
theorem part16933 : scan (.fork 59 deck) 1 7 5 f16933 4 5782 2974 = true := by decide +kernel
theorem part16934 : scan (.fork 59 deck) 1 7 5 f16934 4 6782 2975 = true := by decide +kernel
theorem part16936 : scan (.fork 59 deck) 1 7 5 f16936 4 8782 2977 = true := by decide +kernel
theorem part16938 : scan (.fork 59 deck) 1 7 5 f16938 4 10782 2979 = true := by decide +kernel
theorem part891 : scan (.fork 59 deck) 1 7 6 f891 3 1782 297 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16929
  · apply takeCell
    · decide +kernel
    · exact part16930
  · apply takeCell
    · decide +kernel
    · exact part16931
  · apply takeCell
    · decide +kernel
    · exact part16932
  · apply takeCell
    · decide +kernel
    · exact part16933
  · apply takeCell
    · decide +kernel
    · exact part16934
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16936
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16938
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part16959 : scan (.fork 59 deck) 1 7 5 f16959 4 12882 2991 = true := by decide +kernel
theorem part16960 : scan (.fork 59 deck) 1 7 5 f16960 4 13882 2992 = true := by decide +kernel
theorem part16962 : scan (.fork 59 deck) 1 7 5 f16962 4 15882 2994 = true := by decide +kernel
theorem part16964 : scan (.fork 59 deck) 1 7 5 f16964 4 17882 2996 = true := by decide +kernel
theorem part16965 : scan (.fork 59 deck) 1 7 5 f16965 4 18882 2997 = true := by decide +kernel
theorem part16966 : scan (.fork 59 deck) 1 7 5 f16966 4 19882 2998 = true := by decide +kernel
theorem part892 : scan (.fork 59 deck) 1 7 6 f892 3 1882 298 = true := by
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
    · exact part16959
  · apply takeCell
    · decide +kernel
    · exact part16960
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16962
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16964
  · apply takeCell
    · decide +kernel
    · exact part16965
  · apply takeCell
    · decide +kernel
    · exact part16966

theorem part46 : scan (.fork 59 deck) 1 7 7 f46 2 82 28 = true := by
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

theorem part16976 : scan (.fork 59 deck) 1 7 5 f16976 4 9092 2909 = true := by decide +kernel
theorem part16981 : scan (.fork 59 deck) 1 7 5 f16981 4 14092 2914 = true := by decide +kernel
theorem part16982 : scan (.fork 59 deck) 1 7 5 f16982 4 15092 2915 = true := by decide +kernel
theorem part16984 : scan (.fork 59 deck) 1 7 5 f16984 4 17092 2917 = true := by decide +kernel
theorem part893 : scan (.fork 59 deck) 1 7 6 f893 3 92 290 = true := by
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
    · exact part16976
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16981
  · apply takeCell
    · decide +kernel
    · exact part16982
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16984
  · decide +kernel

theorem part16986 : scan (.fork 59 deck) 1 7 5 f16986 4 192 2910 = true := by decide +kernel
theorem part16987 : scan (.fork 59 deck) 1 7 5 f16987 4 1192 2911 = true := by decide +kernel
theorem part16988 : scan (.fork 59 deck) 1 7 5 f16988 4 2192 2912 = true := by decide +kernel
theorem part16989 : scan (.fork 59 deck) 1 7 5 f16989 4 3192 2913 = true := by decide +kernel
theorem part16990 : scan (.fork 59 deck) 1 7 5 f16990 4 4192 2914 = true := by decide +kernel
theorem part16991 : scan (.fork 59 deck) 1 7 5 f16991 4 5192 2915 = true := by decide +kernel
theorem part16992 : scan (.fork 59 deck) 1 7 5 f16992 4 6192 2916 = true := by decide +kernel
theorem part16994 : scan (.fork 59 deck) 1 7 5 f16994 4 8192 2918 = true := by decide +kernel
theorem part16996 : scan (.fork 59 deck) 1 7 5 f16996 4 10192 2920 = true := by decide +kernel
theorem part16998 : scan (.fork 59 deck) 1 7 5 f16998 4 12192 2922 = true := by decide +kernel
theorem part894 : scan (.fork 59 deck) 1 7 6 f894 3 192 291 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part16986
  · apply takeCell
    · decide +kernel
    · exact part16987
  · apply takeCell
    · decide +kernel
    · exact part16988
  · apply takeCell
    · decide +kernel
    · exact part16989
  · apply takeCell
    · decide +kernel
    · exact part16990
  · apply takeCell
    · decide +kernel
    · exact part16991
  · apply takeCell
    · decide +kernel
    · exact part16992
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16994
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16996
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part16998
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part895 : scan (.fork 59 deck) 1 7 6 f895 3 292 292 = true := by decide +kernel
theorem part17025 : scan (.fork 59 deck) 1 7 5 f17025 4 1392 2931 = true := by decide +kernel
theorem part17026 : scan (.fork 59 deck) 1 7 5 f17026 4 2392 2932 = true := by decide +kernel
theorem part17027 : scan (.fork 59 deck) 1 7 5 f17027 4 3392 2933 = true := by decide +kernel
theorem part17028 : scan (.fork 59 deck) 1 7 5 f17028 4 4392 2934 = true := by decide +kernel
theorem part17029 : scan (.fork 59 deck) 1 7 5 f17029 4 5392 2935 = true := by decide +kernel
theorem part17030 : scan (.fork 59 deck) 1 7 5 f17030 4 6392 2936 = true := by decide +kernel
theorem part17032 : scan (.fork 59 deck) 1 7 5 f17032 4 8392 2938 = true := by decide +kernel
theorem part17033 : scan (.fork 59 deck) 1 7 5 f17033 4 9392 2939 = true := by decide +kernel
theorem part17035 : scan (.fork 59 deck) 1 7 5 f17035 4 11392 2941 = true := by decide +kernel
theorem part17036 : scan (.fork 59 deck) 1 7 5 f17036 4 12392 2942 = true := by decide +kernel
theorem part17038 : scan (.fork 59 deck) 1 7 5 f17038 4 14392 2944 = true := by decide +kernel
theorem part17040 : scan (.fork 59 deck) 1 7 5 f17040 4 16392 2946 = true := by decide +kernel
theorem part17041 : scan (.fork 59 deck) 1 7 5 f17041 4 17392 2947 = true := by decide +kernel
theorem part896 : scan (.fork 59 deck) 1 7 6 f896 3 392 293 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17025
  · apply takeCell
    · decide +kernel
    · exact part17026
  · apply takeCell
    · decide +kernel
    · exact part17027
  · apply takeCell
    · decide +kernel
    · exact part17028
  · apply takeCell
    · decide +kernel
    · exact part17029
  · apply takeCell
    · decide +kernel
    · exact part17030
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17032
  · apply takeCell
    · decide +kernel
    · exact part17033
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17035
  · apply takeCell
    · decide +kernel
    · exact part17036
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17038
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17040
  · apply takeCell
    · decide +kernel
    · exact part17041
  · decide +kernel

theorem part897 : scan (.fork 59 deck) 1 7 6 f897 3 492 294 = true := by decide +kernel
theorem part17065 : scan (.fork 59 deck) 1 7 5 f17065 4 3592 2953 = true := by decide +kernel
theorem part17066 : scan (.fork 59 deck) 1 7 5 f17066 4 4592 2954 = true := by decide +kernel
theorem part17068 : scan (.fork 59 deck) 1 7 5 f17068 4 6592 2956 = true := by decide +kernel
theorem part17069 : scan (.fork 59 deck) 1 7 5 f17069 4 7592 2957 = true := by decide +kernel
theorem part17070 : scan (.fork 59 deck) 1 7 5 f17070 4 8592 2958 = true := by decide +kernel
theorem part17071 : scan (.fork 59 deck) 1 7 5 f17071 4 9592 2959 = true := by decide +kernel
theorem part17072 : scan (.fork 59 deck) 1 7 5 f17072 4 10592 2960 = true := by decide +kernel
theorem part17073 : scan (.fork 59 deck) 1 7 5 f17073 4 11592 2961 = true := by decide +kernel
theorem part17074 : scan (.fork 59 deck) 1 7 5 f17074 4 12592 2962 = true := by decide +kernel
theorem part17075 : scan (.fork 59 deck) 1 7 5 f17075 4 13592 2963 = true := by decide +kernel
theorem part17076 : scan (.fork 59 deck) 1 7 5 f17076 4 14592 2964 = true := by decide +kernel
theorem part17078 : scan (.fork 59 deck) 1 7 5 f17078 4 16592 2966 = true := by decide +kernel
theorem part17080 : scan (.fork 59 deck) 1 7 5 f17080 4 18592 2968 = true := by decide +kernel
theorem part898 : scan (.fork 59 deck) 1 7 6 f898 3 592 295 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17065
  · apply takeCell
    · decide +kernel
    · exact part17066
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17068
  · apply takeCell
    · decide +kernel
    · exact part17069
  · apply takeCell
    · decide +kernel
    · exact part17070
  · apply takeCell
    · decide +kernel
    · exact part17071
  · apply takeCell
    · decide +kernel
    · exact part17072
  · apply takeCell
    · decide +kernel
    · exact part17073
  · apply takeCell
    · decide +kernel
    · exact part17074
  · apply takeCell
    · decide +kernel
    · exact part17075
  · apply takeCell
    · decide +kernel
    · exact part17076
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17078
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17080

theorem part324559 : scan (.fork 59 deck) 1 7 4 f324559 5 11692 29611 = true := by decide +kernel
theorem part324560 : scan (.fork 59 deck) 1 7 4 f324560 5 21692 29612 = true := by decide +kernel
theorem part324562 : scan (.fork 59 deck) 1 7 4 f324562 5 41692 29614 = true := by decide +kernel
theorem part324564 : scan (.fork 59 deck) 1 7 4 f324564 5 61692 29616 = true := by decide +kernel
theorem part17082 : scan (.fork 59 deck) 1 7 5 f17082 4 1692 2961 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part324559
  · apply takeCell
    · decide +kernel
    · exact part324560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part324562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part324564
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17083 : scan (.fork 59 deck) 1 7 5 f17083 4 2692 2962 = true := by decide +kernel
theorem part17084 : scan (.fork 59 deck) 1 7 5 f17084 4 3692 2963 = true := by decide +kernel
theorem part17085 : scan (.fork 59 deck) 1 7 5 f17085 4 4692 2964 = true := by decide +kernel
theorem part17086 : scan (.fork 59 deck) 1 7 5 f17086 4 5692 2965 = true := by decide +kernel
theorem part17088 : scan (.fork 59 deck) 1 7 5 f17088 4 7692 2967 = true := by decide +kernel
theorem part17090 : scan (.fork 59 deck) 1 7 5 f17090 4 9692 2969 = true := by decide +kernel
theorem part17091 : scan (.fork 59 deck) 1 7 5 f17091 4 10692 2970 = true := by decide +kernel
theorem part17093 : scan (.fork 59 deck) 1 7 5 f17093 4 12692 2972 = true := by decide +kernel
theorem part17094 : scan (.fork 59 deck) 1 7 5 f17094 4 13692 2973 = true := by decide +kernel
theorem part17095 : scan (.fork 59 deck) 1 7 5 f17095 4 14692 2974 = true := by decide +kernel
theorem part17097 : scan (.fork 59 deck) 1 7 5 f17097 4 16692 2976 = true := by decide +kernel
theorem part17099 : scan (.fork 59 deck) 1 7 5 f17099 4 18692 2978 = true := by decide +kernel
theorem part899 : scan (.fork 59 deck) 1 7 6 f899 3 692 296 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17082
  · apply takeCell
    · decide +kernel
    · exact part17083
  · apply takeCell
    · decide +kernel
    · exact part17084
  · apply takeCell
    · decide +kernel
    · exact part17085
  · apply takeCell
    · decide +kernel
    · exact part17086
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17088
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17090
  · apply takeCell
    · decide +kernel
    · exact part17091
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17093
  · apply takeCell
    · decide +kernel
    · exact part17094
  · apply takeCell
    · decide +kernel
    · exact part17095
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17097
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17099

theorem part17121 : scan (.fork 59 deck) 1 7 5 f17121 4 2892 2982 = true := by decide +kernel
theorem part17122 : scan (.fork 59 deck) 1 7 5 f17122 4 3892 2983 = true := by decide +kernel
theorem part17123 : scan (.fork 59 deck) 1 7 5 f17123 4 4892 2984 = true := by decide +kernel
theorem part17124 : scan (.fork 59 deck) 1 7 5 f17124 4 5892 2985 = true := by decide +kernel
theorem part17125 : scan (.fork 59 deck) 1 7 5 f17125 4 6892 2986 = true := by decide +kernel
theorem part901 : scan (.fork 59 deck) 1 7 6 f901 3 892 298 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17121
  · apply takeCell
    · decide +kernel
    · exact part17122
  · apply takeCell
    · decide +kernel
    · exact part17123
  · apply takeCell
    · decide +kernel
    · exact part17124
  · apply takeCell
    · decide +kernel
    · exact part17125
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17139 : scan (.fork 59 deck) 1 7 5 f17139 4 1992 2991 = true := by decide +kernel
theorem part17140 : scan (.fork 59 deck) 1 7 5 f17140 4 2992 2992 = true := by decide +kernel
theorem part17141 : scan (.fork 59 deck) 1 7 5 f17141 4 3992 2993 = true := by decide +kernel
theorem part17146 : scan (.fork 59 deck) 1 7 5 f17146 4 8992 2998 = true := by decide +kernel
theorem part17147 : scan (.fork 59 deck) 1 7 5 f17147 4 9992 2999 = true := by decide +kernel
theorem part17148 : scan (.fork 59 deck) 1 7 5 f17148 4 10992 3000 = true := by decide +kernel
theorem part17149 : scan (.fork 59 deck) 1 7 5 f17149 4 11992 3001 = true := by decide +kernel
theorem part17150 : scan (.fork 59 deck) 1 7 5 f17150 4 12992 3002 = true := by decide +kernel
theorem part902 : scan (.fork 59 deck) 1 7 6 f902 3 992 299 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17139
  · apply takeCell
    · decide +kernel
    · exact part17140
  · apply takeCell
    · decide +kernel
    · exact part17141
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17146
  · apply takeCell
    · decide +kernel
    · exact part17147
  · apply takeCell
    · decide +kernel
    · exact part17148
  · apply takeCell
    · decide +kernel
    · exact part17149
  · apply takeCell
    · decide +kernel
    · exact part17150
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part904 : scan (.fork 59 deck) 1 7 6 f904 3 1192 301 = true := by decide +kernel
theorem part906 : scan (.fork 59 deck) 1 7 6 f906 3 1392 303 = true := by decide +kernel
theorem part17239 : scan (.fork 59 deck) 1 7 5 f17239 4 7492 3046 = true := by decide +kernel
theorem part17240 : scan (.fork 59 deck) 1 7 5 f17240 4 8492 3047 = true := by decide +kernel
theorem part17241 : scan (.fork 59 deck) 1 7 5 f17241 4 9492 3048 = true := by decide +kernel
theorem part17242 : scan (.fork 59 deck) 1 7 5 f17242 4 10492 3049 = true := by decide +kernel
theorem part17244 : scan (.fork 59 deck) 1 7 5 f17244 4 12492 3051 = true := by decide +kernel
theorem part17246 : scan (.fork 59 deck) 1 7 5 f17246 4 14492 3053 = true := by decide +kernel
theorem part17247 : scan (.fork 59 deck) 1 7 5 f17247 4 15492 3054 = true := by decide +kernel
theorem part17248 : scan (.fork 59 deck) 1 7 5 f17248 4 16492 3055 = true := by decide +kernel
theorem part17249 : scan (.fork 59 deck) 1 7 5 f17249 4 17492 3056 = true := by decide +kernel
theorem part17250 : scan (.fork 59 deck) 1 7 5 f17250 4 18492 3057 = true := by decide +kernel
theorem part907 : scan (.fork 59 deck) 1 7 6 f907 3 1492 304 = true := by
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
    · exact part17239
  · apply takeCell
    · decide +kernel
    · exact part17240
  · apply takeCell
    · decide +kernel
    · exact part17241
  · apply takeCell
    · decide +kernel
    · exact part17242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17244
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17246
  · apply takeCell
    · decide +kernel
    · exact part17247
  · apply takeCell
    · decide +kernel
    · exact part17248
  · apply takeCell
    · decide +kernel
    · exact part17249
  · apply takeCell
    · decide +kernel
    · exact part17250
  · decide +kernel

theorem part17263 : scan (.fork 59 deck) 1 7 5 f17263 4 12592 3061 = true := by decide +kernel
theorem part17264 : scan (.fork 59 deck) 1 7 5 f17264 4 13592 3062 = true := by decide +kernel
theorem part17265 : scan (.fork 59 deck) 1 7 5 f17265 4 14592 3063 = true := by decide +kernel
theorem part17266 : scan (.fork 59 deck) 1 7 5 f17266 4 15592 3064 = true := by decide +kernel
theorem part17267 : scan (.fork 59 deck) 1 7 5 f17267 4 16592 3065 = true := by decide +kernel
theorem part908 : scan (.fork 59 deck) 1 7 6 f908 3 1592 305 = true := by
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
    · exact part17263
  · apply takeCell
    · decide +kernel
    · exact part17264
  · apply takeCell
    · decide +kernel
    · exact part17265
  · apply takeCell
    · decide +kernel
    · exact part17266
  · apply takeCell
    · decide +kernel
    · exact part17267
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part909 : scan (.fork 59 deck) 1 7 6 f909 3 1692 306 = true := by decide +kernel
theorem part910 : scan (.fork 59 deck) 1 7 6 f910 3 1792 307 = true := by decide +kernel
theorem part47 : scan (.fork 59 deck) 1 7 7 f47 2 92 29 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part897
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
  · apply takeCell
    · decide +kernel
    · exact part904
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part906
  · apply takeCell
    · decide +kernel
    · exact part907
  · apply takeCell
    · decide +kernel
    · exact part908
  · apply takeCell
    · decide +kernel
    · exact part909
  · apply takeCell
    · decide +kernel
    · exact part910
  · decide +kernel

theorem part919 : scan (.fork 59 deck) 1 7 6 f919 3 802 307 = true := by decide +kernel
theorem part17484 : scan (.fork 59 deck) 1 7 5 f17484 4 4902 3084 = true := by decide +kernel
theorem part17486 : scan (.fork 59 deck) 1 7 5 f17486 4 6902 3086 = true := by decide +kernel
theorem part17487 : scan (.fork 59 deck) 1 7 5 f17487 4 7902 3087 = true := by decide +kernel
theorem part17488 : scan (.fork 59 deck) 1 7 5 f17488 4 8902 3088 = true := by decide +kernel
theorem part17489 : scan (.fork 59 deck) 1 7 5 f17489 4 9902 3089 = true := by decide +kernel
theorem part17490 : scan (.fork 59 deck) 1 7 5 f17490 4 10902 3090 = true := by decide +kernel
theorem part17491 : scan (.fork 59 deck) 1 7 5 f17491 4 11902 3091 = true := by decide +kernel
theorem part17492 : scan (.fork 59 deck) 1 7 5 f17492 4 12902 3092 = true := by decide +kernel
theorem part17494 : scan (.fork 59 deck) 1 7 5 f17494 4 14902 3094 = true := by decide +kernel
theorem part920 : scan (.fork 59 deck) 1 7 6 f920 3 902 308 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17484
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17486
  · apply takeCell
    · decide +kernel
    · exact part17487
  · apply takeCell
    · decide +kernel
    · exact part17488
  · apply takeCell
    · decide +kernel
    · exact part17489
  · apply takeCell
    · decide +kernel
    · exact part17490
  · apply takeCell
    · decide +kernel
    · exact part17491
  · apply takeCell
    · decide +kernel
    · exact part17492
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17494
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part921 : scan (.fork 59 deck) 1 7 6 f921 3 1002 309 = true := by decide +kernel
theorem part17519 : scan (.fork 59 deck) 1 7 5 f17519 4 2102 3101 = true := by decide +kernel
theorem part17520 : scan (.fork 59 deck) 1 7 5 f17520 4 3102 3102 = true := by decide +kernel
theorem part17522 : scan (.fork 59 deck) 1 7 5 f17522 4 5102 3104 = true := by decide +kernel
theorem part17524 : scan (.fork 59 deck) 1 7 5 f17524 4 7102 3106 = true := by decide +kernel
theorem part17526 : scan (.fork 59 deck) 1 7 5 f17526 4 9102 3108 = true := by decide +kernel
theorem part333042 : scan (.fork 59 deck) 1 7 4 f333042 5 111102 31110 = true := by decide +kernel
theorem part333044 : scan (.fork 59 deck) 1 7 4 f333044 5 131102 31112 = true := by decide +kernel
theorem part333046 : scan (.fork 59 deck) 1 7 4 f333046 5 151102 31114 = true := by decide +kernel
theorem part333047 : scan (.fork 59 deck) 1 7 4 f333047 5 161102 31115 = true := by decide +kernel
theorem part17528 : scan (.fork 59 deck) 1 7 5 f17528 4 11102 3110 = true := by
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
    · exact part333042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part333044
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part333046
  · apply takeCell
    · decide +kernel
    · exact part333047
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17529 : scan (.fork 59 deck) 1 7 5 f17529 4 12102 3111 = true := by decide +kernel
theorem part333080 : scan (.fork 59 deck) 1 7 4 f333080 5 113102 31130 = true := by decide +kernel
theorem part333082 : scan (.fork 59 deck) 1 7 4 f333082 5 133102 31132 = true := by decide +kernel
theorem part333084 : scan (.fork 59 deck) 1 7 4 f333084 5 153102 31134 = true := by decide +kernel
theorem part17530 : scan (.fork 59 deck) 1 7 5 f17530 4 13102 3112 = true := by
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
    · exact part333080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part333082
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part333084
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17531 : scan (.fork 59 deck) 1 7 5 f17531 4 14102 3113 = true := by decide +kernel
theorem part333120 : scan (.fork 59 deck) 1 7 4 f333120 5 135102 31152 = true := by decide +kernel
theorem part333124 : scan (.fork 59 deck) 1 7 4 f333124 5 175102 31156 = true := by decide +kernel
theorem part17532 : scan (.fork 59 deck) 1 7 5 f17532 4 15102 3114 = true := by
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
    · exact part333120
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part333124
  · decide +kernel
  · decide +kernel

theorem part17533 : scan (.fork 59 deck) 1 7 5 f17533 4 16102 3115 = true := by decide +kernel
theorem part17534 : scan (.fork 59 deck) 1 7 5 f17534 4 17102 3116 = true := by decide +kernel
theorem part17535 : scan (.fork 59 deck) 1 7 5 f17535 4 18102 3117 = true := by decide +kernel
theorem part922 : scan (.fork 59 deck) 1 7 6 f922 3 1102 310 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17519
  · apply takeCell
    · decide +kernel
    · exact part17520
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17524
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17528
  · apply takeCell
    · decide +kernel
    · exact part17529
  · apply takeCell
    · decide +kernel
    · exact part17530
  · apply takeCell
    · decide +kernel
    · exact part17531
  · apply takeCell
    · decide +kernel
    · exact part17532
  · apply takeCell
    · decide +kernel
    · exact part17533
  · apply takeCell
    · decide +kernel
    · exact part17534
  · apply takeCell
    · decide +kernel
    · exact part17535
  · decide +kernel

theorem part923 : scan (.fork 59 deck) 1 7 6 f923 3 1202 311 = true := by decide +kernel
theorem part17559 : scan (.fork 59 deck) 1 7 5 f17559 4 4302 3123 = true := by decide +kernel
theorem part17560 : scan (.fork 59 deck) 1 7 5 f17560 4 5302 3124 = true := by decide +kernel
theorem part17561 : scan (.fork 59 deck) 1 7 5 f17561 4 6302 3125 = true := by decide +kernel
theorem part17562 : scan (.fork 59 deck) 1 7 5 f17562 4 7302 3126 = true := by decide +kernel
theorem part17564 : scan (.fork 59 deck) 1 7 5 f17564 4 9302 3128 = true := by decide +kernel
theorem part17565 : scan (.fork 59 deck) 1 7 5 f17565 4 10302 3129 = true := by decide +kernel
theorem part333763 : scan (.fork 59 deck) 1 7 4 f333763 5 101302 31309 = true := by decide +kernel
theorem part333764 : scan (.fork 59 deck) 1 7 4 f333764 5 111302 31310 = true := by decide +kernel
theorem part333765 : scan (.fork 59 deck) 1 7 4 f333765 5 121302 31311 = true := by decide +kernel
theorem part333766 : scan (.fork 59 deck) 1 7 4 f333766 5 131302 31312 = true := by decide +kernel
theorem part333767 : scan (.fork 59 deck) 1 7 4 f333767 5 141302 31313 = true := by decide +kernel
theorem part17566 : scan (.fork 59 deck) 1 7 5 f17566 4 11302 3130 = true := by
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
    · exact part333763
  · apply takeCell
    · decide +kernel
    · exact part333764
  · apply takeCell
    · decide +kernel
    · exact part333765
  · apply takeCell
    · decide +kernel
    · exact part333766
  · apply takeCell
    · decide +kernel
    · exact part333767
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17567 : scan (.fork 59 deck) 1 7 5 f17567 4 12302 3131 = true := by decide +kernel
theorem part17568 : scan (.fork 59 deck) 1 7 5 f17568 4 13302 3132 = true := by decide +kernel
theorem part17569 : scan (.fork 59 deck) 1 7 5 f17569 4 14302 3133 = true := by decide +kernel
theorem part17570 : scan (.fork 59 deck) 1 7 5 f17570 4 15302 3134 = true := by decide +kernel
theorem part17571 : scan (.fork 59 deck) 1 7 5 f17571 4 16302 3135 = true := by decide +kernel
theorem part17572 : scan (.fork 59 deck) 1 7 5 f17572 4 17302 3136 = true := by decide +kernel
theorem part17573 : scan (.fork 59 deck) 1 7 5 f17573 4 18302 3137 = true := by decide +kernel
theorem part17574 : scan (.fork 59 deck) 1 7 5 f17574 4 19302 3138 = true := by decide +kernel
theorem part924 : scan (.fork 59 deck) 1 7 6 f924 3 1302 312 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17559
  · apply takeCell
    · decide +kernel
    · exact part17560
  · apply takeCell
    · decide +kernel
    · exact part17561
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
  · apply takeCell
    · decide +kernel
    · exact part17569
  · apply takeCell
    · decide +kernel
    · exact part17570
  · apply takeCell
    · decide +kernel
    · exact part17571
  · apply takeCell
    · decide +kernel
    · exact part17572
  · apply takeCell
    · decide +kernel
    · exact part17573
  · apply takeCell
    · decide +kernel
    · exact part17574

theorem part17575 : scan (.fork 59 deck) 1 7 5 f17575 4 1402 3130 = true := by decide +kernel
theorem part17576 : scan (.fork 59 deck) 1 7 5 f17576 4 2402 3131 = true := by decide +kernel
theorem part17578 : scan (.fork 59 deck) 1 7 5 f17578 4 4402 3133 = true := by decide +kernel
theorem part17579 : scan (.fork 59 deck) 1 7 5 f17579 4 5402 3134 = true := by decide +kernel
theorem part17582 : scan (.fork 59 deck) 1 7 5 f17582 4 8402 3137 = true := by decide +kernel
theorem part17584 : scan (.fork 59 deck) 1 7 5 f17584 4 10402 3139 = true := by decide +kernel
theorem part17585 : scan (.fork 59 deck) 1 7 5 f17585 4 11402 3140 = true := by decide +kernel
theorem part17586 : scan (.fork 59 deck) 1 7 5 f17586 4 12402 3141 = true := by decide +kernel
theorem part17587 : scan (.fork 59 deck) 1 7 5 f17587 4 13402 3142 = true := by decide +kernel
theorem part17588 : scan (.fork 59 deck) 1 7 5 f17588 4 14402 3143 = true := by decide +kernel
theorem part925 : scan (.fork 59 deck) 1 7 6 f925 3 1402 313 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part17575
  · apply takeCell
    · decide +kernel
    · exact part17576
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17578
  · apply takeCell
    · decide +kernel
    · exact part17579
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17582
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17584
  · apply takeCell
    · decide +kernel
    · exact part17585
  · apply takeCell
    · decide +kernel
    · exact part17586
  · apply takeCell
    · decide +kernel
    · exact part17587
  · apply takeCell
    · decide +kernel
    · exact part17588
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17599 : scan (.fork 59 deck) 1 7 5 f17599 4 6502 3145 = true := by decide +kernel
theorem part17600 : scan (.fork 59 deck) 1 7 5 f17600 4 7502 3146 = true := by decide +kernel
theorem part17601 : scan (.fork 59 deck) 1 7 5 f17601 4 8502 3147 = true := by decide +kernel
theorem part17602 : scan (.fork 59 deck) 1 7 5 f17602 4 9502 3148 = true := by decide +kernel
theorem part17603 : scan (.fork 59 deck) 1 7 5 f17603 4 10502 3149 = true := by decide +kernel
theorem part334480 : scan (.fork 59 deck) 1 7 4 f334480 5 51502 31504 = true := by decide +kernel
theorem part334481 : scan (.fork 59 deck) 1 7 4 f334481 5 61502 31505 = true := by decide +kernel
theorem part334482 : scan (.fork 59 deck) 1 7 4 f334482 5 71502 31506 = true := by decide +kernel
theorem part334484 : scan (.fork 59 deck) 1 7 4 f334484 5 91502 31508 = true := by decide +kernel
theorem part334486 : scan (.fork 59 deck) 1 7 4 f334486 5 111502 31510 = true := by decide +kernel
theorem part334488 : scan (.fork 59 deck) 1 7 4 f334488 5 131502 31512 = true := by decide +kernel
theorem part334490 : scan (.fork 59 deck) 1 7 4 f334490 5 151502 31514 = true := by decide +kernel
theorem part17604 : scan (.fork 59 deck) 1 7 5 f17604 4 11502 3150 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334480
  · apply takeCell
    · decide +kernel
    · exact part334481
  · apply takeCell
    · decide +kernel
    · exact part334482
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334484
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334486
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334488
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334490
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17605 : scan (.fork 59 deck) 1 7 5 f17605 4 12502 3151 = true := by decide +kernel
theorem part334520 : scan (.fork 59 deck) 1 7 4 f334520 5 73502 31526 = true := by decide +kernel
theorem part334521 : scan (.fork 59 deck) 1 7 4 f334521 5 83502 31527 = true := by decide +kernel
theorem part334522 : scan (.fork 59 deck) 1 7 4 f334522 5 93502 31528 = true := by decide +kernel
theorem part334524 : scan (.fork 59 deck) 1 7 4 f334524 5 113502 31530 = true := by decide +kernel
theorem part334526 : scan (.fork 59 deck) 1 7 4 f334526 5 133502 31532 = true := by decide +kernel
theorem part334528 : scan (.fork 59 deck) 1 7 4 f334528 5 153502 31534 = true := by decide +kernel
theorem part334529 : scan (.fork 59 deck) 1 7 4 f334529 5 163502 31535 = true := by decide +kernel
theorem part334531 : scan (.fork 59 deck) 1 7 4 f334531 5 183502 31537 = true := by decide +kernel
theorem part17606 : scan (.fork 59 deck) 1 7 5 f17606 4 13502 3152 = true := by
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
    · exact part334520
  · apply takeCell
    · decide +kernel
    · exact part334521
  · apply takeCell
    · decide +kernel
    · exact part334522
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334524
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334528
  · apply takeCell
    · decide +kernel
    · exact part334529
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part334531
  · decide +kernel

theorem part17607 : scan (.fork 59 deck) 1 7 5 f17607 4 14502 3153 = true := by decide +kernel
theorem part17608 : scan (.fork 59 deck) 1 7 5 f17608 4 15502 3154 = true := by decide +kernel
theorem part17609 : scan (.fork 59 deck) 1 7 5 f17609 4 16502 3155 = true := by decide +kernel
theorem part17610 : scan (.fork 59 deck) 1 7 5 f17610 4 17502 3156 = true := by decide +kernel
theorem part17611 : scan (.fork 59 deck) 1 7 5 f17611 4 18502 3157 = true := by decide +kernel
theorem part17612 : scan (.fork 59 deck) 1 7 5 f17612 4 19502 3158 = true := by decide +kernel
theorem part926 : scan (.fork 59 deck) 1 7 6 f926 3 1502 314 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17599
  · apply takeCell
    · decide +kernel
    · exact part17600
  · apply takeCell
    · decide +kernel
    · exact part17601
  · apply takeCell
    · decide +kernel
    · exact part17602
  · apply takeCell
    · decide +kernel
    · exact part17603
  · apply takeCell
    · decide +kernel
    · exact part17604
  · apply takeCell
    · decide +kernel
    · exact part17605
  · apply takeCell
    · decide +kernel
    · exact part17606
  · apply takeCell
    · decide +kernel
    · exact part17607
  · apply takeCell
    · decide +kernel
    · exact part17608
  · apply takeCell
    · decide +kernel
    · exact part17609
  · apply takeCell
    · decide +kernel
    · exact part17610
  · apply takeCell
    · decide +kernel
    · exact part17611
  · apply takeCell
    · decide +kernel
    · exact part17612

theorem part17614 : scan (.fork 59 deck) 1 7 5 f17614 4 2602 3151 = true := by decide +kernel
theorem part17615 : scan (.fork 59 deck) 1 7 5 f17615 4 3602 3152 = true := by decide +kernel
theorem part17616 : scan (.fork 59 deck) 1 7 5 f17616 4 4602 3153 = true := by decide +kernel
theorem part17617 : scan (.fork 59 deck) 1 7 5 f17617 4 5602 3154 = true := by decide +kernel
theorem part17618 : scan (.fork 59 deck) 1 7 5 f17618 4 6602 3155 = true := by decide +kernel
theorem part17621 : scan (.fork 59 deck) 1 7 5 f17621 4 9602 3158 = true := by decide +kernel
theorem part17622 : scan (.fork 59 deck) 1 7 5 f17622 4 10602 3159 = true := by decide +kernel
theorem part17627 : scan (.fork 59 deck) 1 7 5 f17627 4 15602 3164 = true := by decide +kernel
theorem part17629 : scan (.fork 59 deck) 1 7 5 f17629 4 17602 3166 = true := by decide +kernel
theorem part927 : scan (.fork 59 deck) 1 7 6 f927 3 1602 315 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17614
  · apply takeCell
    · decide +kernel
    · exact part17615
  · apply takeCell
    · decide +kernel
    · exact part17616
  · apply takeCell
    · decide +kernel
    · exact part17617
  · apply takeCell
    · decide +kernel
    · exact part17618
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17621
  · apply takeCell
    · decide +kernel
    · exact part17622
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17627
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17629
  · decide +kernel
  · decide +kernel

theorem part17639 : scan (.fork 59 deck) 1 7 5 f17639 4 8702 3167 = true := by decide +kernel
theorem part17640 : scan (.fork 59 deck) 1 7 5 f17640 4 9702 3168 = true := by decide +kernel
theorem part17641 : scan (.fork 59 deck) 1 7 5 f17641 4 10702 3169 = true := by decide +kernel
theorem part17642 : scan (.fork 59 deck) 1 7 5 f17642 4 11702 3170 = true := by decide +kernel
theorem part17644 : scan (.fork 59 deck) 1 7 5 f17644 4 13702 3172 = true := by decide +kernel
theorem part17646 : scan (.fork 59 deck) 1 7 5 f17646 4 15702 3174 = true := by decide +kernel
theorem part17647 : scan (.fork 59 deck) 1 7 5 f17647 4 16702 3175 = true := by decide +kernel
theorem part17648 : scan (.fork 59 deck) 1 7 5 f17648 4 17702 3176 = true := by decide +kernel
theorem part17649 : scan (.fork 59 deck) 1 7 5 f17649 4 18702 3177 = true := by decide +kernel
theorem part17650 : scan (.fork 59 deck) 1 7 5 f17650 4 19702 3178 = true := by decide +kernel
theorem part928 : scan (.fork 59 deck) 1 7 6 f928 3 1702 316 = true := by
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
    · exact part17639
  · apply takeCell
    · decide +kernel
    · exact part17640
  · apply takeCell
    · decide +kernel
    · exact part17641
  · apply takeCell
    · decide +kernel
    · exact part17642
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17644
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17646
  · apply takeCell
    · decide +kernel
    · exact part17647
  · apply takeCell
    · decide +kernel
    · exact part17648
  · apply takeCell
    · decide +kernel
    · exact part17649
  · apply takeCell
    · decide +kernel
    · exact part17650

theorem part17651 : scan (.fork 59 deck) 1 7 5 f17651 4 1802 3170 = true := by decide +kernel
theorem part17652 : scan (.fork 59 deck) 1 7 5 f17652 4 2802 3171 = true := by decide +kernel
theorem part17653 : scan (.fork 59 deck) 1 7 5 f17653 4 3802 3172 = true := by decide +kernel
theorem part17654 : scan (.fork 59 deck) 1 7 5 f17654 4 4802 3173 = true := by decide +kernel
theorem part17656 : scan (.fork 59 deck) 1 7 5 f17656 4 6802 3175 = true := by decide +kernel
theorem part17657 : scan (.fork 59 deck) 1 7 5 f17657 4 7802 3176 = true := by decide +kernel
theorem part17658 : scan (.fork 59 deck) 1 7 5 f17658 4 8802 3177 = true := by decide +kernel
theorem part17659 : scan (.fork 59 deck) 1 7 5 f17659 4 9802 3178 = true := by decide +kernel
theorem part17660 : scan (.fork 59 deck) 1 7 5 f17660 4 10802 3179 = true := by decide +kernel
theorem part17663 : scan (.fork 59 deck) 1 7 5 f17663 4 13802 3182 = true := by decide +kernel
theorem part17666 : scan (.fork 59 deck) 1 7 5 f17666 4 16802 3185 = true := by decide +kernel
theorem part17668 : scan (.fork 59 deck) 1 7 5 f17668 4 18802 3187 = true := by decide +kernel
theorem part17669 : scan (.fork 59 deck) 1 7 5 f17669 4 19802 3188 = true := by decide +kernel
theorem part929 : scan (.fork 59 deck) 1 7 6 f929 3 1802 317 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part17651
  · apply takeCell
    · decide +kernel
    · exact part17652
  · apply takeCell
    · decide +kernel
    · exact part17653
  · apply takeCell
    · decide +kernel
    · exact part17654
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17656
  · apply takeCell
    · decide +kernel
    · exact part17657
  · apply takeCell
    · decide +kernel
    · exact part17658
  · apply takeCell
    · decide +kernel
    · exact part17659
  · apply takeCell
    · decide +kernel
    · exact part17660
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17663
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17666
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17668
  · apply takeCell
    · decide +kernel
    · exact part17669

theorem part17670 : scan (.fork 59 deck) 1 7 5 f17670 4 1902 3180 = true := by decide +kernel
theorem part17671 : scan (.fork 59 deck) 1 7 5 f17671 4 2902 3181 = true := by decide +kernel
theorem part17672 : scan (.fork 59 deck) 1 7 5 f17672 4 3902 3182 = true := by decide +kernel
theorem part17676 : scan (.fork 59 deck) 1 7 5 f17676 4 7902 3186 = true := by decide +kernel
theorem part17677 : scan (.fork 59 deck) 1 7 5 f17677 4 8902 3187 = true := by decide +kernel
theorem part17678 : scan (.fork 59 deck) 1 7 5 f17678 4 9902 3188 = true := by decide +kernel
theorem part17679 : scan (.fork 59 deck) 1 7 5 f17679 4 10902 3189 = true := by decide +kernel
theorem part17680 : scan (.fork 59 deck) 1 7 5 f17680 4 11902 3190 = true := by decide +kernel
theorem part17681 : scan (.fork 59 deck) 1 7 5 f17681 4 12902 3191 = true := by decide +kernel
theorem part17682 : scan (.fork 59 deck) 1 7 5 f17682 4 13902 3192 = true := by decide +kernel
theorem part17684 : scan (.fork 59 deck) 1 7 5 f17684 4 15902 3194 = true := by decide +kernel
theorem part17686 : scan (.fork 59 deck) 1 7 5 f17686 4 17902 3196 = true := by decide +kernel
theorem part17687 : scan (.fork 59 deck) 1 7 5 f17687 4 18902 3197 = true := by decide +kernel
theorem part17688 : scan (.fork 59 deck) 1 7 5 f17688 4 19902 3198 = true := by decide +kernel
theorem part930 : scan (.fork 59 deck) 1 7 6 f930 3 1902 318 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part17670
  · apply takeCell
    · decide +kernel
    · exact part17671
  · apply takeCell
    · decide +kernel
    · exact part17672
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17676
  · apply takeCell
    · decide +kernel
    · exact part17677
  · apply takeCell
    · decide +kernel
    · exact part17678
  · apply takeCell
    · decide +kernel
    · exact part17679
  · apply takeCell
    · decide +kernel
    · exact part17680
  · apply takeCell
    · decide +kernel
    · exact part17681
  · apply takeCell
    · decide +kernel
    · exact part17682
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17686
  · apply takeCell
    · decide +kernel
    · exact part17687
  · apply takeCell
    · decide +kernel
    · exact part17688

theorem part48 : scan (.fork 59 deck) 1 7 7 f48 2 102 30 = true := by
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
    · exact part919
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

theorem part17698 : scan (.fork 59 deck) 1 7 5 f17698 4 9112 3109 = true := by decide +kernel
theorem part17702 : scan (.fork 59 deck) 1 7 5 f17702 4 13112 3113 = true := by decide +kernel
theorem part17703 : scan (.fork 59 deck) 1 7 5 f17703 4 14112 3114 = true := by decide +kernel
theorem part17704 : scan (.fork 59 deck) 1 7 5 f17704 4 15112 3115 = true := by decide +kernel
theorem part17705 : scan (.fork 59 deck) 1 7 5 f17705 4 16112 3116 = true := by decide +kernel
theorem part17706 : scan (.fork 59 deck) 1 7 5 f17706 4 17112 3117 = true := by decide +kernel
theorem part17707 : scan (.fork 59 deck) 1 7 5 f17707 4 18112 3118 = true := by decide +kernel
theorem part931 : scan (.fork 59 deck) 1 7 6 f931 3 112 310 = true := by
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
    · exact part17698
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17702
  · apply takeCell
    · decide +kernel
    · exact part17703
  · apply takeCell
    · decide +kernel
    · exact part17704
  · apply takeCell
    · decide +kernel
    · exact part17705
  · apply takeCell
    · decide +kernel
    · exact part17706
  · apply takeCell
    · decide +kernel
    · exact part17707

theorem part17708 : scan (.fork 59 deck) 1 7 5 f17708 4 212 3110 = true := by decide +kernel
theorem part17709 : scan (.fork 59 deck) 1 7 5 f17709 4 1212 3111 = true := by decide +kernel
theorem part17710 : scan (.fork 59 deck) 1 7 5 f17710 4 2212 3112 = true := by decide +kernel
theorem part17711 : scan (.fork 59 deck) 1 7 5 f17711 4 3212 3113 = true := by decide +kernel
theorem part17712 : scan (.fork 59 deck) 1 7 5 f17712 4 4212 3114 = true := by decide +kernel
theorem part17713 : scan (.fork 59 deck) 1 7 5 f17713 4 5212 3115 = true := by decide +kernel
theorem part17714 : scan (.fork 59 deck) 1 7 5 f17714 4 6212 3116 = true := by decide +kernel
theorem part17715 : scan (.fork 59 deck) 1 7 5 f17715 4 7212 3117 = true := by decide +kernel
theorem part17716 : scan (.fork 59 deck) 1 7 5 f17716 4 8212 3118 = true := by decide +kernel
theorem part17718 : scan (.fork 59 deck) 1 7 5 f17718 4 10212 3120 = true := by decide +kernel
theorem part17719 : scan (.fork 59 deck) 1 7 5 f17719 4 11212 3121 = true := by decide +kernel
theorem part17720 : scan (.fork 59 deck) 1 7 5 f17720 4 12212 3122 = true := by decide +kernel
theorem part17721 : scan (.fork 59 deck) 1 7 5 f17721 4 13212 3123 = true := by decide +kernel
theorem part932 : scan (.fork 59 deck) 1 7 6 f932 3 212 311 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part17708
  · apply takeCell
    · decide +kernel
    · exact part17709
  · apply takeCell
    · decide +kernel
    · exact part17710
  · apply takeCell
    · decide +kernel
    · exact part17711
  · apply takeCell
    · decide +kernel
    · exact part17712
  · apply takeCell
    · decide +kernel
    · exact part17713
  · apply takeCell
    · decide +kernel
    · exact part17714
  · apply takeCell
    · decide +kernel
    · exact part17715
  · apply takeCell
    · decide +kernel
    · exact part17716
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17718
  · apply takeCell
    · decide +kernel
    · exact part17719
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

theorem part17736 : scan (.fork 59 deck) 1 7 5 f17736 4 9312 3129 = true := by decide +kernel
theorem part17741 : scan (.fork 59 deck) 1 7 5 f17741 4 14312 3134 = true := by decide +kernel
theorem part17742 : scan (.fork 59 deck) 1 7 5 f17742 4 15312 3135 = true := by decide +kernel
theorem part17744 : scan (.fork 59 deck) 1 7 5 f17744 4 17312 3137 = true := by decide +kernel
theorem part17745 : scan (.fork 59 deck) 1 7 5 f17745 4 18312 3138 = true := by decide +kernel
theorem part933 : scan (.fork 59 deck) 1 7 6 f933 3 312 312 = true := by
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
    · exact part17736
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17741
  · apply takeCell
    · decide +kernel
    · exact part17742
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17744
  · apply takeCell
    · decide +kernel
    · exact part17745

theorem part17746 : scan (.fork 59 deck) 1 7 5 f17746 4 412 3130 = true := by decide +kernel
theorem part17747 : scan (.fork 59 deck) 1 7 5 f17747 4 1412 3131 = true := by decide +kernel
theorem part17748 : scan (.fork 59 deck) 1 7 5 f17748 4 2412 3132 = true := by decide +kernel
theorem part17749 : scan (.fork 59 deck) 1 7 5 f17749 4 3412 3133 = true := by decide +kernel
theorem part17750 : scan (.fork 59 deck) 1 7 5 f17750 4 4412 3134 = true := by decide +kernel
theorem part17751 : scan (.fork 59 deck) 1 7 5 f17751 4 5412 3135 = true := by decide +kernel
theorem part17752 : scan (.fork 59 deck) 1 7 5 f17752 4 6412 3136 = true := by decide +kernel
theorem part17753 : scan (.fork 59 deck) 1 7 5 f17753 4 7412 3137 = true := by decide +kernel
theorem part17754 : scan (.fork 59 deck) 1 7 5 f17754 4 8412 3138 = true := by decide +kernel
theorem part17755 : scan (.fork 59 deck) 1 7 5 f17755 4 9412 3139 = true := by decide +kernel
theorem part17756 : scan (.fork 59 deck) 1 7 5 f17756 4 10412 3140 = true := by decide +kernel
theorem part17757 : scan (.fork 59 deck) 1 7 5 f17757 4 11412 3141 = true := by decide +kernel
theorem part337402 : scan (.fork 59 deck) 1 7 4 f337402 5 12412 31420 = true := by decide +kernel
theorem part337403 : scan (.fork 59 deck) 1 7 4 f337403 5 22412 31421 = true := by decide +kernel
theorem part337404 : scan (.fork 59 deck) 1 7 4 f337404 5 32412 31422 = true := by decide +kernel
theorem part337405 : scan (.fork 59 deck) 1 7 4 f337405 5 42412 31423 = true := by decide +kernel
theorem part337406 : scan (.fork 59 deck) 1 7 4 f337406 5 52412 31424 = true := by decide +kernel
theorem part337407 : scan (.fork 59 deck) 1 7 4 f337407 5 62412 31425 = true := by decide +kernel
theorem part337408 : scan (.fork 59 deck) 1 7 4 f337408 5 72412 31426 = true := by decide +kernel
theorem part337412 : scan (.fork 59 deck) 1 7 4 f337412 5 112412 31430 = true := by decide +kernel
theorem part337414 : scan (.fork 59 deck) 1 7 4 f337414 5 132412 31432 = true := by decide +kernel
theorem part337416 : scan (.fork 59 deck) 1 7 4 f337416 5 152412 31434 = true := by decide +kernel
theorem part337418 : scan (.fork 59 deck) 1 7 4 f337418 5 172412 31436 = true := by decide +kernel
theorem part17758 : scan (.fork 59 deck) 1 7 5 f17758 4 12412 3142 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part337402
  · apply takeCell
    · decide +kernel
    · exact part337403
  · apply takeCell
    · decide +kernel
    · exact part337404
  · apply takeCell
    · decide +kernel
    · exact part337405
  · apply takeCell
    · decide +kernel
    · exact part337406
  · apply takeCell
    · decide +kernel
    · exact part337407
  · apply takeCell
    · decide +kernel
    · exact part337408
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337412
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337414
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337416
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337418
  · decide +kernel
  · decide +kernel

theorem part17760 : scan (.fork 59 deck) 1 7 5 f17760 4 14412 3144 = true := by decide +kernel
theorem part17761 : scan (.fork 59 deck) 1 7 5 f17761 4 15412 3145 = true := by decide +kernel
theorem part934 : scan (.fork 59 deck) 1 7 6 f934 3 412 313 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part17751
  · apply takeCell
    · decide +kernel
    · exact part17752
  · apply takeCell
    · decide +kernel
    · exact part17753
  · apply takeCell
    · decide +kernel
    · exact part17754
  · apply takeCell
    · decide +kernel
    · exact part17755
  · apply takeCell
    · decide +kernel
    · exact part17756
  · apply takeCell
    · decide +kernel
    · exact part17757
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

theorem part337708 : scan (.fork 59 deck) 1 7 4 f337708 5 29512 31492 = true := by decide +kernel
theorem part337715 : scan (.fork 59 deck) 1 7 4 f337715 5 99512 31499 = true := by decide +kernel
theorem part337719 : scan (.fork 59 deck) 1 7 4 f337719 5 139512 31503 = true := by decide +kernel
theorem part337722 : scan (.fork 59 deck) 1 7 4 f337722 5 169512 31506 = true := by decide +kernel
theorem part337724 : scan (.fork 59 deck) 1 7 4 f337724 5 189512 31508 = true := by decide +kernel
theorem part17774 : scan (.fork 59 deck) 1 7 5 f17774 4 9512 3149 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337708
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337715
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337719
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337722
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337724

theorem part17781 : scan (.fork 59 deck) 1 7 5 f17781 4 16512 3156 = true := by decide +kernel
theorem part17782 : scan (.fork 59 deck) 1 7 5 f17782 4 17512 3157 = true := by decide +kernel
theorem part17783 : scan (.fork 59 deck) 1 7 5 f17783 4 18512 3158 = true := by decide +kernel
theorem part935 : scan (.fork 59 deck) 1 7 6 f935 3 512 314 = true := by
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
    · exact part17774
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17781
  · apply takeCell
    · decide +kernel
    · exact part17782
  · apply takeCell
    · decide +kernel
    · exact part17783

theorem part17784 : scan (.fork 59 deck) 1 7 5 f17784 4 612 3150 = true := by decide +kernel
theorem part337922 : scan (.fork 59 deck) 1 7 4 f337922 5 71612 31517 = true := by decide +kernel
theorem part337925 : scan (.fork 59 deck) 1 7 4 f337925 5 101612 31520 = true := by decide +kernel
theorem part337926 : scan (.fork 59 deck) 1 7 4 f337926 5 111612 31521 = true := by decide +kernel
theorem part337928 : scan (.fork 59 deck) 1 7 4 f337928 5 131612 31523 = true := by decide +kernel
theorem part337929 : scan (.fork 59 deck) 1 7 4 f337929 5 141612 31524 = true := by decide +kernel
theorem part17785 : scan (.fork 59 deck) 1 7 5 f17785 4 1612 3151 = true := by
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
    · exact part337922
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337925
  · apply takeCell
    · decide +kernel
    · exact part337926
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part337928
  · apply takeCell
    · decide +kernel
    · exact part337929
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17786 : scan (.fork 59 deck) 1 7 5 f17786 4 2612 3152 = true := by decide +kernel
theorem part17787 : scan (.fork 59 deck) 1 7 5 f17787 4 3612 3153 = true := by decide +kernel
theorem part17788 : scan (.fork 59 deck) 1 7 5 f17788 4 4612 3154 = true := by decide +kernel
theorem part17789 : scan (.fork 59 deck) 1 7 5 f17789 4 5612 3155 = true := by decide +kernel
theorem part17790 : scan (.fork 59 deck) 1 7 5 f17790 4 6612 3156 = true := by decide +kernel
theorem part17791 : scan (.fork 59 deck) 1 7 5 f17791 4 7612 3157 = true := by decide +kernel
theorem part17792 : scan (.fork 59 deck) 1 7 5 f17792 4 8612 3158 = true := by decide +kernel
theorem part17793 : scan (.fork 59 deck) 1 7 5 f17793 4 9612 3159 = true := by decide +kernel
theorem part17794 : scan (.fork 59 deck) 1 7 5 f17794 4 10612 3160 = true := by decide +kernel
theorem part17796 : scan (.fork 59 deck) 1 7 5 f17796 4 12612 3162 = true := by decide +kernel
theorem part17797 : scan (.fork 59 deck) 1 7 5 f17797 4 13612 3163 = true := by decide +kernel
theorem part17798 : scan (.fork 59 deck) 1 7 5 f17798 4 14612 3164 = true := by decide +kernel
theorem part17800 : scan (.fork 59 deck) 1 7 5 f17800 4 16612 3166 = true := by decide +kernel
theorem part17801 : scan (.fork 59 deck) 1 7 5 f17801 4 17612 3167 = true := by decide +kernel
theorem part936 : scan (.fork 59 deck) 1 7 6 f936 3 612 315 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part17784
  · apply takeCell
    · decide +kernel
    · exact part17785
  · apply takeCell
    · decide +kernel
    · exact part17786
  · apply takeCell
    · decide +kernel
    · exact part17787
  · apply takeCell
    · decide +kernel
    · exact part17788
  · apply takeCell
    · decide +kernel
    · exact part17789
  · apply takeCell
    · decide +kernel
    · exact part17790
  · apply takeCell
    · decide +kernel
    · exact part17791
  · apply takeCell
    · decide +kernel
    · exact part17792
  · apply takeCell
    · decide +kernel
    · exact part17793
  · apply takeCell
    · decide +kernel
    · exact part17794
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17796
  · apply takeCell
    · decide +kernel
    · exact part17797
  · apply takeCell
    · decide +kernel
    · exact part17798
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17800
  · apply takeCell
    · decide +kernel
    · exact part17801
  · decide +kernel

theorem part17827 : scan (.fork 59 deck) 1 7 5 f17827 4 5812 3175 = true := by decide +kernel
theorem part17828 : scan (.fork 59 deck) 1 7 5 f17828 4 6812 3176 = true := by decide +kernel
theorem part17829 : scan (.fork 59 deck) 1 7 5 f17829 4 7812 3177 = true := by decide +kernel
theorem part17830 : scan (.fork 59 deck) 1 7 5 f17830 4 8812 3178 = true := by decide +kernel
theorem part17831 : scan (.fork 59 deck) 1 7 5 f17831 4 9812 3179 = true := by decide +kernel
theorem part17832 : scan (.fork 59 deck) 1 7 5 f17832 4 10812 3180 = true := by decide +kernel
theorem part17833 : scan (.fork 59 deck) 1 7 5 f17833 4 11812 3181 = true := by decide +kernel
theorem part17834 : scan (.fork 59 deck) 1 7 5 f17834 4 12812 3182 = true := by decide +kernel
theorem part17835 : scan (.fork 59 deck) 1 7 5 f17835 4 13812 3183 = true := by decide +kernel
theorem part17836 : scan (.fork 59 deck) 1 7 5 f17836 4 14812 3184 = true := by decide +kernel
theorem part17838 : scan (.fork 59 deck) 1 7 5 f17838 4 16812 3186 = true := by decide +kernel
theorem part17840 : scan (.fork 59 deck) 1 7 5 f17840 4 18812 3188 = true := by decide +kernel
theorem part938 : scan (.fork 59 deck) 1 7 6 f938 3 812 317 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17827
  · apply takeCell
    · decide +kernel
    · exact part17828
  · apply takeCell
    · decide +kernel
    · exact part17829
  · apply takeCell
    · decide +kernel
    · exact part17830
  · apply takeCell
    · decide +kernel
    · exact part17831
  · apply takeCell
    · decide +kernel
    · exact part17832
  · apply takeCell
    · decide +kernel
    · exact part17833
  · apply takeCell
    · decide +kernel
    · exact part17834
  · apply takeCell
    · decide +kernel
    · exact part17835
  · apply takeCell
    · decide +kernel
    · exact part17836
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17838
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17840

theorem part17842 : scan (.fork 59 deck) 1 7 5 f17842 4 1912 3181 = true := by decide +kernel
theorem part17844 : scan (.fork 59 deck) 1 7 5 f17844 4 3912 3183 = true := by decide +kernel
theorem part17845 : scan (.fork 59 deck) 1 7 5 f17845 4 4912 3184 = true := by decide +kernel
theorem part17846 : scan (.fork 59 deck) 1 7 5 f17846 4 5912 3185 = true := by decide +kernel
theorem part17847 : scan (.fork 59 deck) 1 7 5 f17847 4 6912 3186 = true := by decide +kernel
theorem part17848 : scan (.fork 59 deck) 1 7 5 f17848 4 7912 3187 = true := by decide +kernel
theorem part17849 : scan (.fork 59 deck) 1 7 5 f17849 4 8912 3188 = true := by decide +kernel
theorem part17850 : scan (.fork 59 deck) 1 7 5 f17850 4 9912 3189 = true := by decide +kernel
theorem part17851 : scan (.fork 59 deck) 1 7 5 f17851 4 10912 3190 = true := by decide +kernel
theorem part939 : scan (.fork 59 deck) 1 7 6 f939 3 912 318 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17842
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part17844
  · apply takeCell
    · decide +kernel
    · exact part17845
  · apply takeCell
    · decide +kernel
    · exact part17846
  · apply takeCell
    · decide +kernel
    · exact part17847
  · apply takeCell
    · decide +kernel
    · exact part17848
  · apply takeCell
    · decide +kernel
    · exact part17849
  · apply takeCell
    · decide +kernel
    · exact part17850
  · apply takeCell
    · decide +kernel
    · exact part17851
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part17860 : scan (.fork 59 deck) 1 7 5 f17860 4 1012 3190 = true := by decide +kernel
theorem part17861 : scan (.fork 59 deck) 1 7 5 f17861 4 2012 3191 = true := by decide +kernel
theorem part17862 : scan (.fork 59 deck) 1 7 5 f17862 4 3012 3192 = true := by decide +kernel
theorem part17863 : scan (.fork 59 deck) 1 7 5 f17863 4 4012 3193 = true := by decide +kernel
theorem part17864 : scan (.fork 59 deck) 1 7 5 f17864 4 5012 3194 = true := by decide +kernel
theorem part17865 : scan (.fork 59 deck) 1 7 5 f17865 4 6012 3195 = true := by decide +kernel
theorem part17866 : scan (.fork 59 deck) 1 7 5 f17866 4 7012 3196 = true := by decide +kernel
theorem part17867 : scan (.fork 59 deck) 1 7 5 f17867 4 8012 3197 = true := by decide +kernel
theorem part17869 : scan (.fork 59 deck) 1 7 5 f17869 4 10012 3199 = true := by decide +kernel
theorem part17870 : scan (.fork 59 deck) 1 7 5 f17870 4 11012 3200 = true := by decide +kernel
theorem part940 : scan (.fork 59 deck) 1 7 6 f940 3 1012 319 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part17864
  · apply takeCell
    · decide +kernel
    · exact part17865
  · apply takeCell
    · decide +kernel
    · exact part17866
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

theorem part49 : scan (.fork 59 deck) 1 7 7 f49 2 112 31 = true := by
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

theorem part959 : scan (.fork 59 deck) 1 7 6 f959 3 1022 329 = true := by decide +kernel
theorem part346560 : scan (.fork 59 deck) 1 7 4 f346560 5 1122 33000 = true := by decide +kernel
theorem part346562 : scan (.fork 59 deck) 1 7 4 f346562 5 21122 33002 = true := by decide +kernel
theorem part346564 : scan (.fork 59 deck) 1 7 4 f346564 5 41122 33004 = true := by decide +kernel
theorem part346572 : scan (.fork 59 deck) 1 7 4 f346572 5 121122 33012 = true := by decide +kernel
theorem part346573 : scan (.fork 59 deck) 1 7 4 f346573 5 131122 33013 = true := by decide +kernel
theorem part18240 : scan (.fork 59 deck) 1 7 5 f18240 4 1122 3300 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part346560
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part346562
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part346564
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part346572
  · apply takeCell
    · decide +kernel
    · exact part346573
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18241 : scan (.fork 59 deck) 1 7 5 f18241 4 2122 3301 = true := by decide +kernel
theorem part18242 : scan (.fork 59 deck) 1 7 5 f18242 4 3122 3302 = true := by decide +kernel
theorem part18244 : scan (.fork 59 deck) 1 7 5 f18244 4 5122 3304 = true := by decide +kernel
theorem part18245 : scan (.fork 59 deck) 1 7 5 f18245 4 6122 3305 = true := by decide +kernel
theorem part18246 : scan (.fork 59 deck) 1 7 5 f18246 4 7122 3306 = true := by decide +kernel
theorem part18247 : scan (.fork 59 deck) 1 7 5 f18247 4 8122 3307 = true := by decide +kernel
theorem part18252 : scan (.fork 59 deck) 1 7 5 f18252 4 13122 3312 = true := by decide +kernel
theorem part18254 : scan (.fork 59 deck) 1 7 5 f18254 4 15122 3314 = true := by decide +kernel
theorem part960 : scan (.fork 59 deck) 1 7 6 f960 3 1122 330 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18240
  · apply takeCell
    · decide +kernel
    · exact part18241
  · apply takeCell
    · decide +kernel
    · exact part18242
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18244
  · apply takeCell
    · decide +kernel
    · exact part18245
  · apply takeCell
    · decide +kernel
    · exact part18246
  · apply takeCell
    · decide +kernel
    · exact part18247
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18252
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18254
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18259 : scan (.fork 59 deck) 1 7 5 f18259 4 1222 3310 = true := by decide +kernel
theorem part18268 : scan (.fork 59 deck) 1 7 5 f18268 4 10222 3319 = true := by decide +kernel
theorem part961 : scan (.fork 59 deck) 1 7 6 f961 3 1222 331 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18259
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
    · exact part18268
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18279 : scan (.fork 59 deck) 1 7 5 f18279 4 2322 3321 = true := by decide +kernel
theorem part18280 : scan (.fork 59 deck) 1 7 5 f18280 4 3322 3322 = true := by decide +kernel
theorem part18282 : scan (.fork 59 deck) 1 7 5 f18282 4 5322 3324 = true := by decide +kernel
theorem part18284 : scan (.fork 59 deck) 1 7 5 f18284 4 7322 3326 = true := by decide +kernel
theorem part18286 : scan (.fork 59 deck) 1 7 5 f18286 4 9322 3328 = true := by decide +kernel
theorem part18287 : scan (.fork 59 deck) 1 7 5 f18287 4 10322 3329 = true := by decide +kernel
theorem part18288 : scan (.fork 59 deck) 1 7 5 f18288 4 11322 3330 = true := by decide +kernel
theorem part18289 : scan (.fork 59 deck) 1 7 5 f18289 4 12322 3331 = true := by decide +kernel
theorem part18290 : scan (.fork 59 deck) 1 7 5 f18290 4 13322 3332 = true := by decide +kernel
theorem part18291 : scan (.fork 59 deck) 1 7 5 f18291 4 14322 3333 = true := by decide +kernel
theorem part18292 : scan (.fork 59 deck) 1 7 5 f18292 4 15322 3334 = true := by decide +kernel
theorem part18293 : scan (.fork 59 deck) 1 7 5 f18293 4 16322 3335 = true := by decide +kernel
theorem part18294 : scan (.fork 59 deck) 1 7 5 f18294 4 17322 3336 = true := by decide +kernel
theorem part18295 : scan (.fork 59 deck) 1 7 5 f18295 4 18322 3337 = true := by decide +kernel
theorem part962 : scan (.fork 59 deck) 1 7 6 f962 3 1322 332 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18279
  · apply takeCell
    · decide +kernel
    · exact part18280
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18282
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18284
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18286
  · apply takeCell
    · decide +kernel
    · exact part18287
  · apply takeCell
    · decide +kernel
    · exact part18288
  · apply takeCell
    · decide +kernel
    · exact part18289
  · apply takeCell
    · decide +kernel
    · exact part18290
  · apply takeCell
    · decide +kernel
    · exact part18291
  · apply takeCell
    · decide +kernel
    · exact part18292
  · apply takeCell
    · decide +kernel
    · exact part18293
  · apply takeCell
    · decide +kernel
    · exact part18294
  · apply takeCell
    · decide +kernel
    · exact part18295
  · decide +kernel

theorem part963 : scan (.fork 59 deck) 1 7 6 f963 3 1422 333 = true := by decide +kernel
theorem part18319 : scan (.fork 59 deck) 1 7 5 f18319 4 4522 3343 = true := by decide +kernel
theorem part18320 : scan (.fork 59 deck) 1 7 5 f18320 4 5522 3344 = true := by decide +kernel
theorem part18322 : scan (.fork 59 deck) 1 7 5 f18322 4 7522 3346 = true := by decide +kernel
theorem part18323 : scan (.fork 59 deck) 1 7 5 f18323 4 8522 3347 = true := by decide +kernel
theorem part18324 : scan (.fork 59 deck) 1 7 5 f18324 4 9522 3348 = true := by decide +kernel
theorem part18325 : scan (.fork 59 deck) 1 7 5 f18325 4 10522 3349 = true := by decide +kernel
theorem part18326 : scan (.fork 59 deck) 1 7 5 f18326 4 11522 3350 = true := by decide +kernel
theorem part18327 : scan (.fork 59 deck) 1 7 5 f18327 4 12522 3351 = true := by decide +kernel
theorem part18328 : scan (.fork 59 deck) 1 7 5 f18328 4 13522 3352 = true := by decide +kernel
theorem part18329 : scan (.fork 59 deck) 1 7 5 f18329 4 14522 3353 = true := by decide +kernel
theorem part18330 : scan (.fork 59 deck) 1 7 5 f18330 4 15522 3354 = true := by decide +kernel
theorem part18331 : scan (.fork 59 deck) 1 7 5 f18331 4 16522 3355 = true := by decide +kernel
theorem part18332 : scan (.fork 59 deck) 1 7 5 f18332 4 17522 3356 = true := by decide +kernel
theorem part18333 : scan (.fork 59 deck) 1 7 5 f18333 4 18522 3357 = true := by decide +kernel
theorem part18334 : scan (.fork 59 deck) 1 7 5 f18334 4 19522 3358 = true := by decide +kernel
theorem part964 : scan (.fork 59 deck) 1 7 6 f964 3 1522 334 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18319
  · apply takeCell
    · decide +kernel
    · exact part18320
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18322
  · apply takeCell
    · decide +kernel
    · exact part18323
  · apply takeCell
    · decide +kernel
    · exact part18324
  · apply takeCell
    · decide +kernel
    · exact part18325
  · apply takeCell
    · decide +kernel
    · exact part18326
  · apply takeCell
    · decide +kernel
    · exact part18327
  · apply takeCell
    · decide +kernel
    · exact part18328
  · apply takeCell
    · decide +kernel
    · exact part18329
  · apply takeCell
    · decide +kernel
    · exact part18330
  · apply takeCell
    · decide +kernel
    · exact part18331
  · apply takeCell
    · decide +kernel
    · exact part18332
  · apply takeCell
    · decide +kernel
    · exact part18333
  · apply takeCell
    · decide +kernel
    · exact part18334

theorem part18336 : scan (.fork 59 deck) 1 7 5 f18336 4 2622 3351 = true := by decide +kernel
theorem part18338 : scan (.fork 59 deck) 1 7 5 f18338 4 4622 3353 = true := by decide +kernel
theorem part18339 : scan (.fork 59 deck) 1 7 5 f18339 4 5622 3354 = true := by decide +kernel
theorem part18344 : scan (.fork 59 deck) 1 7 5 f18344 4 10622 3359 = true := by decide +kernel
theorem part965 : scan (.fork 59 deck) 1 7 6 f965 3 1622 335 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18336
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18338
  · apply takeCell
    · decide +kernel
    · exact part18339
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18344
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18360 : scan (.fork 59 deck) 1 7 5 f18360 4 7722 3366 = true := by decide +kernel
theorem part348882 : scan (.fork 59 deck) 1 7 4 f348882 5 49722 33684 = true := by decide +kernel
theorem part348884 : scan (.fork 59 deck) 1 7 4 f348884 5 69722 33686 = true := by decide +kernel
theorem part348886 : scan (.fork 59 deck) 1 7 4 f348886 5 89722 33688 = true := by decide +kernel
theorem part348888 : scan (.fork 59 deck) 1 7 4 f348888 5 109722 33690 = true := by decide +kernel
theorem part348892 : scan (.fork 59 deck) 1 7 4 f348892 5 149722 33694 = true := by decide +kernel
theorem part18362 : scan (.fork 59 deck) 1 7 5 f18362 4 9722 3368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part348882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part348884
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part348886
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part348888
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part348892
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18363 : scan (.fork 59 deck) 1 7 5 f18363 4 10722 3369 = true := by decide +kernel
theorem part18364 : scan (.fork 59 deck) 1 7 5 f18364 4 11722 3370 = true := by decide +kernel
theorem part18365 : scan (.fork 59 deck) 1 7 5 f18365 4 12722 3371 = true := by decide +kernel
theorem part18366 : scan (.fork 59 deck) 1 7 5 f18366 4 13722 3372 = true := by decide +kernel
theorem part18367 : scan (.fork 59 deck) 1 7 5 f18367 4 14722 3373 = true := by decide +kernel
theorem part18368 : scan (.fork 59 deck) 1 7 5 f18368 4 15722 3374 = true := by decide +kernel
theorem part18369 : scan (.fork 59 deck) 1 7 5 f18369 4 16722 3375 = true := by decide +kernel
theorem part349040 : scan (.fork 59 deck) 1 7 4 f349040 5 117722 33770 = true := by decide +kernel
theorem part349042 : scan (.fork 59 deck) 1 7 4 f349042 5 137722 33772 = true := by decide +kernel
theorem part349044 : scan (.fork 59 deck) 1 7 4 f349044 5 157722 33774 = true := by decide +kernel
theorem part349046 : scan (.fork 59 deck) 1 7 4 f349046 5 177722 33776 = true := by decide +kernel
theorem part349047 : scan (.fork 59 deck) 1 7 4 f349047 5 187722 33777 = true := by decide +kernel
theorem part349048 : scan (.fork 59 deck) 1 7 4 f349048 5 197722 33778 = true := by decide +kernel
theorem part18370 : scan (.fork 59 deck) 1 7 5 f18370 4 17722 3376 = true := by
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
    · exact part349040
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part349042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part349044
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part349046
  · apply takeCell
    · decide +kernel
    · exact part349047
  · apply takeCell
    · decide +kernel
    · exact part349048

theorem part18371 : scan (.fork 59 deck) 1 7 5 f18371 4 18722 3377 = true := by decide +kernel
theorem part18372 : scan (.fork 59 deck) 1 7 5 f18372 4 19722 3378 = true := by decide +kernel
theorem part966 : scan (.fork 59 deck) 1 7 6 f966 3 1722 336 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part18365
  · apply takeCell
    · decide +kernel
    · exact part18366
  · apply takeCell
    · decide +kernel
    · exact part18367
  · apply takeCell
    · decide +kernel
    · exact part18368
  · apply takeCell
    · decide +kernel
    · exact part18369
  · apply takeCell
    · decide +kernel
    · exact part18370
  · apply takeCell
    · decide +kernel
    · exact part18371
  · apply takeCell
    · decide +kernel
    · exact part18372

theorem part349107 : scan (.fork 59 deck) 1 7 4 f349107 5 12822 33711 = true := by decide +kernel
theorem part349115 : scan (.fork 59 deck) 1 7 4 f349115 5 92822 33719 = true := by decide +kernel
theorem part349116 : scan (.fork 59 deck) 1 7 4 f349116 5 102822 33720 = true := by decide +kernel
theorem part349117 : scan (.fork 59 deck) 1 7 4 f349117 5 112822 33721 = true := by decide +kernel
theorem part349118 : scan (.fork 59 deck) 1 7 4 f349118 5 122822 33722 = true := by decide +kernel
theorem part18374 : scan (.fork 59 deck) 1 7 5 f18374 4 2822 3371 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part349107
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part349115
  · apply takeCell
    · decide +kernel
    · exact part349116
  · apply takeCell
    · decide +kernel
    · exact part349117
  · apply takeCell
    · decide +kernel
    · exact part349118
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18376 : scan (.fork 59 deck) 1 7 5 f18376 4 4822 3373 = true := by decide +kernel
theorem part18377 : scan (.fork 59 deck) 1 7 5 f18377 4 5822 3374 = true := by decide +kernel
theorem part18378 : scan (.fork 59 deck) 1 7 5 f18378 4 6822 3375 = true := by decide +kernel
theorem part18382 : scan (.fork 59 deck) 1 7 5 f18382 4 10822 3379 = true := by decide +kernel
theorem part967 : scan (.fork 59 deck) 1 7 6 f967 3 1822 337 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18374
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18376
  · apply takeCell
    · decide +kernel
    · exact part18377
  · apply takeCell
    · decide +kernel
    · exact part18378
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18382
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18399 : scan (.fork 59 deck) 1 7 5 f18399 4 8922 3387 = true := by decide +kernel
theorem part18400 : scan (.fork 59 deck) 1 7 5 f18400 4 9922 3388 = true := by decide +kernel
theorem part18402 : scan (.fork 59 deck) 1 7 5 f18402 4 11922 3390 = true := by decide +kernel
theorem part18403 : scan (.fork 59 deck) 1 7 5 f18403 4 12922 3391 = true := by decide +kernel
theorem part18404 : scan (.fork 59 deck) 1 7 5 f18404 4 13922 3392 = true := by decide +kernel
theorem part18406 : scan (.fork 59 deck) 1 7 5 f18406 4 15922 3394 = true := by decide +kernel
theorem part18408 : scan (.fork 59 deck) 1 7 5 f18408 4 17922 3396 = true := by decide +kernel
theorem part18409 : scan (.fork 59 deck) 1 7 5 f18409 4 18922 3397 = true := by decide +kernel
theorem part18410 : scan (.fork 59 deck) 1 7 5 f18410 4 19922 3398 = true := by decide +kernel
theorem part968 : scan (.fork 59 deck) 1 7 6 f968 3 1922 338 = true := by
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
    · exact part18399
  · apply takeCell
    · decide +kernel
    · exact part18400
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18402
  · apply takeCell
    · decide +kernel
    · exact part18403
  · apply takeCell
    · decide +kernel
    · exact part18404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18406
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18408
  · apply takeCell
    · decide +kernel
    · exact part18409
  · apply takeCell
    · decide +kernel
    · exact part18410

theorem part50 : scan (.fork 59 deck) 1 7 7 f50 2 122 32 = true := by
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

theorem part18420 : scan (.fork 59 deck) 1 7 5 f18420 4 9132 3309 = true := by decide +kernel
theorem part18421 : scan (.fork 59 deck) 1 7 5 f18421 4 10132 3310 = true := by decide +kernel
theorem part18422 : scan (.fork 59 deck) 1 7 5 f18422 4 11132 3311 = true := by decide +kernel
theorem part18423 : scan (.fork 59 deck) 1 7 5 f18423 4 12132 3312 = true := by decide +kernel
theorem part18424 : scan (.fork 59 deck) 1 7 5 f18424 4 13132 3313 = true := by decide +kernel
theorem part18429 : scan (.fork 59 deck) 1 7 5 f18429 4 18132 3318 = true := by decide +kernel
theorem part969 : scan (.fork 59 deck) 1 7 6 f969 3 132 330 = true := by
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
    · exact part18420
  · apply takeCell
    · decide +kernel
    · exact part18421
  · apply takeCell
    · decide +kernel
    · exact part18422
  · apply takeCell
    · decide +kernel
    · exact part18423
  · apply takeCell
    · decide +kernel
    · exact part18424
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18429

theorem part18430 : scan (.fork 59 deck) 1 7 5 f18430 4 232 3310 = true := by decide +kernel
theorem part18432 : scan (.fork 59 deck) 1 7 5 f18432 4 2232 3312 = true := by decide +kernel
theorem part18433 : scan (.fork 59 deck) 1 7 5 f18433 4 3232 3313 = true := by decide +kernel
theorem part18434 : scan (.fork 59 deck) 1 7 5 f18434 4 4232 3314 = true := by decide +kernel
theorem part18436 : scan (.fork 59 deck) 1 7 5 f18436 4 6232 3316 = true := by decide +kernel
theorem part18437 : scan (.fork 59 deck) 1 7 5 f18437 4 7232 3317 = true := by decide +kernel
theorem part18438 : scan (.fork 59 deck) 1 7 5 f18438 4 8232 3318 = true := by decide +kernel
theorem part18439 : scan (.fork 59 deck) 1 7 5 f18439 4 9232 3319 = true := by decide +kernel
theorem part18440 : scan (.fork 59 deck) 1 7 5 f18440 4 10232 3320 = true := by decide +kernel
theorem part18441 : scan (.fork 59 deck) 1 7 5 f18441 4 11232 3321 = true := by decide +kernel
theorem part970 : scan (.fork 59 deck) 1 7 6 f970 3 232 331 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18430
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18432
  · apply takeCell
    · decide +kernel
    · exact part18433
  · apply takeCell
    · decide +kernel
    · exact part18434
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18436
  · apply takeCell
    · decide +kernel
    · exact part18437
  · apply takeCell
    · decide +kernel
    · exact part18438
  · apply takeCell
    · decide +kernel
    · exact part18439
  · apply takeCell
    · decide +kernel
    · exact part18440
  · apply takeCell
    · decide +kernel
    · exact part18441
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18458 : scan (.fork 59 deck) 1 7 5 f18458 4 9332 3329 = true := by decide +kernel
theorem part18461 : scan (.fork 59 deck) 1 7 5 f18461 4 12332 3332 = true := by decide +kernel
theorem part18462 : scan (.fork 59 deck) 1 7 5 f18462 4 13332 3333 = true := by decide +kernel
theorem part18463 : scan (.fork 59 deck) 1 7 5 f18463 4 14332 3334 = true := by decide +kernel
theorem part18464 : scan (.fork 59 deck) 1 7 5 f18464 4 15332 3335 = true := by decide +kernel
theorem part18465 : scan (.fork 59 deck) 1 7 5 f18465 4 16332 3336 = true := by decide +kernel
theorem part18466 : scan (.fork 59 deck) 1 7 5 f18466 4 17332 3337 = true := by decide +kernel
theorem part18467 : scan (.fork 59 deck) 1 7 5 f18467 4 18332 3338 = true := by decide +kernel
theorem part971 : scan (.fork 59 deck) 1 7 6 f971 3 332 332 = true := by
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
    · exact part18458
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18461
  · apply takeCell
    · decide +kernel
    · exact part18462
  · apply takeCell
    · decide +kernel
    · exact part18463
  · apply takeCell
    · decide +kernel
    · exact part18464
  · apply takeCell
    · decide +kernel
    · exact part18465
  · apply takeCell
    · decide +kernel
    · exact part18466
  · apply takeCell
    · decide +kernel
    · exact part18467

theorem part18468 : scan (.fork 59 deck) 1 7 5 f18468 4 432 3330 = true := by decide +kernel
theorem part18469 : scan (.fork 59 deck) 1 7 5 f18469 4 1432 3331 = true := by decide +kernel
theorem part18470 : scan (.fork 59 deck) 1 7 5 f18470 4 2432 3332 = true := by decide +kernel
theorem part18471 : scan (.fork 59 deck) 1 7 5 f18471 4 3432 3333 = true := by decide +kernel
theorem part18472 : scan (.fork 59 deck) 1 7 5 f18472 4 4432 3334 = true := by decide +kernel
theorem part18474 : scan (.fork 59 deck) 1 7 5 f18474 4 6432 3336 = true := by decide +kernel
theorem part18475 : scan (.fork 59 deck) 1 7 5 f18475 4 7432 3337 = true := by decide +kernel
theorem part18476 : scan (.fork 59 deck) 1 7 5 f18476 4 8432 3338 = true := by decide +kernel
theorem part18478 : scan (.fork 59 deck) 1 7 5 f18478 4 10432 3340 = true := by decide +kernel
theorem part18480 : scan (.fork 59 deck) 1 7 5 f18480 4 12432 3342 = true := by decide +kernel
theorem part18481 : scan (.fork 59 deck) 1 7 5 f18481 4 13432 3343 = true := by decide +kernel
theorem part972 : scan (.fork 59 deck) 1 7 6 f972 3 432 333 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18468
  · apply takeCell
    · decide +kernel
    · exact part18469
  · apply takeCell
    · decide +kernel
    · exact part18470
  · apply takeCell
    · decide +kernel
    · exact part18471
  · apply takeCell
    · decide +kernel
    · exact part18472
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18474
  · apply takeCell
    · decide +kernel
    · exact part18475
  · apply takeCell
    · decide +kernel
    · exact part18476
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18478
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18480
  · apply takeCell
    · decide +kernel
    · exact part18481
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part973 : scan (.fork 59 deck) 1 7 6 f973 3 532 334 = true := by decide +kernel
theorem part18506 : scan (.fork 59 deck) 1 7 5 f18506 4 632 3350 = true := by decide +kernel
theorem part18507 : scan (.fork 59 deck) 1 7 5 f18507 4 1632 3351 = true := by decide +kernel
theorem part18508 : scan (.fork 59 deck) 1 7 5 f18508 4 2632 3352 = true := by decide +kernel
theorem part18509 : scan (.fork 59 deck) 1 7 5 f18509 4 3632 3353 = true := by decide +kernel
theorem part18510 : scan (.fork 59 deck) 1 7 5 f18510 4 4632 3354 = true := by decide +kernel
theorem part18511 : scan (.fork 59 deck) 1 7 5 f18511 4 5632 3355 = true := by decide +kernel
theorem part18512 : scan (.fork 59 deck) 1 7 5 f18512 4 6632 3356 = true := by decide +kernel
theorem part18513 : scan (.fork 59 deck) 1 7 5 f18513 4 7632 3357 = true := by decide +kernel
theorem part18514 : scan (.fork 59 deck) 1 7 5 f18514 4 8632 3358 = true := by decide +kernel
theorem part18515 : scan (.fork 59 deck) 1 7 5 f18515 4 9632 3359 = true := by decide +kernel
theorem part18516 : scan (.fork 59 deck) 1 7 5 f18516 4 10632 3360 = true := by decide +kernel
theorem part18518 : scan (.fork 59 deck) 1 7 5 f18518 4 12632 3362 = true := by decide +kernel
theorem part18520 : scan (.fork 59 deck) 1 7 5 f18520 4 14632 3364 = true := by decide +kernel
theorem part18521 : scan (.fork 59 deck) 1 7 5 f18521 4 15632 3365 = true := by decide +kernel
theorem part974 : scan (.fork 59 deck) 1 7 6 f974 3 632 335 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18506
  · apply takeCell
    · decide +kernel
    · exact part18507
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
  · apply takeCell
    · decide +kernel
    · exact part18513
  · apply takeCell
    · decide +kernel
    · exact part18514
  · apply takeCell
    · decide +kernel
    · exact part18515
  · apply takeCell
    · decide +kernel
    · exact part18516
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18518
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18520
  · apply takeCell
    · decide +kernel
    · exact part18521
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part975 : scan (.fork 59 deck) 1 7 6 f975 3 732 336 = true := by decide +kernel
theorem part18544 : scan (.fork 59 deck) 1 7 5 f18544 4 832 3370 = true := by decide +kernel
theorem part18545 : scan (.fork 59 deck) 1 7 5 f18545 4 1832 3371 = true := by decide +kernel
theorem part18546 : scan (.fork 59 deck) 1 7 5 f18546 4 2832 3372 = true := by decide +kernel
theorem part18547 : scan (.fork 59 deck) 1 7 5 f18547 4 3832 3373 = true := by decide +kernel
theorem part18548 : scan (.fork 59 deck) 1 7 5 f18548 4 4832 3374 = true := by decide +kernel
theorem part18549 : scan (.fork 59 deck) 1 7 5 f18549 4 5832 3375 = true := by decide +kernel
theorem part18550 : scan (.fork 59 deck) 1 7 5 f18550 4 6832 3376 = true := by decide +kernel
theorem part18551 : scan (.fork 59 deck) 1 7 5 f18551 4 7832 3377 = true := by decide +kernel
theorem part18552 : scan (.fork 59 deck) 1 7 5 f18552 4 8832 3378 = true := by decide +kernel
theorem part18554 : scan (.fork 59 deck) 1 7 5 f18554 4 10832 3380 = true := by decide +kernel
theorem part18556 : scan (.fork 59 deck) 1 7 5 f18556 4 12832 3382 = true := by decide +kernel
theorem part18560 : scan (.fork 59 deck) 1 7 5 f18560 4 16832 3386 = true := by decide +kernel
theorem part976 : scan (.fork 59 deck) 1 7 6 f976 3 832 337 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18544
  · apply takeCell
    · decide +kernel
    · exact part18545
  · apply takeCell
    · decide +kernel
    · exact part18546
  · apply takeCell
    · decide +kernel
    · exact part18547
  · apply takeCell
    · decide +kernel
    · exact part18548
  · apply takeCell
    · decide +kernel
    · exact part18549
  · apply takeCell
    · decide +kernel
    · exact part18550
  · apply takeCell
    · decide +kernel
    · exact part18551
  · apply takeCell
    · decide +kernel
    · exact part18552
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18554
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18556
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18560
  · decide +kernel
  · decide +kernel

theorem part18582 : scan (.fork 59 deck) 1 7 5 f18582 4 1032 3390 = true := by decide +kernel
theorem part18583 : scan (.fork 59 deck) 1 7 5 f18583 4 2032 3391 = true := by decide +kernel
theorem part18584 : scan (.fork 59 deck) 1 7 5 f18584 4 3032 3392 = true := by decide +kernel
theorem part18585 : scan (.fork 59 deck) 1 7 5 f18585 4 4032 3393 = true := by decide +kernel
theorem part18587 : scan (.fork 59 deck) 1 7 5 f18587 4 6032 3395 = true := by decide +kernel
theorem part18589 : scan (.fork 59 deck) 1 7 5 f18589 4 8032 3397 = true := by decide +kernel
theorem part18590 : scan (.fork 59 deck) 1 7 5 f18590 4 9032 3398 = true := by decide +kernel
theorem part353229 : scan (.fork 59 deck) 1 7 4 f353229 5 10032 33990 = true := by decide +kernel
theorem part353238 : scan (.fork 59 deck) 1 7 4 f353238 5 100032 33999 = true := by decide +kernel
theorem part353239 : scan (.fork 59 deck) 1 7 4 f353239 5 110032 34000 = true := by decide +kernel
theorem part353240 : scan (.fork 59 deck) 1 7 4 f353240 5 120032 34001 = true := by decide +kernel
theorem part353241 : scan (.fork 59 deck) 1 7 4 f353241 5 130032 34002 = true := by decide +kernel
theorem part353242 : scan (.fork 59 deck) 1 7 4 f353242 5 140032 34003 = true := by decide +kernel
theorem part18591 : scan (.fork 59 deck) 1 7 5 f18591 4 10032 3399 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part353229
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
    · exact part353238
  · apply takeCell
    · decide +kernel
    · exact part353239
  · apply takeCell
    · decide +kernel
    · exact part353240
  · apply takeCell
    · decide +kernel
    · exact part353241
  · apply takeCell
    · decide +kernel
    · exact part353242
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part18592 : scan (.fork 59 deck) 1 7 5 f18592 4 11032 3400 = true := by decide +kernel
theorem part18593 : scan (.fork 59 deck) 1 7 5 f18593 4 12032 3401 = true := by decide +kernel
theorem part18594 : scan (.fork 59 deck) 1 7 5 f18594 4 13032 3402 = true := by decide +kernel
theorem part18595 : scan (.fork 59 deck) 1 7 5 f18595 4 14032 3403 = true := by decide +kernel
theorem part18596 : scan (.fork 59 deck) 1 7 5 f18596 4 15032 3404 = true := by decide +kernel
theorem part18598 : scan (.fork 59 deck) 1 7 5 f18598 4 17032 3406 = true := by decide +kernel
theorem part18600 : scan (.fork 59 deck) 1 7 5 f18600 4 19032 3408 = true := by decide +kernel
theorem part978 : scan (.fork 59 deck) 1 7 6 f978 3 1032 339 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18582
  · apply takeCell
    · decide +kernel
    · exact part18583
  · apply takeCell
    · decide +kernel
    · exact part18584
  · apply takeCell
    · decide +kernel
    · exact part18585
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18587
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18589
  · apply takeCell
    · decide +kernel
    · exact part18590
  · apply takeCell
    · decide +kernel
    · exact part18591
  · apply takeCell
    · decide +kernel
    · exact part18592
  · apply takeCell
    · decide +kernel
    · exact part18593
  · apply takeCell
    · decide +kernel
    · exact part18594
  · apply takeCell
    · decide +kernel
    · exact part18595
  · apply takeCell
    · decide +kernel
    · exact part18596
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18598
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18600

theorem part18602 : scan (.fork 59 deck) 1 7 5 f18602 4 2132 3401 = true := by decide +kernel
theorem part18603 : scan (.fork 59 deck) 1 7 5 f18603 4 3132 3402 = true := by decide +kernel
theorem part18604 : scan (.fork 59 deck) 1 7 5 f18604 4 4132 3403 = true := by decide +kernel
theorem part18606 : scan (.fork 59 deck) 1 7 5 f18606 4 6132 3405 = true := by decide +kernel
theorem part18609 : scan (.fork 59 deck) 1 7 5 f18609 4 9132 3408 = true := by decide +kernel
theorem part18610 : scan (.fork 59 deck) 1 7 5 f18610 4 10132 3409 = true := by decide +kernel
theorem part18615 : scan (.fork 59 deck) 1 7 5 f18615 4 15132 3414 = true := by decide +kernel
theorem part18617 : scan (.fork 59 deck) 1 7 5 f18617 4 17132 3416 = true := by decide +kernel
theorem part979 : scan (.fork 59 deck) 1 7 6 f979 3 1132 340 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18602
  · apply takeCell
    · decide +kernel
    · exact part18603
  · apply takeCell
    · decide +kernel
    · exact part18604
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18606
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18609
  · apply takeCell
    · decide +kernel
    · exact part18610
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18615
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18617
  · decide +kernel
  · decide +kernel

theorem part51 : scan (.fork 59 deck) 1 7 7 f51 2 132 33 = true := by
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

theorem part18981 : scan (.fork 59 deck) 1 7 5 f18981 4 1242 3510 = true := by decide +kernel
theorem part18982 : scan (.fork 59 deck) 1 7 5 f18982 4 2242 3511 = true := by decide +kernel
theorem part18983 : scan (.fork 59 deck) 1 7 5 f18983 4 3242 3512 = true := by decide +kernel
theorem part18985 : scan (.fork 59 deck) 1 7 5 f18985 4 5242 3514 = true := by decide +kernel
theorem part18986 : scan (.fork 59 deck) 1 7 5 f18986 4 6242 3515 = true := by decide +kernel
theorem part18987 : scan (.fork 59 deck) 1 7 5 f18987 4 7242 3516 = true := by decide +kernel
theorem part18988 : scan (.fork 59 deck) 1 7 5 f18988 4 8242 3517 = true := by decide +kernel
theorem part18990 : scan (.fork 59 deck) 1 7 5 f18990 4 10242 3519 = true := by decide +kernel
theorem part18991 : scan (.fork 59 deck) 1 7 5 f18991 4 11242 3520 = true := by decide +kernel
theorem part18994 : scan (.fork 59 deck) 1 7 5 f18994 4 14242 3523 = true := by decide +kernel
theorem part18998 : scan (.fork 59 deck) 1 7 5 f18998 4 18242 3527 = true := by decide +kernel
theorem part999 : scan (.fork 59 deck) 1 7 6 f999 3 1242 351 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part18981
  · apply takeCell
    · decide +kernel
    · exact part18982
  · apply takeCell
    · decide +kernel
    · exact part18983
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18985
  · apply takeCell
    · decide +kernel
    · exact part18986
  · apply takeCell
    · decide +kernel
    · exact part18987
  · apply takeCell
    · decide +kernel
    · exact part18988
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18990
  · apply takeCell
    · decide +kernel
    · exact part18991
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18994
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18998
  · decide +kernel

theorem part361000 : scan (.fork 59 deck) 1 7 4 f361000 5 1342 35200 = true := by decide +kernel
theorem part361002 : scan (.fork 59 deck) 1 7 4 f361002 5 21342 35202 = true := by decide +kernel
theorem part361004 : scan (.fork 59 deck) 1 7 4 f361004 5 41342 35204 = true := by decide +kernel
theorem part361011 : scan (.fork 59 deck) 1 7 4 f361011 5 111342 35211 = true := by decide +kernel
theorem part19000 : scan (.fork 59 deck) 1 7 5 f19000 4 1342 3520 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part361000
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361004
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361011
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part19002 : scan (.fork 59 deck) 1 7 5 f19002 4 3342 3522 = true := by decide +kernel
theorem part361080 : scan (.fork 59 deck) 1 7 4 f361080 5 45342 35244 = true := by decide +kernel
theorem part361084 : scan (.fork 59 deck) 1 7 4 f361084 5 85342 35248 = true := by decide +kernel
theorem part361086 : scan (.fork 59 deck) 1 7 4 f361086 5 105342 35250 = true := by decide +kernel
theorem part361088 : scan (.fork 59 deck) 1 7 4 f361088 5 125342 35252 = true := by decide +kernel
theorem part361090 : scan (.fork 59 deck) 1 7 4 f361090 5 145342 35254 = true := by decide +kernel
theorem part361091 : scan (.fork 59 deck) 1 7 4 f361091 5 155342 35255 = true := by decide +kernel
theorem part361092 : scan (.fork 59 deck) 1 7 4 f361092 5 165342 35256 = true := by decide +kernel
theorem part361093 : scan (.fork 59 deck) 1 7 4 f361093 5 175342 35257 = true := by decide +kernel
theorem part19004 : scan (.fork 59 deck) 1 7 5 f19004 4 5342 3524 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361080
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361084
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361086
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361088
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361090
  · apply takeCell
    · decide +kernel
    · exact part361091
  · apply takeCell
    · decide +kernel
    · exact part361092
  · apply takeCell
    · decide +kernel
    · exact part361093
  · decide +kernel

theorem part19005 : scan (.fork 59 deck) 1 7 5 f19005 4 6342 3525 = true := by decide +kernel
theorem part19006 : scan (.fork 59 deck) 1 7 5 f19006 4 7342 3526 = true := by decide +kernel
theorem part19008 : scan (.fork 59 deck) 1 7 5 f19008 4 9342 3528 = true := by decide +kernel
theorem part19009 : scan (.fork 59 deck) 1 7 5 f19009 4 10342 3529 = true := by decide +kernel
theorem part19010 : scan (.fork 59 deck) 1 7 5 f19010 4 11342 3530 = true := by decide +kernel
theorem part19016 : scan (.fork 59 deck) 1 7 5 f19016 4 17342 3536 = true := by decide +kernel
theorem part1000 : scan (.fork 59 deck) 1 7 6 f1000 3 1342 352 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part19005
  · apply takeCell
    · decide +kernel
    · exact part19006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19008
  · apply takeCell
    · decide +kernel
    · exact part19009
  · apply takeCell
    · decide +kernel
    · exact part19010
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

theorem part1001 : scan (.fork 59 deck) 1 7 6 f1001 3 1442 353 = true := by decide +kernel
theorem part361760 : scan (.fork 59 deck) 1 7 4 f361760 5 3542 35420 = true := by decide +kernel
theorem part361762 : scan (.fork 59 deck) 1 7 4 f361762 5 23542 35422 = true := by decide +kernel
theorem part361764 : scan (.fork 59 deck) 1 7 4 f361764 5 43542 35424 = true := by decide +kernel
theorem part361766 : scan (.fork 59 deck) 1 7 4 f361766 5 63542 35426 = true := by decide +kernel
theorem part361767 : scan (.fork 59 deck) 1 7 4 f361767 5 73542 35427 = true := by decide +kernel
theorem part361768 : scan (.fork 59 deck) 1 7 4 f361768 5 83542 35428 = true := by decide +kernel
theorem part19040 : scan (.fork 59 deck) 1 7 5 f19040 4 3542 3542 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part361760
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361762
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361764
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part361766
  · apply takeCell
    · decide +kernel
    · exact part361767
  · apply takeCell
    · decide +kernel
    · exact part361768
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part19042 : scan (.fork 59 deck) 1 7 5 f19042 4 5542 3544 = true := by decide +kernel
theorem part19044 : scan (.fork 59 deck) 1 7 5 f19044 4 7542 3546 = true := by decide +kernel
theorem part19045 : scan (.fork 59 deck) 1 7 5 f19045 4 8542 3547 = true := by decide +kernel
theorem part19046 : scan (.fork 59 deck) 1 7 5 f19046 4 9542 3548 = true := by decide +kernel
theorem part19047 : scan (.fork 59 deck) 1 7 5 f19047 4 10542 3549 = true := by decide +kernel
theorem part19048 : scan (.fork 59 deck) 1 7 5 f19048 4 11542 3550 = true := by decide +kernel
theorem part19049 : scan (.fork 59 deck) 1 7 5 f19049 4 12542 3551 = true := by decide +kernel
theorem part19050 : scan (.fork 59 deck) 1 7 5 f19050 4 13542 3552 = true := by decide +kernel
theorem part19051 : scan (.fork 59 deck) 1 7 5 f19051 4 14542 3553 = true := by decide +kernel
theorem part19052 : scan (.fork 59 deck) 1 7 5 f19052 4 15542 3554 = true := by decide +kernel
theorem part19053 : scan (.fork 59 deck) 1 7 5 f19053 4 16542 3555 = true := by decide +kernel
theorem part19054 : scan (.fork 59 deck) 1 7 5 f19054 4 17542 3556 = true := by decide +kernel
theorem part19055 : scan (.fork 59 deck) 1 7 5 f19055 4 18542 3557 = true := by decide +kernel
theorem part19056 : scan (.fork 59 deck) 1 7 5 f19056 4 19542 3558 = true := by decide +kernel
theorem part1002 : scan (.fork 59 deck) 1 7 6 f1002 3 1542 354 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part19044
  · apply takeCell
    · decide +kernel
    · exact part19045
  · apply takeCell
    · decide +kernel
    · exact part19046
  · apply takeCell
    · decide +kernel
    · exact part19047
  · apply takeCell
    · decide +kernel
    · exact part19048
  · apply takeCell
    · decide +kernel
    · exact part19049
  · apply takeCell
    · decide +kernel
    · exact part19050
  · apply takeCell
    · decide +kernel
    · exact part19051
  · apply takeCell
    · decide +kernel
    · exact part19052
  · apply takeCell
    · decide +kernel
    · exact part19053
  · apply takeCell
    · decide +kernel
    · exact part19054
  · apply takeCell
    · decide +kernel
    · exact part19055
  · apply takeCell
    · decide +kernel
    · exact part19056

theorem part1003 : scan (.fork 59 deck) 1 7 6 f1003 3 1642 355 = true := by decide +kernel
theorem part19080 : scan (.fork 59 deck) 1 7 5 f19080 4 5742 3564 = true := by decide +kernel
theorem part19082 : scan (.fork 59 deck) 1 7 5 f19082 4 7742 3566 = true := by decide +kernel
theorem part19084 : scan (.fork 59 deck) 1 7 5 f19084 4 9742 3568 = true := by decide +kernel
theorem part19085 : scan (.fork 59 deck) 1 7 5 f19085 4 10742 3569 = true := by decide +kernel
theorem part19086 : scan (.fork 59 deck) 1 7 5 f19086 4 11742 3570 = true := by decide +kernel
theorem part19090 : scan (.fork 59 deck) 1 7 5 f19090 4 15742 3574 = true := by decide +kernel
theorem part19092 : scan (.fork 59 deck) 1 7 5 f19092 4 17742 3576 = true := by decide +kernel
theorem part1004 : scan (.fork 59 deck) 1 7 6 f1004 3 1742 356 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19082
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19084
  · apply takeCell
    · decide +kernel
    · exact part19085
  · apply takeCell
    · decide +kernel
    · exact part19086
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19090
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19092
  · decide +kernel
  · decide +kernel

theorem part1005 : scan (.fork 59 deck) 1 7 6 f1005 3 1842 357 = true := by decide +kernel
theorem part19119 : scan (.fork 59 deck) 1 7 5 f19119 4 6942 3585 = true := by decide +kernel
theorem part19120 : scan (.fork 59 deck) 1 7 5 f19120 4 7942 3586 = true := by decide +kernel
theorem part19122 : scan (.fork 59 deck) 1 7 5 f19122 4 9942 3588 = true := by decide +kernel
theorem part19126 : scan (.fork 59 deck) 1 7 5 f19126 4 13942 3592 = true := by decide +kernel
theorem part19128 : scan (.fork 59 deck) 1 7 5 f19128 4 15942 3594 = true := by decide +kernel
theorem part19129 : scan (.fork 59 deck) 1 7 5 f19129 4 16942 3595 = true := by decide +kernel
theorem part19130 : scan (.fork 59 deck) 1 7 5 f19130 4 17942 3596 = true := by decide +kernel
theorem part19132 : scan (.fork 59 deck) 1 7 5 f19132 4 19942 3598 = true := by decide +kernel
theorem part1006 : scan (.fork 59 deck) 1 7 6 f1006 3 1942 358 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19119
  · apply takeCell
    · decide +kernel
    · exact part19120
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19122
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19126
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19128
  · apply takeCell
    · decide +kernel
    · exact part19129
  · apply takeCell
    · decide +kernel
    · exact part19130
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19132

theorem part52 : scan (.fork 59 deck) 1 7 7 f52 2 142 34 = true := by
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

theorem part19141 : scan (.fork 59 deck) 1 7 5 f19141 4 8152 3508 = true := by decide +kernel
theorem part19142 : scan (.fork 59 deck) 1 7 5 f19142 4 9152 3509 = true := by decide +kernel
theorem part19144 : scan (.fork 59 deck) 1 7 5 f19144 4 11152 3511 = true := by decide +kernel
theorem part19146 : scan (.fork 59 deck) 1 7 5 f19146 4 13152 3513 = true := by decide +kernel
theorem part19148 : scan (.fork 59 deck) 1 7 5 f19148 4 15152 3515 = true := by decide +kernel
theorem part19149 : scan (.fork 59 deck) 1 7 5 f19149 4 16152 3516 = true := by decide +kernel
theorem part19151 : scan (.fork 59 deck) 1 7 5 f19151 4 18152 3518 = true := by decide +kernel
theorem part1007 : scan (.fork 59 deck) 1 7 6 f1007 3 152 350 = true := by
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
    · exact part19141
  · apply takeCell
    · decide +kernel
    · exact part19142
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19144
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19146
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19148
  · apply takeCell
    · decide +kernel
    · exact part19149
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19151

theorem part1008 : scan (.fork 59 deck) 1 7 6 f1008 3 252 351 = true := by decide +kernel
theorem part1009 : scan (.fork 59 deck) 1 7 6 f1009 3 352 352 = true := by decide +kernel
theorem part1010 : scan (.fork 59 deck) 1 7 6 f1010 3 452 353 = true := by decide +kernel
theorem part19218 : scan (.fork 59 deck) 1 7 5 f19218 4 9552 3549 = true := by decide +kernel
theorem part19221 : scan (.fork 59 deck) 1 7 5 f19221 4 12552 3552 = true := by decide +kernel
theorem part19224 : scan (.fork 59 deck) 1 7 5 f19224 4 15552 3555 = true := by decide +kernel
theorem part19226 : scan (.fork 59 deck) 1 7 5 f19226 4 17552 3557 = true := by decide +kernel
theorem part1011 : scan (.fork 59 deck) 1 7 6 f1011 3 552 354 = true := by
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
    · exact part19218
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19221
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19224
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19226
  · decide +kernel

theorem part1012 : scan (.fork 59 deck) 1 7 6 f1012 3 652 355 = true := by decide +kernel
theorem part1014 : scan (.fork 59 deck) 1 7 6 f1014 3 852 357 = true := by decide +kernel
theorem part19305 : scan (.fork 59 deck) 1 7 5 f19305 4 2052 3591 = true := by decide +kernel
theorem part19306 : scan (.fork 59 deck) 1 7 5 f19306 4 3052 3592 = true := by decide +kernel
theorem part19307 : scan (.fork 59 deck) 1 7 5 f19307 4 4052 3593 = true := by decide +kernel
theorem part19313 : scan (.fork 59 deck) 1 7 5 f19313 4 10052 3599 = true := by decide +kernel
theorem part19320 : scan (.fork 59 deck) 1 7 5 f19320 4 17052 3606 = true := by decide +kernel
theorem part1016 : scan (.fork 59 deck) 1 7 6 f1016 3 1052 359 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19305
  · apply takeCell
    · decide +kernel
    · exact part19306
  · apply takeCell
    · decide +kernel
    · exact part19307
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19313
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19320
  · decide +kernel
  · decide +kernel

theorem part1018 : scan (.fork 59 deck) 1 7 6 f1018 3 1252 361 = true := by decide +kernel
theorem part1019 : scan (.fork 59 deck) 1 7 6 f1019 3 1352 362 = true := by decide +kernel
theorem part53 : scan (.fork 59 deck) 1 7 7 f53 2 152 35 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1007
  · apply takeCell
    · decide +kernel
    · exact part1008
  · apply takeCell
    · decide +kernel
    · exact part1009
  · apply takeCell
    · decide +kernel
    · exact part1010
  · apply takeCell
    · decide +kernel
    · exact part1011
  · apply takeCell
    · decide +kernel
    · exact part1012
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1014
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1016
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1018
  · apply takeCell
    · decide +kernel
    · exact part1019
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1039 : scan (.fork 59 deck) 1 7 6 f1039 3 1462 373 = true := by decide +kernel
theorem part19800 : scan (.fork 59 deck) 1 7 5 f19800 4 3762 3762 = true := by decide +kernel
theorem part19806 : scan (.fork 59 deck) 1 7 5 f19806 4 9762 3768 = true := by decide +kernel
theorem part19812 : scan (.fork 59 deck) 1 7 5 f19812 4 15762 3774 = true := by decide +kernel
theorem part19813 : scan (.fork 59 deck) 1 7 5 f19813 4 16762 3775 = true := by decide +kernel
theorem part19814 : scan (.fork 59 deck) 1 7 5 f19814 4 17762 3776 = true := by decide +kernel
theorem part19815 : scan (.fork 59 deck) 1 7 5 f19815 4 18762 3777 = true := by decide +kernel
theorem part1042 : scan (.fork 59 deck) 1 7 6 f1042 3 1762 376 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19800
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19806
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19812
  · apply takeCell
    · decide +kernel
    · exact part19813
  · apply takeCell
    · decide +kernel
    · exact part19814
  · apply takeCell
    · decide +kernel
    · exact part19815
  · decide +kernel

theorem part1043 : scan (.fork 59 deck) 1 7 6 f1043 3 1862 377 = true := by decide +kernel
theorem part19840 : scan (.fork 59 deck) 1 7 5 f19840 4 5962 3784 = true := by decide +kernel
theorem part19842 : scan (.fork 59 deck) 1 7 5 f19842 4 7962 3786 = true := by decide +kernel
theorem part19844 : scan (.fork 59 deck) 1 7 5 f19844 4 9962 3788 = true := by decide +kernel
theorem part19846 : scan (.fork 59 deck) 1 7 5 f19846 4 11962 3790 = true := by decide +kernel
theorem part19847 : scan (.fork 59 deck) 1 7 5 f19847 4 12962 3791 = true := by decide +kernel
theorem part19848 : scan (.fork 59 deck) 1 7 5 f19848 4 13962 3792 = true := by decide +kernel
theorem part19849 : scan (.fork 59 deck) 1 7 5 f19849 4 14962 3793 = true := by decide +kernel
theorem part1044 : scan (.fork 59 deck) 1 7 6 f1044 3 1962 378 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19842
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19844
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19846
  · apply takeCell
    · decide +kernel
    · exact part19847
  · apply takeCell
    · decide +kernel
    · exact part19848
  · apply takeCell
    · decide +kernel
    · exact part19849
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part54 : scan (.fork 59 deck) 1 7 7 f54 2 162 36 = true := by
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
    · exact part1039
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1042
  · apply takeCell
    · decide +kernel
    · exact part1043
  · apply takeCell
    · decide +kernel
    · exact part1044

theorem part19861 : scan (.fork 59 deck) 1 7 5 f19861 4 6172 3706 = true := by decide +kernel
theorem part19862 : scan (.fork 59 deck) 1 7 5 f19862 4 7172 3707 = true := by decide +kernel
theorem part19864 : scan (.fork 59 deck) 1 7 5 f19864 4 9172 3709 = true := by decide +kernel
theorem part19866 : scan (.fork 59 deck) 1 7 5 f19866 4 11172 3711 = true := by decide +kernel
theorem part19868 : scan (.fork 59 deck) 1 7 5 f19868 4 13172 3713 = true := by decide +kernel
theorem part19869 : scan (.fork 59 deck) 1 7 5 f19869 4 14172 3714 = true := by decide +kernel
theorem part19870 : scan (.fork 59 deck) 1 7 5 f19870 4 15172 3715 = true := by decide +kernel
theorem part19871 : scan (.fork 59 deck) 1 7 5 f19871 4 16172 3716 = true := by decide +kernel
theorem part19873 : scan (.fork 59 deck) 1 7 5 f19873 4 18172 3718 = true := by decide +kernel
theorem part1045 : scan (.fork 59 deck) 1 7 6 f1045 3 172 370 = true := by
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
    · exact part19861
  · apply takeCell
    · decide +kernel
    · exact part19862
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19864
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19866
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19868
  · apply takeCell
    · decide +kernel
    · exact part19869
  · apply takeCell
    · decide +kernel
    · exact part19870
  · apply takeCell
    · decide +kernel
    · exact part19871
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19873

theorem part1046 : scan (.fork 59 deck) 1 7 6 f1046 3 272 371 = true := by decide +kernel
theorem part19901 : scan (.fork 59 deck) 1 7 5 f19901 4 8372 3728 = true := by decide +kernel
theorem part19902 : scan (.fork 59 deck) 1 7 5 f19902 4 9372 3729 = true := by decide +kernel
theorem part378182 : scan (.fork 59 deck) 1 7 4 f378182 5 71372 37316 = true := by decide +kernel
theorem part378184 : scan (.fork 59 deck) 1 7 4 f378184 5 91372 37318 = true := by decide +kernel
theorem part378186 : scan (.fork 59 deck) 1 7 4 f378186 5 111372 37320 = true := by decide +kernel
theorem part378187 : scan (.fork 59 deck) 1 7 4 f378187 5 121372 37321 = true := by decide +kernel
theorem part378188 : scan (.fork 59 deck) 1 7 4 f378188 5 131372 37322 = true := by decide +kernel
theorem part378189 : scan (.fork 59 deck) 1 7 4 f378189 5 141372 37323 = true := by decide +kernel
theorem part19904 : scan (.fork 59 deck) 1 7 5 f19904 4 11372 3731 = true := by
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
    · exact part378182
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part378184
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part378186
  · apply takeCell
    · decide +kernel
    · exact part378187
  · apply takeCell
    · decide +kernel
    · exact part378188
  · apply takeCell
    · decide +kernel
    · exact part378189
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part19905 : scan (.fork 59 deck) 1 7 5 f19905 4 12372 3732 = true := by decide +kernel
theorem part19906 : scan (.fork 59 deck) 1 7 5 f19906 4 13372 3733 = true := by decide +kernel
theorem part19907 : scan (.fork 59 deck) 1 7 5 f19907 4 14372 3734 = true := by decide +kernel
theorem part19908 : scan (.fork 59 deck) 1 7 5 f19908 4 15372 3735 = true := by decide +kernel
theorem part19909 : scan (.fork 59 deck) 1 7 5 f19909 4 16372 3736 = true := by decide +kernel
theorem part19910 : scan (.fork 59 deck) 1 7 5 f19910 4 17372 3737 = true := by decide +kernel
theorem part1047 : scan (.fork 59 deck) 1 7 6 f1047 3 372 372 = true := by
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
    · exact part19901
  · apply takeCell
    · decide +kernel
    · exact part19902
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19904
  · apply takeCell
    · decide +kernel
    · exact part19905
  · apply takeCell
    · decide +kernel
    · exact part19906
  · apply takeCell
    · decide +kernel
    · exact part19907
  · apply takeCell
    · decide +kernel
    · exact part19908
  · apply takeCell
    · decide +kernel
    · exact part19909
  · apply takeCell
    · decide +kernel
    · exact part19910
  · decide +kernel

theorem part1048 : scan (.fork 59 deck) 1 7 6 f1048 3 472 373 = true := by decide +kernel
theorem part1049 : scan (.fork 59 deck) 1 7 6 f1049 3 572 374 = true := by decide +kernel
theorem part19951 : scan (.fork 59 deck) 1 7 5 f19951 4 1672 3751 = true := by decide +kernel
theorem part19952 : scan (.fork 59 deck) 1 7 5 f19952 4 2672 3752 = true := by decide +kernel
theorem part19953 : scan (.fork 59 deck) 1 7 5 f19953 4 3672 3753 = true := by decide +kernel
theorem part19954 : scan (.fork 59 deck) 1 7 5 f19954 4 4672 3754 = true := by decide +kernel
theorem part19956 : scan (.fork 59 deck) 1 7 5 f19956 4 6672 3756 = true := by decide +kernel
theorem part19958 : scan (.fork 59 deck) 1 7 5 f19958 4 8672 3758 = true := by decide +kernel
theorem part1050 : scan (.fork 59 deck) 1 7 6 f1050 3 672 375 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19951
  · apply takeCell
    · decide +kernel
    · exact part19952
  · apply takeCell
    · decide +kernel
    · exact part19953
  · apply takeCell
    · decide +kernel
    · exact part19954
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19956
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19958
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part19978 : scan (.fork 59 deck) 1 7 5 f19978 4 9772 3769 = true := by decide +kernel
theorem part19981 : scan (.fork 59 deck) 1 7 5 f19981 4 12772 3772 = true := by decide +kernel
theorem part19984 : scan (.fork 59 deck) 1 7 5 f19984 4 15772 3775 = true := by decide +kernel
theorem part19986 : scan (.fork 59 deck) 1 7 5 f19986 4 17772 3777 = true := by decide +kernel
theorem part19987 : scan (.fork 59 deck) 1 7 5 f19987 4 18772 3778 = true := by decide +kernel
theorem part1051 : scan (.fork 59 deck) 1 7 6 f1051 3 772 376 = true := by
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
    · exact part19978
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19981
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19984
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19986
  · apply takeCell
    · decide +kernel
    · exact part19987

theorem part19988 : scan (.fork 59 deck) 1 7 5 f19988 4 872 3770 = true := by decide +kernel
theorem part19989 : scan (.fork 59 deck) 1 7 5 f19989 4 1872 3771 = true := by decide +kernel
theorem part19990 : scan (.fork 59 deck) 1 7 5 f19990 4 2872 3772 = true := by decide +kernel
theorem part19991 : scan (.fork 59 deck) 1 7 5 f19991 4 3872 3773 = true := by decide +kernel
theorem part19992 : scan (.fork 59 deck) 1 7 5 f19992 4 4872 3774 = true := by decide +kernel
theorem part19994 : scan (.fork 59 deck) 1 7 5 f19994 4 6872 3776 = true := by decide +kernel
theorem part19996 : scan (.fork 59 deck) 1 7 5 f19996 4 8872 3778 = true := by decide +kernel
theorem part19997 : scan (.fork 59 deck) 1 7 5 f19997 4 9872 3779 = true := by decide +kernel
theorem part19998 : scan (.fork 59 deck) 1 7 5 f19998 4 10872 3780 = true := by decide +kernel
theorem part20000 : scan (.fork 59 deck) 1 7 5 f20000 4 12872 3782 = true := by decide +kernel
theorem part1052 : scan (.fork 59 deck) 1 7 6 f1052 3 872 377 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part19988
  · apply takeCell
    · decide +kernel
    · exact part19989
  · apply takeCell
    · decide +kernel
    · exact part19990
  · apply takeCell
    · decide +kernel
    · exact part19991
  · apply takeCell
    · decide +kernel
    · exact part19992
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19994
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part19996
  · apply takeCell
    · decide +kernel
    · exact part19997
  · apply takeCell
    · decide +kernel
    · exact part19998
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20000
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1053 : scan (.fork 59 deck) 1 7 6 f1053 3 972 378 = true := by decide +kernel
theorem part20026 : scan (.fork 59 deck) 1 7 5 f20026 4 1072 3790 = true := by decide +kernel
theorem part20027 : scan (.fork 59 deck) 1 7 5 f20027 4 2072 3791 = true := by decide +kernel
theorem part20028 : scan (.fork 59 deck) 1 7 5 f20028 4 3072 3792 = true := by decide +kernel
theorem part20029 : scan (.fork 59 deck) 1 7 5 f20029 4 4072 3793 = true := by decide +kernel
theorem part20030 : scan (.fork 59 deck) 1 7 5 f20030 4 5072 3794 = true := by decide +kernel
theorem part20031 : scan (.fork 59 deck) 1 7 5 f20031 4 6072 3795 = true := by decide +kernel
theorem part20032 : scan (.fork 59 deck) 1 7 5 f20032 4 7072 3796 = true := by decide +kernel
theorem part20033 : scan (.fork 59 deck) 1 7 5 f20033 4 8072 3797 = true := by decide +kernel
theorem part20035 : scan (.fork 59 deck) 1 7 5 f20035 4 10072 3799 = true := by decide +kernel
theorem part20038 : scan (.fork 59 deck) 1 7 5 f20038 4 13072 3802 = true := by decide +kernel
theorem part20040 : scan (.fork 59 deck) 1 7 5 f20040 4 15072 3804 = true := by decide +kernel
theorem part1054 : scan (.fork 59 deck) 1 7 6 f1054 3 1072 379 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part20026
  · apply takeCell
    · decide +kernel
    · exact part20027
  · apply takeCell
    · decide +kernel
    · exact part20028
  · apply takeCell
    · decide +kernel
    · exact part20029
  · apply takeCell
    · decide +kernel
    · exact part20030
  · apply takeCell
    · decide +kernel
    · exact part20031
  · apply takeCell
    · decide +kernel
    · exact part20032
  · apply takeCell
    · decide +kernel
    · exact part20033
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20035
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20038
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20040
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part1055 : scan (.fork 59 deck) 1 7 6 f1055 3 1172 380 = true := by decide +kernel
theorem part20066 : scan (.fork 59 deck) 1 7 5 f20066 4 3272 3812 = true := by decide +kernel
theorem part20069 : scan (.fork 59 deck) 1 7 5 f20069 4 6272 3815 = true := by decide +kernel
theorem part20070 : scan (.fork 59 deck) 1 7 5 f20070 4 7272 3816 = true := by decide +kernel
theorem part20071 : scan (.fork 59 deck) 1 7 5 f20071 4 8272 3817 = true := by decide +kernel
theorem part20078 : scan (.fork 59 deck) 1 7 5 f20078 4 15272 3824 = true := by decide +kernel
theorem part20080 : scan (.fork 59 deck) 1 7 5 f20080 4 17272 3826 = true := by decide +kernel
theorem part1056 : scan (.fork 59 deck) 1 7 6 f1056 3 1272 381 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20066
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20069
  · apply takeCell
    · decide +kernel
    · exact part20070
  · apply takeCell
    · decide +kernel
    · exact part20071
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20078
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part20080
  · decide +kernel
  · decide +kernel

theorem part1058 : scan (.fork 59 deck) 1 7 6 f1058 3 1472 383 = true := by decide +kernel
theorem part1059 : scan (.fork 59 deck) 1 7 6 f1059 3 1572 384 = true := by decide +kernel
theorem part55 : scan (.fork 59 deck) 1 7 7 f55 2 172 37 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part1049
  · apply takeCell
    · decide +kernel
    · exact part1050
  · apply takeCell
    · decide +kernel
    · exact part1051
  · apply takeCell
    · decide +kernel
    · exact part1052
  · apply takeCell
    · decide +kernel
    · exact part1053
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

theorem part1080 : scan (.fork 59 deck) 1 7 6 f1080 3 1782 396 = true := by decide +kernel
theorem part20560 : scan (.fork 59 deck) 1 7 5 f20560 4 3982 3982 = true := by decide +kernel
theorem part20562 : scan (.fork 59 deck) 1 7 5 f20562 4 5982 3984 = true := by decide +kernel
theorem part20563 : scan (.fork 59 deck) 1 7 5 f20563 4 6982 3985 = true := by decide +kernel
theorem part20564 : scan (.fork 59 deck) 1 7 5 f20564 4 7982 3986 = true := by decide +kernel
theorem part20565 : scan (.fork 59 deck) 1 7 5 f20565 4 8982 3987 = true := by decide +kernel
theorem part20566 : scan (.fork 59 deck) 1 7 5 f20566 4 9982 3988 = true := by decide +kernel
theorem part20567 : scan (.fork 59 deck) 1 7 5 f20567 4 10982 3989 = true := by decide +kernel
theorem part20568 : scan (.fork 59 deck) 1 7 5 f20568 4 11982 3990 = true := by decide +kernel
theorem part20569 : scan (.fork 59 deck) 1 7 5 f20569 4 12982 3991 = true := by decide +kernel
theorem part20570 : scan (.fork 59 deck) 1 7 5 f20570 4 13982 3992 = true := by decide +kernel
theorem part20571 : scan (.fork 59 deck) 1 7 5 f20571 4 14982 3993 = true := by decide +kernel
theorem part20572 : scan (.fork 59 deck) 1 7 5 f20572 4 15982 3994 = true := by decide +kernel
theorem part20573 : scan (.fork 59 deck) 1 7 5 f20573 4 16982 3995 = true := by decide +kernel
theorem part20574 : scan (.fork 59 deck) 1 7 5 f20574 4 17982 3996 = true := by decide +kernel
theorem part20575 : scan (.fork 59 deck) 1 7 5 f20575 4 18982 3997 = true := by decide +kernel
theorem part1082 : scan (.fork 59 deck) 1 7 6 f1082 3 1982 398 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part20563
  · apply takeCell
    · decide +kernel
    · exact part20564
  · apply takeCell
    · decide +kernel
    · exact part20565
  · apply takeCell
    · decide +kernel
    · exact part20566
  · apply takeCell
    · decide +kernel
    · exact part20567
  · apply takeCell
    · decide +kernel
    · exact part20568
  · apply takeCell
    · decide +kernel
    · exact part20569
  · apply takeCell
    · decide +kernel
    · exact part20570
  · apply takeCell
    · decide +kernel
    · exact part20571
  · apply takeCell
    · decide +kernel
    · exact part20572
  · apply takeCell
    · decide +kernel
    · exact part20573
  · apply takeCell
    · decide +kernel
    · exact part20574
  · apply takeCell
    · decide +kernel
    · exact part20575
  · decide +kernel

theorem part56 : scan (.fork 59 deck) 1 7 7 f56 2 182 38 = true := by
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
    · exact part1080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1082

theorem part2 : scan (.fork 59 deck) 1 7 8 f2 1 2 2 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part38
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

end FourPhase.Prefix.Numeric.CardsSeven
