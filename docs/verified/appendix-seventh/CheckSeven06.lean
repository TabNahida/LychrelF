import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part114 : scan (.fork 59 deck) 1 7 7 f114 2 6 60 = true := by decide +kernel
theorem part115 : scan (.fork 59 deck) 1 7 7 f115 2 16 61 = true := by decide +kernel
theorem part41924 : scan (.fork 59 deck) 1 7 5 f41924 4 10226 6230 = true := by decide +kernel
theorem part41925 : scan (.fork 59 deck) 1 7 5 f41925 4 11226 6231 = true := by decide +kernel
theorem part41926 : scan (.fork 59 deck) 1 7 5 f41926 4 12226 6232 = true := by decide +kernel
theorem part41928 : scan (.fork 59 deck) 1 7 5 f41928 4 14226 6234 = true := by decide +kernel
theorem part41929 : scan (.fork 59 deck) 1 7 5 f41929 4 15226 6235 = true := by decide +kernel
theorem part41930 : scan (.fork 59 deck) 1 7 5 f41930 4 16226 6236 = true := by decide +kernel
theorem part41932 : scan (.fork 59 deck) 1 7 5 f41932 4 18226 6238 = true := by decide +kernel
theorem part2206 : scan (.fork 59 deck) 1 7 6 f2206 3 226 622 = true := by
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
    · exact part41924
  · apply takeCell
    · decide +kernel
    · exact part41925
  · apply takeCell
    · decide +kernel
    · exact part41926
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part41928
  · apply takeCell
    · decide +kernel
    · exact part41929
  · apply takeCell
    · decide +kernel
    · exact part41930
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part41932

theorem part41933 : scan (.fork 59 deck) 1 7 5 f41933 4 326 6230 = true := by decide +kernel
theorem part41936 : scan (.fork 59 deck) 1 7 5 f41936 4 3326 6233 = true := by decide +kernel
theorem part41937 : scan (.fork 59 deck) 1 7 5 f41937 4 4326 6234 = true := by decide +kernel
theorem part41938 : scan (.fork 59 deck) 1 7 5 f41938 4 5326 6235 = true := by decide +kernel
theorem part41942 : scan (.fork 59 deck) 1 7 5 f41942 4 9326 6239 = true := by decide +kernel
theorem part2207 : scan (.fork 59 deck) 1 7 6 f2207 3 326 623 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part41933
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part41936
  · apply takeCell
    · decide +kernel
    · exact part41937
  · apply takeCell
    · decide +kernel
    · exact part41938
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part41942
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2208 : scan (.fork 59 deck) 1 7 6 f2208 3 426 624 = true := by decide +kernel
theorem part41998 : scan (.fork 59 deck) 1 7 5 f41998 4 8626 6268 = true := by decide +kernel
theorem part41999 : scan (.fork 59 deck) 1 7 5 f41999 4 9626 6269 = true := by decide +kernel
theorem part798010 : scan (.fork 59 deck) 1 7 4 f798010 5 110626 62710 = true := by decide +kernel
theorem part798012 : scan (.fork 59 deck) 1 7 4 f798012 5 130626 62712 = true := by decide +kernel
theorem part798014 : scan (.fork 59 deck) 1 7 4 f798014 5 150626 62714 = true := by decide +kernel
theorem part798018 : scan (.fork 59 deck) 1 7 4 f798018 5 190626 62718 = true := by decide +kernel
theorem part42000 : scan (.fork 59 deck) 1 7 5 f42000 4 10626 6270 = true := by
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
    · exact part798010
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part798012
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part798014
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part798018

theorem part42001 : scan (.fork 59 deck) 1 7 5 f42001 4 11626 6271 = true := by decide +kernel
theorem part42002 : scan (.fork 59 deck) 1 7 5 f42002 4 12626 6272 = true := by decide +kernel
theorem part42004 : scan (.fork 59 deck) 1 7 5 f42004 4 14626 6274 = true := by decide +kernel
theorem part42005 : scan (.fork 59 deck) 1 7 5 f42005 4 15626 6275 = true := by decide +kernel
theorem part42006 : scan (.fork 59 deck) 1 7 5 f42006 4 16626 6276 = true := by decide +kernel
theorem part2210 : scan (.fork 59 deck) 1 7 6 f2210 3 626 626 = true := by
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
    · exact part41998
  · apply takeCell
    · decide +kernel
    · exact part41999
  · apply takeCell
    · decide +kernel
    · exact part42000
  · apply takeCell
    · decide +kernel
    · exact part42001
  · apply takeCell
    · decide +kernel
    · exact part42002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42004
  · apply takeCell
    · decide +kernel
    · exact part42005
  · apply takeCell
    · decide +kernel
    · exact part42006
  · decide +kernel
  · decide +kernel

theorem part2211 : scan (.fork 59 deck) 1 7 6 f2211 3 726 627 = true := by decide +kernel
theorem part2212 : scan (.fork 59 deck) 1 7 6 f2212 3 826 628 = true := by decide +kernel
theorem part2215 : scan (.fork 59 deck) 1 7 6 f2215 3 1126 631 = true := by decide +kernel
theorem part2216 : scan (.fork 59 deck) 1 7 6 f2216 3 1226 632 = true := by decide +kernel
theorem part2218 : scan (.fork 59 deck) 1 7 6 f2218 3 1426 634 = true := by decide +kernel
theorem part2219 : scan (.fork 59 deck) 1 7 6 f2219 3 1526 635 = true := by decide +kernel
theorem part2220 : scan (.fork 59 deck) 1 7 6 f2220 3 1626 636 = true := by decide +kernel
theorem part2222 : scan (.fork 59 deck) 1 7 6 f2222 3 1826 638 = true := by decide +kernel
theorem part116 : scan (.fork 59 deck) 1 7 7 f116 2 26 62 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part2215
  · apply takeCell
    · decide +kernel
    · exact part2216
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2218
  · apply takeCell
    · decide +kernel
    · exact part2219
  · apply takeCell
    · decide +kernel
    · exact part2220
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2222

theorem part2223 : scan (.fork 59 deck) 1 7 6 f2223 3 36 630 = true := by decide +kernel
theorem part2224 : scan (.fork 59 deck) 1 7 6 f2224 3 136 631 = true := by decide +kernel
theorem part2225 : scan (.fork 59 deck) 1 7 6 f2225 3 236 632 = true := by decide +kernel
theorem part42294 : scan (.fork 59 deck) 1 7 5 f42294 4 336 6330 = true := by decide +kernel
theorem part42301 : scan (.fork 59 deck) 1 7 5 f42301 4 7336 6337 = true := by decide +kernel
theorem part42305 : scan (.fork 59 deck) 1 7 5 f42305 4 11336 6341 = true := by decide +kernel
theorem part42306 : scan (.fork 59 deck) 1 7 5 f42306 4 12336 6342 = true := by decide +kernel
theorem part42309 : scan (.fork 59 deck) 1 7 5 f42309 4 15336 6345 = true := by decide +kernel
theorem part42310 : scan (.fork 59 deck) 1 7 5 f42310 4 16336 6346 = true := by decide +kernel
theorem part2226 : scan (.fork 59 deck) 1 7 6 f2226 3 336 633 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part42294
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42301
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42305
  · apply takeCell
    · decide +kernel
    · exact part42306
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42309
  · apply takeCell
    · decide +kernel
    · exact part42310
  · decide +kernel
  · decide +kernel

theorem part42314 : scan (.fork 59 deck) 1 7 5 f42314 4 1436 6341 = true := by decide +kernel
theorem part42317 : scan (.fork 59 deck) 1 7 5 f42317 4 4436 6344 = true := by decide +kernel
theorem part42318 : scan (.fork 59 deck) 1 7 5 f42318 4 5436 6345 = true := by decide +kernel
theorem part2227 : scan (.fork 59 deck) 1 7 6 f2227 3 436 634 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42314
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42317
  · apply takeCell
    · decide +kernel
    · exact part42318
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2228 : scan (.fork 59 deck) 1 7 6 f2228 3 536 635 = true := by decide +kernel
theorem part2229 : scan (.fork 59 deck) 1 7 6 f2229 3 636 636 = true := by decide +kernel
theorem part2230 : scan (.fork 59 deck) 1 7 6 f2230 3 736 637 = true := by decide +kernel
theorem part2231 : scan (.fork 59 deck) 1 7 6 f2231 3 836 638 = true := by decide +kernel
theorem part2232 : scan (.fork 59 deck) 1 7 6 f2232 3 936 639 = true := by decide +kernel
theorem part2234 : scan (.fork 59 deck) 1 7 6 f2234 3 1136 641 = true := by decide +kernel
theorem part2235 : scan (.fork 59 deck) 1 7 6 f2235 3 1236 642 = true := by decide +kernel
theorem part2236 : scan (.fork 59 deck) 1 7 6 f2236 3 1336 643 = true := by decide +kernel
theorem part2238 : scan (.fork 59 deck) 1 7 6 f2238 3 1536 645 = true := by decide +kernel
theorem part42544 : scan (.fork 59 deck) 1 7 5 f42544 4 4636 6463 = true := by decide +kernel
theorem part42545 : scan (.fork 59 deck) 1 7 5 f42545 4 5636 6464 = true := by decide +kernel
theorem part42546 : scan (.fork 59 deck) 1 7 5 f42546 4 6636 6465 = true := by decide +kernel
theorem part42548 : scan (.fork 59 deck) 1 7 5 f42548 4 8636 6467 = true := by decide +kernel
theorem part42549 : scan (.fork 59 deck) 1 7 5 f42549 4 9636 6468 = true := by decide +kernel
theorem part42550 : scan (.fork 59 deck) 1 7 5 f42550 4 10636 6469 = true := by decide +kernel
theorem part42553 : scan (.fork 59 deck) 1 7 5 f42553 4 13636 6472 = true := by decide +kernel
theorem part42558 : scan (.fork 59 deck) 1 7 5 f42558 4 18636 6477 = true := by decide +kernel
theorem part2239 : scan (.fork 59 deck) 1 7 6 f2239 3 1636 646 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42544
  · apply takeCell
    · decide +kernel
    · exact part42545
  · apply takeCell
    · decide +kernel
    · exact part42546
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42548
  · apply takeCell
    · decide +kernel
    · exact part42549
  · apply takeCell
    · decide +kernel
    · exact part42550
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42553
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42558
  · decide +kernel

theorem part42564 : scan (.fork 59 deck) 1 7 5 f42564 4 5736 6474 = true := by decide +kernel
theorem part42565 : scan (.fork 59 deck) 1 7 5 f42565 4 6736 6475 = true := by decide +kernel
theorem part42566 : scan (.fork 59 deck) 1 7 5 f42566 4 7736 6476 = true := by decide +kernel
theorem part42575 : scan (.fork 59 deck) 1 7 5 f42575 4 16736 6485 = true := by decide +kernel
theorem part42576 : scan (.fork 59 deck) 1 7 5 f42576 4 17736 6486 = true := by decide +kernel
theorem part42577 : scan (.fork 59 deck) 1 7 5 f42577 4 18736 6487 = true := by decide +kernel
theorem part42578 : scan (.fork 59 deck) 1 7 5 f42578 4 19736 6488 = true := by decide +kernel
theorem part2240 : scan (.fork 59 deck) 1 7 6 f2240 3 1736 647 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42564
  · apply takeCell
    · decide +kernel
    · exact part42565
  · apply takeCell
    · decide +kernel
    · exact part42566
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part42575
  · apply takeCell
    · decide +kernel
    · exact part42576
  · apply takeCell
    · decide +kernel
    · exact part42577
  · apply takeCell
    · decide +kernel
    · exact part42578

theorem part117 : scan (.fork 59 deck) 1 7 7 f117 2 36 63 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2223
  · apply takeCell
    · decide +kernel
    · exact part2224
  · apply takeCell
    · decide +kernel
    · exact part2225
  · apply takeCell
    · decide +kernel
    · exact part2226
  · apply takeCell
    · decide +kernel
    · exact part2227
  · apply takeCell
    · decide +kernel
    · exact part2228
  · apply takeCell
    · decide +kernel
    · exact part2229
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
  · apply takeCell
    · decide +kernel
    · exact part2238
  · apply takeCell
    · decide +kernel
    · exact part2239
  · apply takeCell
    · decide +kernel
    · exact part2240
  · decide +kernel

theorem part2270 : scan (.fork 59 deck) 1 7 6 f2270 3 956 659 = true := by decide +kernel
theorem part43149 : scan (.fork 59 deck) 1 7 5 f43149 4 1056 6600 = true := by decide +kernel
theorem part43150 : scan (.fork 59 deck) 1 7 5 f43150 4 2056 6601 = true := by decide +kernel
theorem part43151 : scan (.fork 59 deck) 1 7 5 f43151 4 3056 6602 = true := by decide +kernel
theorem part43152 : scan (.fork 59 deck) 1 7 5 f43152 4 4056 6603 = true := by decide +kernel
theorem part43153 : scan (.fork 59 deck) 1 7 5 f43153 4 5056 6604 = true := by decide +kernel
theorem part43154 : scan (.fork 59 deck) 1 7 5 f43154 4 6056 6605 = true := by decide +kernel
theorem part43156 : scan (.fork 59 deck) 1 7 5 f43156 4 8056 6607 = true := by decide +kernel
theorem part43157 : scan (.fork 59 deck) 1 7 5 f43157 4 9056 6608 = true := by decide +kernel
theorem part43158 : scan (.fork 59 deck) 1 7 5 f43158 4 10056 6609 = true := by decide +kernel
theorem part43159 : scan (.fork 59 deck) 1 7 5 f43159 4 11056 6610 = true := by decide +kernel
theorem part2271 : scan (.fork 59 deck) 1 7 6 f2271 3 1056 660 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part43149
  · apply takeCell
    · decide +kernel
    · exact part43150
  · apply takeCell
    · decide +kernel
    · exact part43151
  · apply takeCell
    · decide +kernel
    · exact part43152
  · apply takeCell
    · decide +kernel
    · exact part43153
  · apply takeCell
    · decide +kernel
    · exact part43154
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43156
  · apply takeCell
    · decide +kernel
    · exact part43157
  · apply takeCell
    · decide +kernel
    · exact part43158
  · apply takeCell
    · decide +kernel
    · exact part43159
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43170 : scan (.fork 59 deck) 1 7 5 f43170 4 3156 6612 = true := by decide +kernel
theorem part43173 : scan (.fork 59 deck) 1 7 5 f43173 4 6156 6615 = true := by decide +kernel
theorem part43174 : scan (.fork 59 deck) 1 7 5 f43174 4 7156 6616 = true := by decide +kernel
theorem part43175 : scan (.fork 59 deck) 1 7 5 f43175 4 8156 6617 = true := by decide +kernel
theorem part43177 : scan (.fork 59 deck) 1 7 5 f43177 4 10156 6619 = true := by decide +kernel
theorem part43178 : scan (.fork 59 deck) 1 7 5 f43178 4 11156 6620 = true := by decide +kernel
theorem part43179 : scan (.fork 59 deck) 1 7 5 f43179 4 12156 6621 = true := by decide +kernel
theorem part2272 : scan (.fork 59 deck) 1 7 6 f2272 3 1156 661 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43170
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43173
  · apply takeCell
    · decide +kernel
    · exact part43174
  · apply takeCell
    · decide +kernel
    · exact part43175
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43177
  · apply takeCell
    · decide +kernel
    · exact part43178
  · apply takeCell
    · decide +kernel
    · exact part43179
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43189 : scan (.fork 59 deck) 1 7 5 f43189 4 3256 6622 = true := by decide +kernel
theorem part43190 : scan (.fork 59 deck) 1 7 5 f43190 4 4256 6623 = true := by decide +kernel
theorem part43191 : scan (.fork 59 deck) 1 7 5 f43191 4 5256 6624 = true := by decide +kernel
theorem part43192 : scan (.fork 59 deck) 1 7 5 f43192 4 6256 6625 = true := by decide +kernel
theorem part43193 : scan (.fork 59 deck) 1 7 5 f43193 4 7256 6626 = true := by decide +kernel
theorem part43195 : scan (.fork 59 deck) 1 7 5 f43195 4 9256 6628 = true := by decide +kernel
theorem part43196 : scan (.fork 59 deck) 1 7 5 f43196 4 10256 6629 = true := by decide +kernel
theorem part43197 : scan (.fork 59 deck) 1 7 5 f43197 4 11256 6630 = true := by decide +kernel
theorem part43198 : scan (.fork 59 deck) 1 7 5 f43198 4 12256 6631 = true := by decide +kernel
theorem part43199 : scan (.fork 59 deck) 1 7 5 f43199 4 13256 6632 = true := by decide +kernel
theorem part2273 : scan (.fork 59 deck) 1 7 6 f2273 3 1256 662 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43189
  · apply takeCell
    · decide +kernel
    · exact part43190
  · apply takeCell
    · decide +kernel
    · exact part43191
  · apply takeCell
    · decide +kernel
    · exact part43192
  · apply takeCell
    · decide +kernel
    · exact part43193
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43195
  · apply takeCell
    · decide +kernel
    · exact part43196
  · apply takeCell
    · decide +kernel
    · exact part43197
  · apply takeCell
    · decide +kernel
    · exact part43198
  · apply takeCell
    · decide +kernel
    · exact part43199
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43210 : scan (.fork 59 deck) 1 7 5 f43210 4 5356 6634 = true := by decide +kernel
theorem part43211 : scan (.fork 59 deck) 1 7 5 f43211 4 6356 6635 = true := by decide +kernel
theorem part43212 : scan (.fork 59 deck) 1 7 5 f43212 4 7356 6636 = true := by decide +kernel
theorem part43213 : scan (.fork 59 deck) 1 7 5 f43213 4 8356 6637 = true := by decide +kernel
theorem part43214 : scan (.fork 59 deck) 1 7 5 f43214 4 9356 6638 = true := by decide +kernel
theorem part43215 : scan (.fork 59 deck) 1 7 5 f43215 4 10356 6639 = true := by decide +kernel
theorem part43216 : scan (.fork 59 deck) 1 7 5 f43216 4 11356 6640 = true := by decide +kernel
theorem part43217 : scan (.fork 59 deck) 1 7 5 f43217 4 12356 6641 = true := by decide +kernel
theorem part2274 : scan (.fork 59 deck) 1 7 6 f2274 3 1356 663 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43210
  · apply takeCell
    · decide +kernel
    · exact part43211
  · apply takeCell
    · decide +kernel
    · exact part43212
  · apply takeCell
    · decide +kernel
    · exact part43213
  · apply takeCell
    · decide +kernel
    · exact part43214
  · apply takeCell
    · decide +kernel
    · exact part43215
  · apply takeCell
    · decide +kernel
    · exact part43216
  · apply takeCell
    · decide +kernel
    · exact part43217
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43231 : scan (.fork 59 deck) 1 7 5 f43231 4 7456 6646 = true := by decide +kernel
theorem part43232 : scan (.fork 59 deck) 1 7 5 f43232 4 8456 6647 = true := by decide +kernel
theorem part43233 : scan (.fork 59 deck) 1 7 5 f43233 4 9456 6648 = true := by decide +kernel
theorem part43234 : scan (.fork 59 deck) 1 7 5 f43234 4 10456 6649 = true := by decide +kernel
theorem part43235 : scan (.fork 59 deck) 1 7 5 f43235 4 11456 6650 = true := by decide +kernel
theorem part43236 : scan (.fork 59 deck) 1 7 5 f43236 4 12456 6651 = true := by decide +kernel
theorem part43237 : scan (.fork 59 deck) 1 7 5 f43237 4 13456 6652 = true := by decide +kernel
theorem part43239 : scan (.fork 59 deck) 1 7 5 f43239 4 15456 6654 = true := by decide +kernel
theorem part2275 : scan (.fork 59 deck) 1 7 6 f2275 3 1456 664 = true := by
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
    · exact part43231
  · apply takeCell
    · decide +kernel
    · exact part43232
  · apply takeCell
    · decide +kernel
    · exact part43233
  · apply takeCell
    · decide +kernel
    · exact part43234
  · apply takeCell
    · decide +kernel
    · exact part43235
  · apply takeCell
    · decide +kernel
    · exact part43236
  · apply takeCell
    · decide +kernel
    · exact part43237
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43239
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43251 : scan (.fork 59 deck) 1 7 5 f43251 4 8556 6657 = true := by decide +kernel
theorem part43253 : scan (.fork 59 deck) 1 7 5 f43253 4 10556 6659 = true := by decide +kernel
theorem part43257 : scan (.fork 59 deck) 1 7 5 f43257 4 14556 6663 = true := by decide +kernel
theorem part43258 : scan (.fork 59 deck) 1 7 5 f43258 4 15556 6664 = true := by decide +kernel
theorem part43259 : scan (.fork 59 deck) 1 7 5 f43259 4 16556 6665 = true := by decide +kernel
theorem part2276 : scan (.fork 59 deck) 1 7 6 f2276 3 1556 665 = true := by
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
    · exact part43251
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43253
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43257
  · apply takeCell
    · decide +kernel
    · exact part43258
  · apply takeCell
    · decide +kernel
    · exact part43259
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43269 : scan (.fork 59 deck) 1 7 5 f43269 4 7656 6666 = true := by decide +kernel
theorem part43270 : scan (.fork 59 deck) 1 7 5 f43270 4 8656 6667 = true := by decide +kernel
theorem part43271 : scan (.fork 59 deck) 1 7 5 f43271 4 9656 6668 = true := by decide +kernel
theorem part43272 : scan (.fork 59 deck) 1 7 5 f43272 4 10656 6669 = true := by decide +kernel
theorem part43273 : scan (.fork 59 deck) 1 7 5 f43273 4 11656 6670 = true := by decide +kernel
theorem part43274 : scan (.fork 59 deck) 1 7 5 f43274 4 12656 6671 = true := by decide +kernel
theorem part43275 : scan (.fork 59 deck) 1 7 5 f43275 4 13656 6672 = true := by decide +kernel
theorem part43277 : scan (.fork 59 deck) 1 7 5 f43277 4 15656 6674 = true := by decide +kernel
theorem part2277 : scan (.fork 59 deck) 1 7 6 f2277 3 1656 666 = true := by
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
    · exact part43269
  · apply takeCell
    · decide +kernel
    · exact part43270
  · apply takeCell
    · decide +kernel
    · exact part43271
  · apply takeCell
    · decide +kernel
    · exact part43272
  · apply takeCell
    · decide +kernel
    · exact part43273
  · apply takeCell
    · decide +kernel
    · exact part43274
  · apply takeCell
    · decide +kernel
    · exact part43275
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43277
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43292 : scan (.fork 59 deck) 1 7 5 f43292 4 11756 6680 = true := by decide +kernel
theorem part43293 : scan (.fork 59 deck) 1 7 5 f43293 4 12756 6681 = true := by decide +kernel
theorem part43295 : scan (.fork 59 deck) 1 7 5 f43295 4 14756 6683 = true := by decide +kernel
theorem part43296 : scan (.fork 59 deck) 1 7 5 f43296 4 15756 6684 = true := by decide +kernel
theorem part43297 : scan (.fork 59 deck) 1 7 5 f43297 4 16756 6685 = true := by decide +kernel
theorem part43299 : scan (.fork 59 deck) 1 7 5 f43299 4 18756 6687 = true := by decide +kernel
theorem part2278 : scan (.fork 59 deck) 1 7 6 f2278 3 1756 667 = true := by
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
    · exact part43292
  · apply takeCell
    · decide +kernel
    · exact part43293
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43295
  · apply takeCell
    · decide +kernel
    · exact part43296
  · apply takeCell
    · decide +kernel
    · exact part43297
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43299
  · decide +kernel

theorem part43310 : scan (.fork 59 deck) 1 7 5 f43310 4 10856 6689 = true := by decide +kernel
theorem part43311 : scan (.fork 59 deck) 1 7 5 f43311 4 11856 6690 = true := by decide +kernel
theorem part43312 : scan (.fork 59 deck) 1 7 5 f43312 4 12856 6691 = true := by decide +kernel
theorem part43317 : scan (.fork 59 deck) 1 7 5 f43317 4 17856 6696 = true := by decide +kernel
theorem part2279 : scan (.fork 59 deck) 1 7 6 f2279 3 1856 668 = true := by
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
    · exact part43310
  · apply takeCell
    · decide +kernel
    · exact part43311
  · apply takeCell
    · decide +kernel
    · exact part43312
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43317
  · decide +kernel
  · decide +kernel

theorem part119 : scan (.fork 59 deck) 1 7 7 f119 2 56 65 = true := by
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

theorem part2280 : scan (.fork 59 deck) 1 7 6 f2280 3 66 660 = true := by decide +kernel
theorem part43340 : scan (.fork 59 deck) 1 7 5 f43340 4 1166 6611 = true := by decide +kernel
theorem part43341 : scan (.fork 59 deck) 1 7 5 f43341 4 2166 6612 = true := by decide +kernel
theorem part43342 : scan (.fork 59 deck) 1 7 5 f43342 4 3166 6613 = true := by decide +kernel
theorem part43343 : scan (.fork 59 deck) 1 7 5 f43343 4 4166 6614 = true := by decide +kernel
theorem part43344 : scan (.fork 59 deck) 1 7 5 f43344 4 5166 6615 = true := by decide +kernel
theorem part43345 : scan (.fork 59 deck) 1 7 5 f43345 4 6166 6616 = true := by decide +kernel
theorem part43346 : scan (.fork 59 deck) 1 7 5 f43346 4 7166 6617 = true := by decide +kernel
theorem part2281 : scan (.fork 59 deck) 1 7 6 f2281 3 166 661 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43340
  · apply takeCell
    · decide +kernel
    · exact part43341
  · apply takeCell
    · decide +kernel
    · exact part43342
  · apply takeCell
    · decide +kernel
    · exact part43343
  · apply takeCell
    · decide +kernel
    · exact part43344
  · apply takeCell
    · decide +kernel
    · exact part43345
  · apply takeCell
    · decide +kernel
    · exact part43346
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43359 : scan (.fork 59 deck) 1 7 5 f43359 4 1266 6621 = true := by decide +kernel
theorem part43360 : scan (.fork 59 deck) 1 7 5 f43360 4 2266 6622 = true := by decide +kernel
theorem part43364 : scan (.fork 59 deck) 1 7 5 f43364 4 6266 6626 = true := by decide +kernel
theorem part43367 : scan (.fork 59 deck) 1 7 5 f43367 4 9266 6629 = true := by decide +kernel
theorem part43368 : scan (.fork 59 deck) 1 7 5 f43368 4 10266 6630 = true := by decide +kernel
theorem part43369 : scan (.fork 59 deck) 1 7 5 f43369 4 11266 6631 = true := by decide +kernel
theorem part2282 : scan (.fork 59 deck) 1 7 6 f2282 3 266 662 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43359
  · apply takeCell
    · decide +kernel
    · exact part43360
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43364
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43367
  · apply takeCell
    · decide +kernel
    · exact part43368
  · apply takeCell
    · decide +kernel
    · exact part43369
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43379 : scan (.fork 59 deck) 1 7 5 f43379 4 2366 6632 = true := by decide +kernel
theorem part43380 : scan (.fork 59 deck) 1 7 5 f43380 4 3366 6633 = true := by decide +kernel
theorem part824241 : scan (.fork 59 deck) 1 7 4 f824241 5 24366 66342 = true := by decide +kernel
theorem part824242 : scan (.fork 59 deck) 1 7 4 f824242 5 34366 66343 = true := by decide +kernel
theorem part824243 : scan (.fork 59 deck) 1 7 4 f824243 5 44366 66344 = true := by decide +kernel
theorem part824244 : scan (.fork 59 deck) 1 7 4 f824244 5 54366 66345 = true := by decide +kernel
theorem part824245 : scan (.fork 59 deck) 1 7 4 f824245 5 64366 66346 = true := by decide +kernel
theorem part824247 : scan (.fork 59 deck) 1 7 4 f824247 5 84366 66348 = true := by decide +kernel
theorem part824250 : scan (.fork 59 deck) 1 7 4 f824250 5 114366 66351 = true := by decide +kernel
theorem part43381 : scan (.fork 59 deck) 1 7 5 f43381 4 4366 6634 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824241
  · apply takeCell
    · decide +kernel
    · exact part824242
  · apply takeCell
    · decide +kernel
    · exact part824243
  · apply takeCell
    · decide +kernel
    · exact part824244
  · apply takeCell
    · decide +kernel
    · exact part824245
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824247
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824250
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43382 : scan (.fork 59 deck) 1 7 5 f43382 4 5366 6635 = true := by decide +kernel
theorem part824280 : scan (.fork 59 deck) 1 7 4 f824280 5 36366 66363 = true := by decide +kernel
theorem part824281 : scan (.fork 59 deck) 1 7 4 f824281 5 46366 66364 = true := by decide +kernel
theorem part824282 : scan (.fork 59 deck) 1 7 4 f824282 5 56366 66365 = true := by decide +kernel
theorem part824283 : scan (.fork 59 deck) 1 7 4 f824283 5 66366 66366 = true := by decide +kernel
theorem part824284 : scan (.fork 59 deck) 1 7 4 f824284 5 76366 66367 = true := by decide +kernel
theorem part824286 : scan (.fork 59 deck) 1 7 4 f824286 5 96366 66369 = true := by decide +kernel
theorem part824288 : scan (.fork 59 deck) 1 7 4 f824288 5 116366 66371 = true := by decide +kernel
theorem part43383 : scan (.fork 59 deck) 1 7 5 f43383 4 6366 6636 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824280
  · apply takeCell
    · decide +kernel
    · exact part824281
  · apply takeCell
    · decide +kernel
    · exact part824282
  · apply takeCell
    · decide +kernel
    · exact part824283
  · apply takeCell
    · decide +kernel
    · exact part824284
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824286
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824288
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part824300 : scan (.fork 59 deck) 1 7 4 f824300 5 47366 66374 = true := by decide +kernel
theorem part824303 : scan (.fork 59 deck) 1 7 4 f824303 5 77366 66377 = true := by decide +kernel
theorem part824304 : scan (.fork 59 deck) 1 7 4 f824304 5 87366 66378 = true := by decide +kernel
theorem part824308 : scan (.fork 59 deck) 1 7 4 f824308 5 127366 66382 = true := by decide +kernel
theorem part43384 : scan (.fork 59 deck) 1 7 5 f43384 4 7366 6637 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824300
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824303
  · apply takeCell
    · decide +kernel
    · exact part824304
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824308
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part824321 : scan (.fork 59 deck) 1 7 4 f824321 5 68366 66386 = true := by decide +kernel
theorem part824322 : scan (.fork 59 deck) 1 7 4 f824322 5 78366 66387 = true := by decide +kernel
theorem part824323 : scan (.fork 59 deck) 1 7 4 f824323 5 88366 66388 = true := by decide +kernel
theorem part824324 : scan (.fork 59 deck) 1 7 4 f824324 5 98366 66389 = true := by decide +kernel
theorem part824325 : scan (.fork 59 deck) 1 7 4 f824325 5 108366 66390 = true := by decide +kernel
theorem part824328 : scan (.fork 59 deck) 1 7 4 f824328 5 138366 66393 = true := by decide +kernel
theorem part824330 : scan (.fork 59 deck) 1 7 4 f824330 5 158366 66395 = true := by decide +kernel
theorem part43385 : scan (.fork 59 deck) 1 7 5 f43385 4 8366 6638 = true := by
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
    · exact part824321
  · apply takeCell
    · decide +kernel
    · exact part824322
  · apply takeCell
    · decide +kernel
    · exact part824323
  · apply takeCell
    · decide +kernel
    · exact part824324
  · apply takeCell
    · decide +kernel
    · exact part824325
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824328
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part824330
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43386 : scan (.fork 59 deck) 1 7 5 f43386 4 9366 6639 = true := by decide +kernel
theorem part43388 : scan (.fork 59 deck) 1 7 5 f43388 4 11366 6641 = true := by decide +kernel
theorem part2283 : scan (.fork 59 deck) 1 7 6 f2283 3 366 663 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43379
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

theorem part2284 : scan (.fork 59 deck) 1 7 6 f2284 3 466 664 = true := by decide +kernel
theorem part43420 : scan (.fork 59 deck) 1 7 5 f43420 4 5566 6655 = true := by decide +kernel
theorem part43421 : scan (.fork 59 deck) 1 7 5 f43421 4 6566 6656 = true := by decide +kernel
theorem part43422 : scan (.fork 59 deck) 1 7 5 f43422 4 7566 6657 = true := by decide +kernel
theorem part43423 : scan (.fork 59 deck) 1 7 5 f43423 4 8566 6658 = true := by decide +kernel
theorem part43424 : scan (.fork 59 deck) 1 7 5 f43424 4 9566 6659 = true := by decide +kernel
theorem part43425 : scan (.fork 59 deck) 1 7 5 f43425 4 10566 6660 = true := by decide +kernel
theorem part43426 : scan (.fork 59 deck) 1 7 5 f43426 4 11566 6661 = true := by decide +kernel
theorem part43427 : scan (.fork 59 deck) 1 7 5 f43427 4 12566 6662 = true := by decide +kernel
theorem part43429 : scan (.fork 59 deck) 1 7 5 f43429 4 14566 6664 = true := by decide +kernel
theorem part2285 : scan (.fork 59 deck) 1 7 6 f2285 3 566 665 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43420
  · apply takeCell
    · decide +kernel
    · exact part43421
  · apply takeCell
    · decide +kernel
    · exact part43422
  · apply takeCell
    · decide +kernel
    · exact part43423
  · apply takeCell
    · decide +kernel
    · exact part43424
  · apply takeCell
    · decide +kernel
    · exact part43425
  · apply takeCell
    · decide +kernel
    · exact part43426
  · apply takeCell
    · decide +kernel
    · exact part43427
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43429
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43440 : scan (.fork 59 deck) 1 7 5 f43440 4 6666 6666 = true := by decide +kernel
theorem part43441 : scan (.fork 59 deck) 1 7 5 f43441 4 7666 6667 = true := by decide +kernel
theorem part43442 : scan (.fork 59 deck) 1 7 5 f43442 4 8666 6668 = true := by decide +kernel
theorem part43443 : scan (.fork 59 deck) 1 7 5 f43443 4 9666 6669 = true := by decide +kernel
theorem part43448 : scan (.fork 59 deck) 1 7 5 f43448 4 14666 6674 = true := by decide +kernel
theorem part43450 : scan (.fork 59 deck) 1 7 5 f43450 4 16666 6676 = true := by decide +kernel
theorem part2286 : scan (.fork 59 deck) 1 7 6 f2286 3 666 666 = true := by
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
    · exact part43440
  · apply takeCell
    · decide +kernel
    · exact part43441
  · apply takeCell
    · decide +kernel
    · exact part43442
  · apply takeCell
    · decide +kernel
    · exact part43443
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43448
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43450
  · decide +kernel
  · decide +kernel

theorem part43460 : scan (.fork 59 deck) 1 7 5 f43460 4 7766 6677 = true := by decide +kernel
theorem part43463 : scan (.fork 59 deck) 1 7 5 f43463 4 10766 6680 = true := by decide +kernel
theorem part43464 : scan (.fork 59 deck) 1 7 5 f43464 4 11766 6681 = true := by decide +kernel
theorem part43466 : scan (.fork 59 deck) 1 7 5 f43466 4 13766 6683 = true := by decide +kernel
theorem part43467 : scan (.fork 59 deck) 1 7 5 f43467 4 14766 6684 = true := by decide +kernel
theorem part43468 : scan (.fork 59 deck) 1 7 5 f43468 4 15766 6685 = true := by decide +kernel
theorem part43469 : scan (.fork 59 deck) 1 7 5 f43469 4 16766 6686 = true := by decide +kernel
theorem part2287 : scan (.fork 59 deck) 1 7 6 f2287 3 766 667 = true := by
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
    · exact part43460
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43463
  · apply takeCell
    · decide +kernel
    · exact part43464
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43466
  · apply takeCell
    · decide +kernel
    · exact part43467
  · apply takeCell
    · decide +kernel
    · exact part43468
  · apply takeCell
    · decide +kernel
    · exact part43469
  · decide +kernel
  · decide +kernel

theorem part2288 : scan (.fork 59 deck) 1 7 6 f2288 3 866 668 = true := by decide +kernel
theorem part2289 : scan (.fork 59 deck) 1 7 6 f2289 3 966 669 = true := by decide +kernel
theorem part2290 : scan (.fork 59 deck) 1 7 6 f2290 3 1066 670 = true := by decide +kernel
theorem part120 : scan (.fork 59 deck) 1 7 7 f120 2 66 66 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part2288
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

theorem part2299 : scan (.fork 59 deck) 1 7 6 f2299 3 76 670 = true := by decide +kernel
theorem part43700 : scan (.fork 59 deck) 1 7 5 f43700 4 176 6710 = true := by decide +kernel
theorem part43701 : scan (.fork 59 deck) 1 7 5 f43701 4 1176 6711 = true := by decide +kernel
theorem part43702 : scan (.fork 59 deck) 1 7 5 f43702 4 2176 6712 = true := by decide +kernel
theorem part43704 : scan (.fork 59 deck) 1 7 5 f43704 4 4176 6714 = true := by decide +kernel
theorem part43705 : scan (.fork 59 deck) 1 7 5 f43705 4 5176 6715 = true := by decide +kernel
theorem part43707 : scan (.fork 59 deck) 1 7 5 f43707 4 7176 6717 = true := by decide +kernel
theorem part2300 : scan (.fork 59 deck) 1 7 6 f2300 3 176 671 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part43700
  · apply takeCell
    · decide +kernel
    · exact part43701
  · apply takeCell
    · decide +kernel
    · exact part43702
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43704
  · apply takeCell
    · decide +kernel
    · exact part43705
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43707
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2302 : scan (.fork 59 deck) 1 7 6 f2302 3 376 673 = true := by decide +kernel
theorem part2303 : scan (.fork 59 deck) 1 7 6 f2303 3 476 674 = true := by decide +kernel
theorem part2304 : scan (.fork 59 deck) 1 7 6 f2304 3 576 675 = true := by decide +kernel
theorem part2306 : scan (.fork 59 deck) 1 7 6 f2306 3 776 677 = true := by decide +kernel
theorem part832962 : scan (.fork 59 deck) 1 7 4 f832962 5 27876 67872 = true := by decide +kernel
theorem part832963 : scan (.fork 59 deck) 1 7 4 f832963 5 37876 67873 = true := by decide +kernel
theorem part43840 : scan (.fork 59 deck) 1 7 5 f43840 4 7876 6787 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part832962
  · apply takeCell
    · decide +kernel
    · exact part832963
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43844 : scan (.fork 59 deck) 1 7 5 f43844 4 11876 6791 = true := by decide +kernel
theorem part43845 : scan (.fork 59 deck) 1 7 5 f43845 4 12876 6792 = true := by decide +kernel
theorem part43846 : scan (.fork 59 deck) 1 7 5 f43846 4 13876 6793 = true := by decide +kernel
theorem part43848 : scan (.fork 59 deck) 1 7 5 f43848 4 15876 6795 = true := by decide +kernel
theorem part2307 : scan (.fork 59 deck) 1 7 6 f2307 3 876 678 = true := by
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
    · exact part43840
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43844
  · apply takeCell
    · decide +kernel
    · exact part43845
  · apply takeCell
    · decide +kernel
    · exact part43846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43848
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part43860 : scan (.fork 59 deck) 1 7 5 f43860 4 8976 6798 = true := by decide +kernel
theorem part43861 : scan (.fork 59 deck) 1 7 5 f43861 4 9976 6799 = true := by decide +kernel
theorem part43862 : scan (.fork 59 deck) 1 7 5 f43862 4 10976 6800 = true := by decide +kernel
theorem part43864 : scan (.fork 59 deck) 1 7 5 f43864 4 12976 6802 = true := by decide +kernel
theorem part43865 : scan (.fork 59 deck) 1 7 5 f43865 4 13976 6803 = true := by decide +kernel
theorem part43866 : scan (.fork 59 deck) 1 7 5 f43866 4 14976 6804 = true := by decide +kernel
theorem part43867 : scan (.fork 59 deck) 1 7 5 f43867 4 15976 6805 = true := by decide +kernel
theorem part43868 : scan (.fork 59 deck) 1 7 5 f43868 4 16976 6806 = true := by decide +kernel
theorem part2308 : scan (.fork 59 deck) 1 7 6 f2308 3 976 679 = true := by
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
    · exact part43860
  · apply takeCell
    · decide +kernel
    · exact part43861
  · apply takeCell
    · decide +kernel
    · exact part43862
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part43864
  · apply takeCell
    · decide +kernel
    · exact part43865
  · apply takeCell
    · decide +kernel
    · exact part43866
  · apply takeCell
    · decide +kernel
    · exact part43867
  · apply takeCell
    · decide +kernel
    · exact part43868
  · decide +kernel
  · decide +kernel

theorem part2309 : scan (.fork 59 deck) 1 7 6 f2309 3 1076 680 = true := by decide +kernel
theorem part121 : scan (.fork 59 deck) 1 7 7 f121 2 76 67 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2299
  · apply takeCell
    · decide +kernel
    · exact part2300
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2302
  · apply takeCell
    · decide +kernel
    · exact part2303
  · apply takeCell
    · decide +kernel
    · exact part2304
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2306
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

theorem part2319 : scan (.fork 59 deck) 1 7 6 f2319 3 186 681 = true := by decide +kernel
theorem part837520 : scan (.fork 59 deck) 1 7 4 f837520 5 286 68200 = true := by decide +kernel
theorem part837521 : scan (.fork 59 deck) 1 7 4 f837521 5 10286 68201 = true := by decide +kernel
theorem part837525 : scan (.fork 59 deck) 1 7 4 f837525 5 50286 68205 = true := by decide +kernel
theorem part837526 : scan (.fork 59 deck) 1 7 4 f837526 5 60286 68206 = true := by decide +kernel
theorem part837527 : scan (.fork 59 deck) 1 7 4 f837527 5 70286 68207 = true := by decide +kernel
theorem part837529 : scan (.fork 59 deck) 1 7 4 f837529 5 90286 68209 = true := by decide +kernel
theorem part44080 : scan (.fork 59 deck) 1 7 5 f44080 4 286 6820 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part837520
  · apply takeCell
    · decide +kernel
    · exact part837521
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part837525
  · apply takeCell
    · decide +kernel
    · exact part837526
  · apply takeCell
    · decide +kernel
    · exact part837527
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part837529
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44082 : scan (.fork 59 deck) 1 7 5 f44082 4 2286 6822 = true := by decide +kernel
theorem part837581 : scan (.fork 59 deck) 1 7 4 f837581 5 43286 68234 = true := by decide +kernel
theorem part837587 : scan (.fork 59 deck) 1 7 4 f837587 5 103286 68240 = true := by decide +kernel
theorem part837588 : scan (.fork 59 deck) 1 7 4 f837588 5 113286 68241 = true := by decide +kernel
theorem part837589 : scan (.fork 59 deck) 1 7 4 f837589 5 123286 68242 = true := by decide +kernel
theorem part837590 : scan (.fork 59 deck) 1 7 4 f837590 5 133286 68243 = true := by decide +kernel
theorem part44083 : scan (.fork 59 deck) 1 7 5 f44083 4 3286 6823 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part837581
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part837587
  · apply takeCell
    · decide +kernel
    · exact part837588
  · apply takeCell
    · decide +kernel
    · exact part837589
  · apply takeCell
    · decide +kernel
    · exact part837590
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44084 : scan (.fork 59 deck) 1 7 5 f44084 4 4286 6824 = true := by decide +kernel
theorem part44085 : scan (.fork 59 deck) 1 7 5 f44085 4 5286 6825 = true := by decide +kernel
theorem part44086 : scan (.fork 59 deck) 1 7 5 f44086 4 6286 6826 = true := by decide +kernel
theorem part44087 : scan (.fork 59 deck) 1 7 5 f44087 4 7286 6827 = true := by decide +kernel
theorem part44088 : scan (.fork 59 deck) 1 7 5 f44088 4 8286 6828 = true := by decide +kernel
theorem part44089 : scan (.fork 59 deck) 1 7 5 f44089 4 9286 6829 = true := by decide +kernel
theorem part2320 : scan (.fork 59 deck) 1 7 6 f2320 3 286 682 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part44080
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44082
  · apply takeCell
    · decide +kernel
    · exact part44083
  · apply takeCell
    · decide +kernel
    · exact part44084
  · apply takeCell
    · decide +kernel
    · exact part44085
  · apply takeCell
    · decide +kernel
    · exact part44086
  · apply takeCell
    · decide +kernel
    · exact part44087
  · apply takeCell
    · decide +kernel
    · exact part44088
  · apply takeCell
    · decide +kernel
    · exact part44089
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44099 : scan (.fork 59 deck) 1 7 5 f44099 4 386 6830 = true := by decide +kernel
theorem part44100 : scan (.fork 59 deck) 1 7 5 f44100 4 1386 6831 = true := by decide +kernel
theorem part44101 : scan (.fork 59 deck) 1 7 5 f44101 4 2386 6832 = true := by decide +kernel
theorem part44102 : scan (.fork 59 deck) 1 7 5 f44102 4 3386 6833 = true := by decide +kernel
theorem part44103 : scan (.fork 59 deck) 1 7 5 f44103 4 4386 6834 = true := by decide +kernel
theorem part837980 : scan (.fork 59 deck) 1 7 4 f837980 5 45386 68354 = true := by decide +kernel
theorem part837981 : scan (.fork 59 deck) 1 7 4 f837981 5 55386 68355 = true := by decide +kernel
theorem part837982 : scan (.fork 59 deck) 1 7 4 f837982 5 65386 68356 = true := by decide +kernel
theorem part837984 : scan (.fork 59 deck) 1 7 4 f837984 5 85386 68358 = true := by decide +kernel
theorem part837985 : scan (.fork 59 deck) 1 7 4 f837985 5 95386 68359 = true := by decide +kernel
theorem part44104 : scan (.fork 59 deck) 1 7 5 f44104 4 5386 6835 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part837980
  · apply takeCell
    · decide +kernel
    · exact part837981
  · apply takeCell
    · decide +kernel
    · exact part837982
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part837984
  · apply takeCell
    · decide +kernel
    · exact part837985
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part838000 : scan (.fork 59 deck) 1 7 4 f838000 5 56386 68365 = true := by decide +kernel
theorem part838002 : scan (.fork 59 deck) 1 7 4 f838002 5 76386 68367 = true := by decide +kernel
theorem part838003 : scan (.fork 59 deck) 1 7 4 f838003 5 86386 68368 = true := by decide +kernel
theorem part838004 : scan (.fork 59 deck) 1 7 4 f838004 5 96386 68369 = true := by decide +kernel
theorem part44105 : scan (.fork 59 deck) 1 7 5 f44105 4 6386 6836 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part838000
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part838002
  · apply takeCell
    · decide +kernel
    · exact part838003
  · apply takeCell
    · decide +kernel
    · exact part838004
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part838020 : scan (.fork 59 deck) 1 7 4 f838020 5 67386 68376 = true := by decide +kernel
theorem part838021 : scan (.fork 59 deck) 1 7 4 f838021 5 77386 68377 = true := by decide +kernel
theorem part838022 : scan (.fork 59 deck) 1 7 4 f838022 5 87386 68378 = true := by decide +kernel
theorem part838026 : scan (.fork 59 deck) 1 7 4 f838026 5 127386 68382 = true := by decide +kernel
theorem part838028 : scan (.fork 59 deck) 1 7 4 f838028 5 147386 68384 = true := by decide +kernel
theorem part44106 : scan (.fork 59 deck) 1 7 5 f44106 4 7386 6837 = true := by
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
    · exact part838020
  · apply takeCell
    · decide +kernel
    · exact part838021
  · apply takeCell
    · decide +kernel
    · exact part838022
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part838026
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part838028
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44107 : scan (.fork 59 deck) 1 7 5 f44107 4 8386 6838 = true := by decide +kernel
theorem part44108 : scan (.fork 59 deck) 1 7 5 f44108 4 9386 6839 = true := by decide +kernel
theorem part44110 : scan (.fork 59 deck) 1 7 5 f44110 4 11386 6841 = true := by decide +kernel
theorem part2321 : scan (.fork 59 deck) 1 7 6 f2321 3 386 683 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part44099
  · apply takeCell
    · decide +kernel
    · exact part44100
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
  · apply takeCell
    · decide +kernel
    · exact part44108
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44110
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44120 : scan (.fork 59 deck) 1 7 5 f44120 4 2486 6842 = true := by decide +kernel
theorem part44122 : scan (.fork 59 deck) 1 7 5 f44122 4 4486 6844 = true := by decide +kernel
theorem part44124 : scan (.fork 59 deck) 1 7 5 f44124 4 6486 6846 = true := by decide +kernel
theorem part44126 : scan (.fork 59 deck) 1 7 5 f44126 4 8486 6848 = true := by decide +kernel
theorem part44127 : scan (.fork 59 deck) 1 7 5 f44127 4 9486 6849 = true := by decide +kernel
theorem part2322 : scan (.fork 59 deck) 1 7 6 f2322 3 486 684 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44120
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44122
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44124
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44126
  · apply takeCell
    · decide +kernel
    · exact part44127
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44140 : scan (.fork 59 deck) 1 7 5 f44140 4 3586 6853 = true := by decide +kernel
theorem part44141 : scan (.fork 59 deck) 1 7 5 f44141 4 4586 6854 = true := by decide +kernel
theorem part44142 : scan (.fork 59 deck) 1 7 5 f44142 4 5586 6855 = true := by decide +kernel
theorem part44143 : scan (.fork 59 deck) 1 7 5 f44143 4 6586 6856 = true := by decide +kernel
theorem part44144 : scan (.fork 59 deck) 1 7 5 f44144 4 7586 6857 = true := by decide +kernel
theorem part44145 : scan (.fork 59 deck) 1 7 5 f44145 4 8586 6858 = true := by decide +kernel
theorem part44146 : scan (.fork 59 deck) 1 7 5 f44146 4 9586 6859 = true := by decide +kernel
theorem part44147 : scan (.fork 59 deck) 1 7 5 f44147 4 10586 6860 = true := by decide +kernel
theorem part44148 : scan (.fork 59 deck) 1 7 5 f44148 4 11586 6861 = true := by decide +kernel
theorem part2323 : scan (.fork 59 deck) 1 7 6 f2323 3 586 685 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44140
  · apply takeCell
    · decide +kernel
    · exact part44141
  · apply takeCell
    · decide +kernel
    · exact part44142
  · apply takeCell
    · decide +kernel
    · exact part44143
  · apply takeCell
    · decide +kernel
    · exact part44144
  · apply takeCell
    · decide +kernel
    · exact part44145
  · apply takeCell
    · decide +kernel
    · exact part44146
  · apply takeCell
    · decide +kernel
    · exact part44147
  · apply takeCell
    · decide +kernel
    · exact part44148
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2324 : scan (.fork 59 deck) 1 7 6 f2324 3 686 686 = true := by decide +kernel
theorem part44180 : scan (.fork 59 deck) 1 7 5 f44180 4 5786 6875 = true := by decide +kernel
theorem part44181 : scan (.fork 59 deck) 1 7 5 f44181 4 6786 6876 = true := by decide +kernel
theorem part44182 : scan (.fork 59 deck) 1 7 5 f44182 4 7786 6877 = true := by decide +kernel
theorem part44183 : scan (.fork 59 deck) 1 7 5 f44183 4 8786 6878 = true := by decide +kernel
theorem part44184 : scan (.fork 59 deck) 1 7 5 f44184 4 9786 6879 = true := by decide +kernel
theorem part44185 : scan (.fork 59 deck) 1 7 5 f44185 4 10786 6880 = true := by decide +kernel
theorem part44186 : scan (.fork 59 deck) 1 7 5 f44186 4 11786 6881 = true := by decide +kernel
theorem part44187 : scan (.fork 59 deck) 1 7 5 f44187 4 12786 6882 = true := by decide +kernel
theorem part44188 : scan (.fork 59 deck) 1 7 5 f44188 4 13786 6883 = true := by decide +kernel
theorem part44189 : scan (.fork 59 deck) 1 7 5 f44189 4 14786 6884 = true := by decide +kernel
theorem part44190 : scan (.fork 59 deck) 1 7 5 f44190 4 15786 6885 = true := by decide +kernel
theorem part2325 : scan (.fork 59 deck) 1 7 6 f2325 3 786 687 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part44183
  · apply takeCell
    · decide +kernel
    · exact part44184
  · apply takeCell
    · decide +kernel
    · exact part44185
  · apply takeCell
    · decide +kernel
    · exact part44186
  · apply takeCell
    · decide +kernel
    · exact part44187
  · apply takeCell
    · decide +kernel
    · exact part44188
  · apply takeCell
    · decide +kernel
    · exact part44189
  · apply takeCell
    · decide +kernel
    · exact part44190
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44200 : scan (.fork 59 deck) 1 7 5 f44200 4 6886 6886 = true := by decide +kernel
theorem part44201 : scan (.fork 59 deck) 1 7 5 f44201 4 7886 6887 = true := by decide +kernel
theorem part44202 : scan (.fork 59 deck) 1 7 5 f44202 4 8886 6888 = true := by decide +kernel
theorem part44203 : scan (.fork 59 deck) 1 7 5 f44203 4 9886 6889 = true := by decide +kernel
theorem part44204 : scan (.fork 59 deck) 1 7 5 f44204 4 10886 6890 = true := by decide +kernel
theorem part44205 : scan (.fork 59 deck) 1 7 5 f44205 4 11886 6891 = true := by decide +kernel
theorem part44206 : scan (.fork 59 deck) 1 7 5 f44206 4 12886 6892 = true := by decide +kernel
theorem part44208 : scan (.fork 59 deck) 1 7 5 f44208 4 14886 6894 = true := by decide +kernel
theorem part44209 : scan (.fork 59 deck) 1 7 5 f44209 4 15886 6895 = true := by decide +kernel
theorem part2326 : scan (.fork 59 deck) 1 7 6 f2326 3 886 688 = true := by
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
    · exact part44200
  · apply takeCell
    · decide +kernel
    · exact part44201
  · apply takeCell
    · decide +kernel
    · exact part44202
  · apply takeCell
    · decide +kernel
    · exact part44203
  · apply takeCell
    · decide +kernel
    · exact part44204
  · apply takeCell
    · decide +kernel
    · exact part44205
  · apply takeCell
    · decide +kernel
    · exact part44206
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44208
  · apply takeCell
    · decide +kernel
    · exact part44209
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44221 : scan (.fork 59 deck) 1 7 5 f44221 4 8986 6898 = true := by decide +kernel
theorem part44222 : scan (.fork 59 deck) 1 7 5 f44222 4 9986 6899 = true := by decide +kernel
theorem part44223 : scan (.fork 59 deck) 1 7 5 f44223 4 10986 6900 = true := by decide +kernel
theorem part44224 : scan (.fork 59 deck) 1 7 5 f44224 4 11986 6901 = true := by decide +kernel
theorem part44226 : scan (.fork 59 deck) 1 7 5 f44226 4 13986 6903 = true := by decide +kernel
theorem part44229 : scan (.fork 59 deck) 1 7 5 f44229 4 16986 6906 = true := by decide +kernel
theorem part44230 : scan (.fork 59 deck) 1 7 5 f44230 4 17986 6907 = true := by decide +kernel
theorem part2327 : scan (.fork 59 deck) 1 7 6 f2327 3 986 689 = true := by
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
    · exact part44221
  · apply takeCell
    · decide +kernel
    · exact part44222
  · apply takeCell
    · decide +kernel
    · exact part44223
  · apply takeCell
    · decide +kernel
    · exact part44224
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44226
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44229
  · apply takeCell
    · decide +kernel
    · exact part44230
  · decide +kernel

theorem part2328 : scan (.fork 59 deck) 1 7 6 f2328 3 1086 690 = true := by decide +kernel
theorem part2329 : scan (.fork 59 deck) 1 7 6 f2329 3 1186 691 = true := by decide +kernel
theorem part2330 : scan (.fork 59 deck) 1 7 6 f2330 3 1286 692 = true := by decide +kernel
theorem part2335 : scan (.fork 59 deck) 1 7 6 f2335 3 1786 697 = true := by decide +kernel
theorem part122 : scan (.fork 59 deck) 1 7 7 f122 2 86 68 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2319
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
  · apply takeCell
    · decide +kernel
    · exact part2330
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2335
  · decide +kernel

theorem part44454 : scan (.fork 59 deck) 1 7 5 f44454 4 13296 6933 = true := by decide +kernel
theorem part44456 : scan (.fork 59 deck) 1 7 5 f44456 4 15296 6935 = true := by decide +kernel
theorem part44457 : scan (.fork 59 deck) 1 7 5 f44457 4 16296 6936 = true := by decide +kernel
theorem part44458 : scan (.fork 59 deck) 1 7 5 f44458 4 17296 6937 = true := by decide +kernel
theorem part2339 : scan (.fork 59 deck) 1 7 6 f2339 3 296 692 = true := by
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
    · exact part44454
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44456
  · apply takeCell
    · decide +kernel
    · exact part44457
  · apply takeCell
    · decide +kernel
    · exact part44458
  · decide +kernel

theorem part44460 : scan (.fork 59 deck) 1 7 5 f44460 4 396 6930 = true := by decide +kernel
theorem part44461 : scan (.fork 59 deck) 1 7 5 f44461 4 1396 6931 = true := by decide +kernel
theorem part44462 : scan (.fork 59 deck) 1 7 5 f44462 4 2396 6932 = true := by decide +kernel
theorem part844800 : scan (.fork 59 deck) 1 7 4 f844800 5 33396 69333 = true := by decide +kernel
theorem part844801 : scan (.fork 59 deck) 1 7 4 f844801 5 43396 69334 = true := by decide +kernel
theorem part844802 : scan (.fork 59 deck) 1 7 4 f844802 5 53396 69335 = true := by decide +kernel
theorem part844803 : scan (.fork 59 deck) 1 7 4 f844803 5 63396 69336 = true := by decide +kernel
theorem part44463 : scan (.fork 59 deck) 1 7 5 f44463 4 3396 6933 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part844800
  · apply takeCell
    · decide +kernel
    · exact part844801
  · apply takeCell
    · decide +kernel
    · exact part844802
  · apply takeCell
    · decide +kernel
    · exact part844803
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44464 : scan (.fork 59 deck) 1 7 5 f44464 4 4396 6934 = true := by decide +kernel
theorem part44465 : scan (.fork 59 deck) 1 7 5 f44465 4 5396 6935 = true := by decide +kernel
theorem part44466 : scan (.fork 59 deck) 1 7 5 f44466 4 6396 6936 = true := by decide +kernel
theorem part44467 : scan (.fork 59 deck) 1 7 5 f44467 4 7396 6937 = true := by decide +kernel
theorem part44468 : scan (.fork 59 deck) 1 7 5 f44468 4 8396 6938 = true := by decide +kernel
theorem part44469 : scan (.fork 59 deck) 1 7 5 f44469 4 9396 6939 = true := by decide +kernel
theorem part2340 : scan (.fork 59 deck) 1 7 6 f2340 3 396 693 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part44460
  · apply takeCell
    · decide +kernel
    · exact part44461
  · apply takeCell
    · decide +kernel
    · exact part44462
  · apply takeCell
    · decide +kernel
    · exact part44463
  · apply takeCell
    · decide +kernel
    · exact part44464
  · apply takeCell
    · decide +kernel
    · exact part44465
  · apply takeCell
    · decide +kernel
    · exact part44466
  · apply takeCell
    · decide +kernel
    · exact part44467
  · apply takeCell
    · decide +kernel
    · exact part44468
  · apply takeCell
    · decide +kernel
    · exact part44469
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2341 : scan (.fork 59 deck) 1 7 6 f2341 3 496 694 = true := by decide +kernel
theorem part2342 : scan (.fork 59 deck) 1 7 6 f2342 3 596 695 = true := by decide +kernel
theorem part44525 : scan (.fork 59 deck) 1 7 5 f44525 4 8696 6968 = true := by decide +kernel
theorem part44526 : scan (.fork 59 deck) 1 7 5 f44526 4 9696 6969 = true := by decide +kernel
theorem part44528 : scan (.fork 59 deck) 1 7 5 f44528 4 11696 6971 = true := by decide +kernel
theorem part44529 : scan (.fork 59 deck) 1 7 5 f44529 4 12696 6972 = true := by decide +kernel
theorem part2343 : scan (.fork 59 deck) 1 7 6 f2343 3 696 696 = true := by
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
    · exact part44525
  · apply takeCell
    · decide +kernel
    · exact part44526
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44528
  · apply takeCell
    · decide +kernel
    · exact part44529
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44540 : scan (.fork 59 deck) 1 7 5 f44540 4 4796 6974 = true := by decide +kernel
theorem part44541 : scan (.fork 59 deck) 1 7 5 f44541 4 5796 6975 = true := by decide +kernel
theorem part44542 : scan (.fork 59 deck) 1 7 5 f44542 4 6796 6976 = true := by decide +kernel
theorem part44543 : scan (.fork 59 deck) 1 7 5 f44543 4 7796 6977 = true := by decide +kernel
theorem part44544 : scan (.fork 59 deck) 1 7 5 f44544 4 8796 6978 = true := by decide +kernel
theorem part44545 : scan (.fork 59 deck) 1 7 5 f44545 4 9796 6979 = true := by decide +kernel
theorem part44546 : scan (.fork 59 deck) 1 7 5 f44546 4 10796 6980 = true := by decide +kernel
theorem part2344 : scan (.fork 59 deck) 1 7 6 f2344 3 796 697 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44540
  · apply takeCell
    · decide +kernel
    · exact part44541
  · apply takeCell
    · decide +kernel
    · exact part44542
  · apply takeCell
    · decide +kernel
    · exact part44543
  · apply takeCell
    · decide +kernel
    · exact part44544
  · apply takeCell
    · decide +kernel
    · exact part44545
  · apply takeCell
    · decide +kernel
    · exact part44546
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2345 : scan (.fork 59 deck) 1 7 6 f2345 3 896 698 = true := by decide +kernel
theorem part44580 : scan (.fork 59 deck) 1 7 5 f44580 4 6996 6996 = true := by decide +kernel
theorem part44581 : scan (.fork 59 deck) 1 7 5 f44581 4 7996 6997 = true := by decide +kernel
theorem part44582 : scan (.fork 59 deck) 1 7 5 f44582 4 8996 6998 = true := by decide +kernel
theorem part44583 : scan (.fork 59 deck) 1 7 5 f44583 4 9996 6999 = true := by decide +kernel
theorem part44585 : scan (.fork 59 deck) 1 7 5 f44585 4 11996 7001 = true := by decide +kernel
theorem part44588 : scan (.fork 59 deck) 1 7 5 f44588 4 14996 7004 = true := by decide +kernel
theorem part44589 : scan (.fork 59 deck) 1 7 5 f44589 4 15996 7005 = true := by decide +kernel
theorem part44590 : scan (.fork 59 deck) 1 7 5 f44590 4 16996 7006 = true := by decide +kernel
theorem part2346 : scan (.fork 59 deck) 1 7 6 f2346 3 996 699 = true := by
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
    · exact part44580
  · apply takeCell
    · decide +kernel
    · exact part44581
  · apply takeCell
    · decide +kernel
    · exact part44582
  · apply takeCell
    · decide +kernel
    · exact part44583
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44585
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44588
  · apply takeCell
    · decide +kernel
    · exact part44589
  · apply takeCell
    · decide +kernel
    · exact part44590
  · decide +kernel
  · decide +kernel

theorem part2349 : scan (.fork 59 deck) 1 7 6 f2349 3 1296 702 = true := by decide +kernel
theorem part123 : scan (.fork 59 deck) 1 7 7 f123 2 96 69 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part2341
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

theorem part44821 : scan (.fork 59 deck) 1 7 5 f44821 4 406 7030 = true := by decide +kernel
theorem part851682 : scan (.fork 59 deck) 1 7 4 f851682 5 74406 70347 = true := by decide +kernel
theorem part851683 : scan (.fork 59 deck) 1 7 4 f851683 5 84406 70348 = true := by decide +kernel
theorem part851684 : scan (.fork 59 deck) 1 7 4 f851684 5 94406 70349 = true := by decide +kernel
theorem part851687 : scan (.fork 59 deck) 1 7 4 f851687 5 124406 70352 = true := by decide +kernel
theorem part851688 : scan (.fork 59 deck) 1 7 4 f851688 5 134406 70353 = true := by decide +kernel
theorem part851689 : scan (.fork 59 deck) 1 7 4 f851689 5 144406 70354 = true := by decide +kernel
theorem part44825 : scan (.fork 59 deck) 1 7 5 f44825 4 4406 7034 = true := by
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
    · exact part851682
  · apply takeCell
    · decide +kernel
    · exact part851683
  · apply takeCell
    · decide +kernel
    · exact part851684
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part851687
  · apply takeCell
    · decide +kernel
    · exact part851688
  · apply takeCell
    · decide +kernel
    · exact part851689
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44826 : scan (.fork 59 deck) 1 7 5 f44826 4 5406 7035 = true := by decide +kernel
theorem part44830 : scan (.fork 59 deck) 1 7 5 f44830 4 9406 7039 = true := by decide +kernel
theorem part44834 : scan (.fork 59 deck) 1 7 5 f44834 4 13406 7043 = true := by decide +kernel
theorem part2359 : scan (.fork 59 deck) 1 7 6 f2359 3 406 703 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part44821
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44825
  · apply takeCell
    · decide +kernel
    · exact part44826
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44830
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44834
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44840 : scan (.fork 59 deck) 1 7 5 f44840 4 506 7040 = true := by decide +kernel
theorem part44842 : scan (.fork 59 deck) 1 7 5 f44842 4 2506 7042 = true := by decide +kernel
theorem part44844 : scan (.fork 59 deck) 1 7 5 f44844 4 4506 7044 = true := by decide +kernel
theorem part44845 : scan (.fork 59 deck) 1 7 5 f44845 4 5506 7045 = true := by decide +kernel
theorem part44846 : scan (.fork 59 deck) 1 7 5 f44846 4 6506 7046 = true := by decide +kernel
theorem part44848 : scan (.fork 59 deck) 1 7 5 f44848 4 8506 7048 = true := by decide +kernel
theorem part44849 : scan (.fork 59 deck) 1 7 5 f44849 4 9506 7049 = true := by decide +kernel
theorem part44850 : scan (.fork 59 deck) 1 7 5 f44850 4 10506 7050 = true := by decide +kernel
theorem part44851 : scan (.fork 59 deck) 1 7 5 f44851 4 11506 7051 = true := by decide +kernel
theorem part44852 : scan (.fork 59 deck) 1 7 5 f44852 4 12506 7052 = true := by decide +kernel
theorem part44853 : scan (.fork 59 deck) 1 7 5 f44853 4 13506 7053 = true := by decide +kernel
theorem part44855 : scan (.fork 59 deck) 1 7 5 f44855 4 15506 7055 = true := by decide +kernel
theorem part2360 : scan (.fork 59 deck) 1 7 6 f2360 3 506 704 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part44840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44842
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44844
  · apply takeCell
    · decide +kernel
    · exact part44845
  · apply takeCell
    · decide +kernel
    · exact part44846
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44848
  · apply takeCell
    · decide +kernel
    · exact part44849
  · apply takeCell
    · decide +kernel
    · exact part44850
  · apply takeCell
    · decide +kernel
    · exact part44851
  · apply takeCell
    · decide +kernel
    · exact part44852
  · apply takeCell
    · decide +kernel
    · exact part44853
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44855
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44859 : scan (.fork 59 deck) 1 7 5 f44859 4 606 7050 = true := by decide +kernel
theorem part44860 : scan (.fork 59 deck) 1 7 5 f44860 4 1606 7051 = true := by decide +kernel
theorem part44861 : scan (.fork 59 deck) 1 7 5 f44861 4 2606 7052 = true := by decide +kernel
theorem part44862 : scan (.fork 59 deck) 1 7 5 f44862 4 3606 7053 = true := by decide +kernel
theorem part44863 : scan (.fork 59 deck) 1 7 5 f44863 4 4606 7054 = true := by decide +kernel
theorem part44864 : scan (.fork 59 deck) 1 7 5 f44864 4 5606 7055 = true := by decide +kernel
theorem part44865 : scan (.fork 59 deck) 1 7 5 f44865 4 6606 7056 = true := by decide +kernel
theorem part44866 : scan (.fork 59 deck) 1 7 5 f44866 4 7606 7057 = true := by decide +kernel
theorem part44867 : scan (.fork 59 deck) 1 7 5 f44867 4 8606 7058 = true := by decide +kernel
theorem part44868 : scan (.fork 59 deck) 1 7 5 f44868 4 9606 7059 = true := by decide +kernel
theorem part44869 : scan (.fork 59 deck) 1 7 5 f44869 4 10606 7060 = true := by decide +kernel
theorem part44870 : scan (.fork 59 deck) 1 7 5 f44870 4 11606 7061 = true := by decide +kernel
theorem part2361 : scan (.fork 59 deck) 1 7 6 f2361 3 606 705 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part44859
  · apply takeCell
    · decide +kernel
    · exact part44860
  · apply takeCell
    · decide +kernel
    · exact part44861
  · apply takeCell
    · decide +kernel
    · exact part44862
  · apply takeCell
    · decide +kernel
    · exact part44863
  · apply takeCell
    · decide +kernel
    · exact part44864
  · apply takeCell
    · decide +kernel
    · exact part44865
  · apply takeCell
    · decide +kernel
    · exact part44866
  · apply takeCell
    · decide +kernel
    · exact part44867
  · apply takeCell
    · decide +kernel
    · exact part44868
  · apply takeCell
    · decide +kernel
    · exact part44869
  · apply takeCell
    · decide +kernel
    · exact part44870
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44880 : scan (.fork 59 deck) 1 7 5 f44880 4 2706 7062 = true := by decide +kernel
theorem part44882 : scan (.fork 59 deck) 1 7 5 f44882 4 4706 7064 = true := by decide +kernel
theorem part44883 : scan (.fork 59 deck) 1 7 5 f44883 4 5706 7065 = true := by decide +kernel
theorem part44884 : scan (.fork 59 deck) 1 7 5 f44884 4 6706 7066 = true := by decide +kernel
theorem part44886 : scan (.fork 59 deck) 1 7 5 f44886 4 8706 7068 = true := by decide +kernel
theorem part44888 : scan (.fork 59 deck) 1 7 5 f44888 4 10706 7070 = true := by decide +kernel
theorem part44889 : scan (.fork 59 deck) 1 7 5 f44889 4 11706 7071 = true := by decide +kernel
theorem part44894 : scan (.fork 59 deck) 1 7 5 f44894 4 16706 7076 = true := by decide +kernel
theorem part2362 : scan (.fork 59 deck) 1 7 6 f2362 3 706 706 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44882
  · apply takeCell
    · decide +kernel
    · exact part44883
  · apply takeCell
    · decide +kernel
    · exact part44884
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44886
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44888
  · apply takeCell
    · decide +kernel
    · exact part44889
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44894
  · decide +kernel
  · decide +kernel

theorem part44899 : scan (.fork 59 deck) 1 7 5 f44899 4 2806 7072 = true := by decide +kernel
theorem part44900 : scan (.fork 59 deck) 1 7 5 f44900 4 3806 7073 = true := by decide +kernel
theorem part44901 : scan (.fork 59 deck) 1 7 5 f44901 4 4806 7074 = true := by decide +kernel
theorem part44902 : scan (.fork 59 deck) 1 7 5 f44902 4 5806 7075 = true := by decide +kernel
theorem part44903 : scan (.fork 59 deck) 1 7 5 f44903 4 6806 7076 = true := by decide +kernel
theorem part44904 : scan (.fork 59 deck) 1 7 5 f44904 4 7806 7077 = true := by decide +kernel
theorem part44905 : scan (.fork 59 deck) 1 7 5 f44905 4 8806 7078 = true := by decide +kernel
theorem part44906 : scan (.fork 59 deck) 1 7 5 f44906 4 9806 7079 = true := by decide +kernel
theorem part44907 : scan (.fork 59 deck) 1 7 5 f44907 4 10806 7080 = true := by decide +kernel
theorem part44908 : scan (.fork 59 deck) 1 7 5 f44908 4 11806 7081 = true := by decide +kernel
theorem part44909 : scan (.fork 59 deck) 1 7 5 f44909 4 12806 7082 = true := by decide +kernel
theorem part2363 : scan (.fork 59 deck) 1 7 6 f2363 3 806 707 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44899
  · apply takeCell
    · decide +kernel
    · exact part44900
  · apply takeCell
    · decide +kernel
    · exact part44901
  · apply takeCell
    · decide +kernel
    · exact part44902
  · apply takeCell
    · decide +kernel
    · exact part44903
  · apply takeCell
    · decide +kernel
    · exact part44904
  · apply takeCell
    · decide +kernel
    · exact part44905
  · apply takeCell
    · decide +kernel
    · exact part44906
  · apply takeCell
    · decide +kernel
    · exact part44907
  · apply takeCell
    · decide +kernel
    · exact part44908
  · apply takeCell
    · decide +kernel
    · exact part44909
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44920 : scan (.fork 59 deck) 1 7 5 f44920 4 4906 7084 = true := by decide +kernel
theorem part44921 : scan (.fork 59 deck) 1 7 5 f44921 4 5906 7085 = true := by decide +kernel
theorem part44922 : scan (.fork 59 deck) 1 7 5 f44922 4 6906 7086 = true := by decide +kernel
theorem part44924 : scan (.fork 59 deck) 1 7 5 f44924 4 8906 7088 = true := by decide +kernel
theorem part44925 : scan (.fork 59 deck) 1 7 5 f44925 4 9906 7089 = true := by decide +kernel
theorem part44926 : scan (.fork 59 deck) 1 7 5 f44926 4 10906 7090 = true := by decide +kernel
theorem part44930 : scan (.fork 59 deck) 1 7 5 f44930 4 14906 7094 = true := by decide +kernel
theorem part44934 : scan (.fork 59 deck) 1 7 5 f44934 4 18906 7098 = true := by decide +kernel
theorem part2364 : scan (.fork 59 deck) 1 7 6 f2364 3 906 708 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44920
  · apply takeCell
    · decide +kernel
    · exact part44921
  · apply takeCell
    · decide +kernel
    · exact part44922
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44924
  · apply takeCell
    · decide +kernel
    · exact part44925
  · apply takeCell
    · decide +kernel
    · exact part44926
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44930
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44934

theorem part44939 : scan (.fork 59 deck) 1 7 5 f44939 4 5006 7094 = true := by decide +kernel
theorem part44940 : scan (.fork 59 deck) 1 7 5 f44940 4 6006 7095 = true := by decide +kernel
theorem part44941 : scan (.fork 59 deck) 1 7 5 f44941 4 7006 7096 = true := by decide +kernel
theorem part44942 : scan (.fork 59 deck) 1 7 5 f44942 4 8006 7097 = true := by decide +kernel
theorem part44944 : scan (.fork 59 deck) 1 7 5 f44944 4 10006 7099 = true := by decide +kernel
theorem part44945 : scan (.fork 59 deck) 1 7 5 f44945 4 11006 7100 = true := by decide +kernel
theorem part44946 : scan (.fork 59 deck) 1 7 5 f44946 4 12006 7101 = true := by decide +kernel
theorem part44947 : scan (.fork 59 deck) 1 7 5 f44947 4 13006 7102 = true := by decide +kernel
theorem part44948 : scan (.fork 59 deck) 1 7 5 f44948 4 14006 7103 = true := by decide +kernel
theorem part44949 : scan (.fork 59 deck) 1 7 5 f44949 4 15006 7104 = true := by decide +kernel
theorem part2365 : scan (.fork 59 deck) 1 7 6 f2365 3 1006 709 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44939
  · apply takeCell
    · decide +kernel
    · exact part44940
  · apply takeCell
    · decide +kernel
    · exact part44941
  · apply takeCell
    · decide +kernel
    · exact part44942
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44944
  · apply takeCell
    · decide +kernel
    · exact part44945
  · apply takeCell
    · decide +kernel
    · exact part44946
  · apply takeCell
    · decide +kernel
    · exact part44947
  · apply takeCell
    · decide +kernel
    · exact part44948
  · apply takeCell
    · decide +kernel
    · exact part44949
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part44959 : scan (.fork 59 deck) 1 7 5 f44959 4 6106 7105 = true := by decide +kernel
theorem part44960 : scan (.fork 59 deck) 1 7 5 f44960 4 7106 7106 = true := by decide +kernel
theorem part44961 : scan (.fork 59 deck) 1 7 5 f44961 4 8106 7107 = true := by decide +kernel
theorem part44962 : scan (.fork 59 deck) 1 7 5 f44962 4 9106 7108 = true := by decide +kernel
theorem part44963 : scan (.fork 59 deck) 1 7 5 f44963 4 10106 7109 = true := by decide +kernel
theorem part44964 : scan (.fork 59 deck) 1 7 5 f44964 4 11106 7110 = true := by decide +kernel
theorem part44965 : scan (.fork 59 deck) 1 7 5 f44965 4 12106 7111 = true := by decide +kernel
theorem part44966 : scan (.fork 59 deck) 1 7 5 f44966 4 13106 7112 = true := by decide +kernel
theorem part44967 : scan (.fork 59 deck) 1 7 5 f44967 4 14106 7113 = true := by decide +kernel
theorem part44968 : scan (.fork 59 deck) 1 7 5 f44968 4 15106 7114 = true := by decide +kernel
theorem part44970 : scan (.fork 59 deck) 1 7 5 f44970 4 17106 7116 = true := by decide +kernel
theorem part2366 : scan (.fork 59 deck) 1 7 6 f2366 3 1106 710 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44959
  · apply takeCell
    · decide +kernel
    · exact part44960
  · apply takeCell
    · decide +kernel
    · exact part44961
  · apply takeCell
    · decide +kernel
    · exact part44962
  · apply takeCell
    · decide +kernel
    · exact part44963
  · apply takeCell
    · decide +kernel
    · exact part44964
  · apply takeCell
    · decide +kernel
    · exact part44965
  · apply takeCell
    · decide +kernel
    · exact part44966
  · apply takeCell
    · decide +kernel
    · exact part44967
  · apply takeCell
    · decide +kernel
    · exact part44968
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44970
  · decide +kernel
  · decide +kernel

theorem part44973 : scan (.fork 59 deck) 1 7 5 f44973 4 1206 7110 = true := by decide +kernel
theorem part44975 : scan (.fork 59 deck) 1 7 5 f44975 4 3206 7112 = true := by decide +kernel
theorem part44976 : scan (.fork 59 deck) 1 7 5 f44976 4 4206 7113 = true := by decide +kernel
theorem part44977 : scan (.fork 59 deck) 1 7 5 f44977 4 5206 7114 = true := by decide +kernel
theorem part44978 : scan (.fork 59 deck) 1 7 5 f44978 4 6206 7115 = true := by decide +kernel
theorem part44982 : scan (.fork 59 deck) 1 7 5 f44982 4 10206 7119 = true := by decide +kernel
theorem part44983 : scan (.fork 59 deck) 1 7 5 f44983 4 11206 7120 = true := by decide +kernel
theorem part44984 : scan (.fork 59 deck) 1 7 5 f44984 4 12206 7121 = true := by decide +kernel
theorem part44985 : scan (.fork 59 deck) 1 7 5 f44985 4 13206 7122 = true := by decide +kernel
theorem part44986 : scan (.fork 59 deck) 1 7 5 f44986 4 14206 7123 = true := by decide +kernel
theorem part44987 : scan (.fork 59 deck) 1 7 5 f44987 4 15206 7124 = true := by decide +kernel
theorem part44988 : scan (.fork 59 deck) 1 7 5 f44988 4 16206 7125 = true := by decide +kernel
theorem part44989 : scan (.fork 59 deck) 1 7 5 f44989 4 17206 7126 = true := by decide +kernel
theorem part44990 : scan (.fork 59 deck) 1 7 5 f44990 4 18206 7127 = true := by decide +kernel
theorem part2367 : scan (.fork 59 deck) 1 7 6 f2367 3 1206 711 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part44973
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part44975
  · apply takeCell
    · decide +kernel
    · exact part44976
  · apply takeCell
    · decide +kernel
    · exact part44977
  · apply takeCell
    · decide +kernel
    · exact part44978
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
  · apply takeCell
    · decide +kernel
    · exact part44987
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

theorem part44999 : scan (.fork 59 deck) 1 7 5 f44999 4 8306 7127 = true := by decide +kernel
theorem part45001 : scan (.fork 59 deck) 1 7 5 f45001 4 10306 7129 = true := by decide +kernel
theorem part855042 : scan (.fork 59 deck) 1 7 4 f855042 5 51306 71304 = true := by decide +kernel
theorem part855043 : scan (.fork 59 deck) 1 7 4 f855043 5 61306 71305 = true := by decide +kernel
theorem part855044 : scan (.fork 59 deck) 1 7 4 f855044 5 71306 71306 = true := by decide +kernel
theorem part855045 : scan (.fork 59 deck) 1 7 4 f855045 5 81306 71307 = true := by decide +kernel
theorem part855046 : scan (.fork 59 deck) 1 7 4 f855046 5 91306 71308 = true := by decide +kernel
theorem part855048 : scan (.fork 59 deck) 1 7 4 f855048 5 111306 71310 = true := by decide +kernel
theorem part855052 : scan (.fork 59 deck) 1 7 4 f855052 5 151306 71314 = true := by decide +kernel
theorem part855054 : scan (.fork 59 deck) 1 7 4 f855054 5 171306 71316 = true := by decide +kernel
theorem part45002 : scan (.fork 59 deck) 1 7 5 f45002 4 11306 7130 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part855042
  · apply takeCell
    · decide +kernel
    · exact part855043
  · apply takeCell
    · decide +kernel
    · exact part855044
  · apply takeCell
    · decide +kernel
    · exact part855045
  · apply takeCell
    · decide +kernel
    · exact part855046
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part855048
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part855052
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part855054
  · decide +kernel
  · decide +kernel

theorem part45004 : scan (.fork 59 deck) 1 7 5 f45004 4 13306 7132 = true := by decide +kernel
theorem part45006 : scan (.fork 59 deck) 1 7 5 f45006 4 15306 7134 = true := by decide +kernel
theorem part45008 : scan (.fork 59 deck) 1 7 5 f45008 4 17306 7136 = true := by decide +kernel
theorem part45010 : scan (.fork 59 deck) 1 7 5 f45010 4 19306 7138 = true := by decide +kernel
theorem part2368 : scan (.fork 59 deck) 1 7 6 f2368 3 1306 712 = true := by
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
    · exact part44999
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45001
  · apply takeCell
    · decide +kernel
    · exact part45002
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45004
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45006
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45008
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45010

theorem part45015 : scan (.fork 59 deck) 1 7 5 f45015 4 5406 7134 = true := by decide +kernel
theorem part45016 : scan (.fork 59 deck) 1 7 5 f45016 4 6406 7135 = true := by decide +kernel
theorem part45018 : scan (.fork 59 deck) 1 7 5 f45018 4 8406 7137 = true := by decide +kernel
theorem part45019 : scan (.fork 59 deck) 1 7 5 f45019 4 9406 7138 = true := by decide +kernel
theorem part45020 : scan (.fork 59 deck) 1 7 5 f45020 4 10406 7139 = true := by decide +kernel
theorem part45021 : scan (.fork 59 deck) 1 7 5 f45021 4 11406 7140 = true := by decide +kernel
theorem part45025 : scan (.fork 59 deck) 1 7 5 f45025 4 15406 7144 = true := by decide +kernel
theorem part45026 : scan (.fork 59 deck) 1 7 5 f45026 4 16406 7145 = true := by decide +kernel
theorem part45027 : scan (.fork 59 deck) 1 7 5 f45027 4 17406 7146 = true := by decide +kernel
theorem part2369 : scan (.fork 59 deck) 1 7 6 f2369 3 1406 713 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45015
  · apply takeCell
    · decide +kernel
    · exact part45016
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45018
  · apply takeCell
    · decide +kernel
    · exact part45019
  · apply takeCell
    · decide +kernel
    · exact part45020
  · apply takeCell
    · decide +kernel
    · exact part45021
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45025
  · apply takeCell
    · decide +kernel
    · exact part45026
  · apply takeCell
    · decide +kernel
    · exact part45027
  · decide +kernel
  · decide +kernel

theorem part45040 : scan (.fork 59 deck) 1 7 5 f45040 4 11506 7150 = true := by decide +kernel
theorem part45048 : scan (.fork 59 deck) 1 7 5 f45048 4 19506 7158 = true := by decide +kernel
theorem part2370 : scan (.fork 59 deck) 1 7 6 f2370 3 1506 714 = true := by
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
    · exact part45040
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45048

theorem part2371 : scan (.fork 59 deck) 1 7 6 f2371 3 1606 715 = true := by decide +kernel
theorem part45082 : scan (.fork 59 deck) 1 7 5 f45082 4 15706 7174 = true := by decide +kernel
theorem part45084 : scan (.fork 59 deck) 1 7 5 f45084 4 17706 7176 = true := by decide +kernel
theorem part45085 : scan (.fork 59 deck) 1 7 5 f45085 4 18706 7177 = true := by decide +kernel
theorem part45086 : scan (.fork 59 deck) 1 7 5 f45086 4 19706 7178 = true := by decide +kernel
theorem part2372 : scan (.fork 59 deck) 1 7 6 f2372 3 1706 716 = true := by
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
    · exact part45082
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45084
  · apply takeCell
    · decide +kernel
    · exact part45085
  · apply takeCell
    · decide +kernel
    · exact part45086

theorem part45087 : scan (.fork 59 deck) 1 7 5 f45087 4 1806 7170 = true := by decide +kernel
theorem part45088 : scan (.fork 59 deck) 1 7 5 f45088 4 2806 7171 = true := by decide +kernel
theorem part45091 : scan (.fork 59 deck) 1 7 5 f45091 4 5806 7174 = true := by decide +kernel
theorem part45092 : scan (.fork 59 deck) 1 7 5 f45092 4 6806 7175 = true := by decide +kernel
theorem part45094 : scan (.fork 59 deck) 1 7 5 f45094 4 8806 7177 = true := by decide +kernel
theorem part45096 : scan (.fork 59 deck) 1 7 5 f45096 4 10806 7179 = true := by decide +kernel
theorem part45099 : scan (.fork 59 deck) 1 7 5 f45099 4 13806 7182 = true := by decide +kernel
theorem part2373 : scan (.fork 59 deck) 1 7 6 f2373 3 1806 717 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part45087
  · apply takeCell
    · decide +kernel
    · exact part45088
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45091
  · apply takeCell
    · decide +kernel
    · exact part45092
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45094
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45096
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45099
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part45120 : scan (.fork 59 deck) 1 7 5 f45120 4 15906 7194 = true := by decide +kernel
theorem part45122 : scan (.fork 59 deck) 1 7 5 f45122 4 17906 7196 = true := by decide +kernel
theorem part45124 : scan (.fork 59 deck) 1 7 5 f45124 4 19906 7198 = true := by decide +kernel
theorem part2374 : scan (.fork 59 deck) 1 7 6 f2374 3 1906 718 = true := by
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
    · exact part45120
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45122
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45124

theorem part124 : scan (.fork 59 deck) 1 7 7 f124 2 106 70 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part2371
  · apply takeCell
    · decide +kernel
    · exact part2372
  · apply takeCell
    · decide +kernel
    · exact part2373
  · apply takeCell
    · decide +kernel
    · exact part2374

theorem part2375 : scan (.fork 59 deck) 1 7 6 f2375 3 116 710 = true := by decide +kernel
theorem part45145 : scan (.fork 59 deck) 1 7 5 f45145 4 1216 7111 = true := by decide +kernel
theorem part45147 : scan (.fork 59 deck) 1 7 5 f45147 4 3216 7113 = true := by decide +kernel
theorem part45149 : scan (.fork 59 deck) 1 7 5 f45149 4 5216 7115 = true := by decide +kernel
theorem part45151 : scan (.fork 59 deck) 1 7 5 f45151 4 7216 7117 = true := by decide +kernel
theorem part45152 : scan (.fork 59 deck) 1 7 5 f45152 4 8216 7118 = true := by decide +kernel
theorem part45154 : scan (.fork 59 deck) 1 7 5 f45154 4 10216 7120 = true := by decide +kernel
theorem part45156 : scan (.fork 59 deck) 1 7 5 f45156 4 12216 7122 = true := by decide +kernel
theorem part45159 : scan (.fork 59 deck) 1 7 5 f45159 4 15216 7125 = true := by decide +kernel
theorem part45160 : scan (.fork 59 deck) 1 7 5 f45160 4 16216 7126 = true := by decide +kernel
theorem part2376 : scan (.fork 59 deck) 1 7 6 f2376 3 216 711 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45145
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45147
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45149
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45151
  · apply takeCell
    · decide +kernel
    · exact part45152
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45154
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45156
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45159
  · apply takeCell
    · decide +kernel
    · exact part45160
  · decide +kernel
  · decide +kernel

theorem part2378 : scan (.fork 59 deck) 1 7 6 f2378 3 416 713 = true := by decide +kernel
theorem part2381 : scan (.fork 59 deck) 1 7 6 f2381 3 716 716 = true := by decide +kernel
theorem part2382 : scan (.fork 59 deck) 1 7 6 f2382 3 816 717 = true := by decide +kernel
theorem part2384 : scan (.fork 59 deck) 1 7 6 f2384 3 1016 719 = true := by decide +kernel
theorem part2386 : scan (.fork 59 deck) 1 7 6 f2386 3 1216 721 = true := by decide +kernel
theorem part2387 : scan (.fork 59 deck) 1 7 6 f2387 3 1316 722 = true := by decide +kernel
theorem part2390 : scan (.fork 59 deck) 1 7 6 f2390 3 1616 725 = true := by decide +kernel
theorem part125 : scan (.fork 59 deck) 1 7 7 f125 2 116 71 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2375
  · apply takeCell
    · decide +kernel
    · exact part2376
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2378
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2381
  · apply takeCell
    · decide +kernel
    · exact part2382
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2384
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2386
  · apply takeCell
    · decide +kernel
    · exact part2387
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2390
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2400 : scan (.fork 59 deck) 1 7 6 f2400 3 726 726 = true := by decide +kernel
theorem part45642 : scan (.fork 59 deck) 1 7 5 f45642 4 4926 7284 = true := by decide +kernel
theorem part45646 : scan (.fork 59 deck) 1 7 5 f45646 4 8926 7288 = true := by decide +kernel
theorem part45647 : scan (.fork 59 deck) 1 7 5 f45647 4 9926 7289 = true := by decide +kernel
theorem part45648 : scan (.fork 59 deck) 1 7 5 f45648 4 10926 7290 = true := by decide +kernel
theorem part45650 : scan (.fork 59 deck) 1 7 5 f45650 4 12926 7292 = true := by decide +kernel
theorem part45651 : scan (.fork 59 deck) 1 7 5 f45651 4 13926 7293 = true := by decide +kernel
theorem part45654 : scan (.fork 59 deck) 1 7 5 f45654 4 16926 7296 = true := by decide +kernel
theorem part45655 : scan (.fork 59 deck) 1 7 5 f45655 4 17926 7297 = true := by decide +kernel
theorem part45656 : scan (.fork 59 deck) 1 7 5 f45656 4 18926 7298 = true := by decide +kernel
theorem part2402 : scan (.fork 59 deck) 1 7 6 f2402 3 926 728 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45642
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45646
  · apply takeCell
    · decide +kernel
    · exact part45647
  · apply takeCell
    · decide +kernel
    · exact part45648
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45650
  · apply takeCell
    · decide +kernel
    · exact part45651
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45654
  · apply takeCell
    · decide +kernel
    · exact part45655
  · apply takeCell
    · decide +kernel
    · exact part45656

theorem part2403 : scan (.fork 59 deck) 1 7 6 f2403 3 1026 729 = true := by decide +kernel
theorem part45680 : scan (.fork 59 deck) 1 7 5 f45680 4 5126 7304 = true := by decide +kernel
theorem part45681 : scan (.fork 59 deck) 1 7 5 f45681 4 6126 7305 = true := by decide +kernel
theorem part45682 : scan (.fork 59 deck) 1 7 5 f45682 4 7126 7306 = true := by decide +kernel
theorem part45684 : scan (.fork 59 deck) 1 7 5 f45684 4 9126 7308 = true := by decide +kernel
theorem part45686 : scan (.fork 59 deck) 1 7 5 f45686 4 11126 7310 = true := by decide +kernel
theorem part45687 : scan (.fork 59 deck) 1 7 5 f45687 4 12126 7311 = true := by decide +kernel
theorem part45688 : scan (.fork 59 deck) 1 7 5 f45688 4 13126 7312 = true := by decide +kernel
theorem part45689 : scan (.fork 59 deck) 1 7 5 f45689 4 14126 7313 = true := by decide +kernel
theorem part45690 : scan (.fork 59 deck) 1 7 5 f45690 4 15126 7314 = true := by decide +kernel
theorem part45692 : scan (.fork 59 deck) 1 7 5 f45692 4 17126 7316 = true := by decide +kernel
theorem part45693 : scan (.fork 59 deck) 1 7 5 f45693 4 18126 7317 = true := by decide +kernel
theorem part2404 : scan (.fork 59 deck) 1 7 6 f2404 3 1126 730 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45680
  · apply takeCell
    · decide +kernel
    · exact part45681
  · apply takeCell
    · decide +kernel
    · exact part45682
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45684
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45686
  · apply takeCell
    · decide +kernel
    · exact part45687
  · apply takeCell
    · decide +kernel
    · exact part45688
  · apply takeCell
    · decide +kernel
    · exact part45689
  · apply takeCell
    · decide +kernel
    · exact part45690
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45692
  · apply takeCell
    · decide +kernel
    · exact part45693
  · decide +kernel

theorem part2405 : scan (.fork 59 deck) 1 7 6 f2405 3 1226 731 = true := by decide +kernel
theorem part45722 : scan (.fork 59 deck) 1 7 5 f45722 4 9326 7328 = true := by decide +kernel
theorem part45723 : scan (.fork 59 deck) 1 7 5 f45723 4 10326 7329 = true := by decide +kernel
theorem part45724 : scan (.fork 59 deck) 1 7 5 f45724 4 11326 7330 = true := by decide +kernel
theorem part45725 : scan (.fork 59 deck) 1 7 5 f45725 4 12326 7331 = true := by decide +kernel
theorem part45726 : scan (.fork 59 deck) 1 7 5 f45726 4 13326 7332 = true := by decide +kernel
theorem part45727 : scan (.fork 59 deck) 1 7 5 f45727 4 14326 7333 = true := by decide +kernel
theorem part45730 : scan (.fork 59 deck) 1 7 5 f45730 4 17326 7336 = true := by decide +kernel
theorem part2406 : scan (.fork 59 deck) 1 7 6 f2406 3 1326 732 = true := by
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
    · exact part45722
  · apply takeCell
    · decide +kernel
    · exact part45723
  · apply takeCell
    · decide +kernel
    · exact part45724
  · apply takeCell
    · decide +kernel
    · exact part45725
  · apply takeCell
    · decide +kernel
    · exact part45726
  · apply takeCell
    · decide +kernel
    · exact part45727
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45730
  · decide +kernel
  · decide +kernel

theorem part45734 : scan (.fork 59 deck) 1 7 5 f45734 4 2426 7331 = true := by decide +kernel
theorem part45738 : scan (.fork 59 deck) 1 7 5 f45738 4 6426 7335 = true := by decide +kernel
theorem part45739 : scan (.fork 59 deck) 1 7 5 f45739 4 7426 7336 = true := by decide +kernel
theorem part45740 : scan (.fork 59 deck) 1 7 5 f45740 4 8426 7337 = true := by decide +kernel
theorem part2407 : scan (.fork 59 deck) 1 7 6 f2407 3 1426 733 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45734
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45738
  · apply takeCell
    · decide +kernel
    · exact part45739
  · apply takeCell
    · decide +kernel
    · exact part45740
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part45759 : scan (.fork 59 deck) 1 7 5 f45759 4 8526 7347 = true := by decide +kernel
theorem part45760 : scan (.fork 59 deck) 1 7 5 f45760 4 9526 7348 = true := by decide +kernel
theorem part45761 : scan (.fork 59 deck) 1 7 5 f45761 4 10526 7349 = true := by decide +kernel
theorem part45762 : scan (.fork 59 deck) 1 7 5 f45762 4 11526 7350 = true := by decide +kernel
theorem part45766 : scan (.fork 59 deck) 1 7 5 f45766 4 15526 7354 = true := by decide +kernel
theorem part45767 : scan (.fork 59 deck) 1 7 5 f45767 4 16526 7355 = true := by decide +kernel
theorem part45768 : scan (.fork 59 deck) 1 7 5 f45768 4 17526 7356 = true := by decide +kernel
theorem part45769 : scan (.fork 59 deck) 1 7 5 f45769 4 18526 7357 = true := by decide +kernel
theorem part2408 : scan (.fork 59 deck) 1 7 6 f2408 3 1526 734 = true := by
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
    · exact part45759
  · apply takeCell
    · decide +kernel
    · exact part45760
  · apply takeCell
    · decide +kernel
    · exact part45761
  · apply takeCell
    · decide +kernel
    · exact part45762
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45766
  · apply takeCell
    · decide +kernel
    · exact part45767
  · apply takeCell
    · decide +kernel
    · exact part45768
  · apply takeCell
    · decide +kernel
    · exact part45769
  · decide +kernel

theorem part2409 : scan (.fork 59 deck) 1 7 6 f2409 3 1626 735 = true := by decide +kernel
theorem part45792 : scan (.fork 59 deck) 1 7 5 f45792 4 3726 7362 = true := by decide +kernel
theorem part45793 : scan (.fork 59 deck) 1 7 5 f45793 4 4726 7363 = true := by decide +kernel
theorem part45800 : scan (.fork 59 deck) 1 7 5 f45800 4 11726 7370 = true := by decide +kernel
theorem part45801 : scan (.fork 59 deck) 1 7 5 f45801 4 12726 7371 = true := by decide +kernel
theorem part45802 : scan (.fork 59 deck) 1 7 5 f45802 4 13726 7372 = true := by decide +kernel
theorem part45806 : scan (.fork 59 deck) 1 7 5 f45806 4 17726 7376 = true := by decide +kernel
theorem part2410 : scan (.fork 59 deck) 1 7 6 f2410 3 1726 736 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45792
  · apply takeCell
    · decide +kernel
    · exact part45793
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45800
  · apply takeCell
    · decide +kernel
    · exact part45801
  · apply takeCell
    · decide +kernel
    · exact part45802
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45806
  · decide +kernel
  · decide +kernel

theorem part2411 : scan (.fork 59 deck) 1 7 6 f2411 3 1826 737 = true := by decide +kernel
theorem part45839 : scan (.fork 59 deck) 1 7 5 f45839 4 12926 7391 = true := by decide +kernel
theorem part45840 : scan (.fork 59 deck) 1 7 5 f45840 4 13926 7392 = true := by decide +kernel
theorem part45842 : scan (.fork 59 deck) 1 7 5 f45842 4 15926 7394 = true := by decide +kernel
theorem part45843 : scan (.fork 59 deck) 1 7 5 f45843 4 16926 7395 = true := by decide +kernel
theorem part45844 : scan (.fork 59 deck) 1 7 5 f45844 4 17926 7396 = true := by decide +kernel
theorem part45846 : scan (.fork 59 deck) 1 7 5 f45846 4 19926 7398 = true := by decide +kernel
theorem part2412 : scan (.fork 59 deck) 1 7 6 f2412 3 1926 738 = true := by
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
    · exact part45839
  · apply takeCell
    · decide +kernel
    · exact part45840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45842
  · apply takeCell
    · decide +kernel
    · exact part45843
  · apply takeCell
    · decide +kernel
    · exact part45844
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45846

theorem part126 : scan (.fork 59 deck) 1 7 7 f126 2 126 72 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part2409
  · apply takeCell
    · decide +kernel
    · exact part2410
  · apply takeCell
    · decide +kernel
    · exact part2411
  · apply takeCell
    · decide +kernel
    · exact part2412

theorem part2413 : scan (.fork 59 deck) 1 7 6 f2413 3 136 730 = true := by decide +kernel
theorem part45866 : scan (.fork 59 deck) 1 7 5 f45866 4 236 7310 = true := by decide +kernel
theorem part45867 : scan (.fork 59 deck) 1 7 5 f45867 4 1236 7311 = true := by decide +kernel
theorem part45875 : scan (.fork 59 deck) 1 7 5 f45875 4 9236 7319 = true := by decide +kernel
theorem part45876 : scan (.fork 59 deck) 1 7 5 f45876 4 10236 7320 = true := by decide +kernel
theorem part45880 : scan (.fork 59 deck) 1 7 5 f45880 4 14236 7324 = true := by decide +kernel
theorem part2414 : scan (.fork 59 deck) 1 7 6 f2414 3 236 731 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part45866
  · apply takeCell
    · decide +kernel
    · exact part45867
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45875
  · apply takeCell
    · decide +kernel
    · exact part45876
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45880
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2415 : scan (.fork 59 deck) 1 7 6 f2415 3 336 732 = true := by decide +kernel
theorem part45915 : scan (.fork 59 deck) 1 7 5 f45915 4 11436 7341 = true := by decide +kernel
theorem part45916 : scan (.fork 59 deck) 1 7 5 f45916 4 12436 7342 = true := by decide +kernel
theorem part45917 : scan (.fork 59 deck) 1 7 5 f45917 4 13436 7343 = true := by decide +kernel
theorem part45920 : scan (.fork 59 deck) 1 7 5 f45920 4 16436 7346 = true := by decide +kernel
theorem part2416 : scan (.fork 59 deck) 1 7 6 f2416 3 436 733 = true := by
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
    · exact part45915
  · apply takeCell
    · decide +kernel
    · exact part45916
  · apply takeCell
    · decide +kernel
    · exact part45917
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part45920
  · decide +kernel
  · decide +kernel

theorem part2418 : scan (.fork 59 deck) 1 7 6 f2418 3 636 735 = true := by decide +kernel
theorem part2420 : scan (.fork 59 deck) 1 7 6 f2420 3 836 737 = true := by decide +kernel
theorem part46001 : scan (.fork 59 deck) 1 7 5 f46001 4 2936 7382 = true := by decide +kernel
theorem part46002 : scan (.fork 59 deck) 1 7 5 f46002 4 3936 7383 = true := by decide +kernel
theorem part46005 : scan (.fork 59 deck) 1 7 5 f46005 4 6936 7386 = true := by decide +kernel
theorem part46008 : scan (.fork 59 deck) 1 7 5 f46008 4 9936 7389 = true := by decide +kernel
theorem part46010 : scan (.fork 59 deck) 1 7 5 f46010 4 11936 7391 = true := by decide +kernel
theorem part2421 : scan (.fork 59 deck) 1 7 6 f2421 3 936 738 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46001
  · apply takeCell
    · decide +kernel
    · exact part46002
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46005
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46008
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46010
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part46018 : scan (.fork 59 deck) 1 7 5 f46018 4 1036 7390 = true := by decide +kernel
theorem part46020 : scan (.fork 59 deck) 1 7 5 f46020 4 3036 7392 = true := by decide +kernel
theorem part46021 : scan (.fork 59 deck) 1 7 5 f46021 4 4036 7393 = true := by decide +kernel
theorem part46022 : scan (.fork 59 deck) 1 7 5 f46022 4 5036 7394 = true := by decide +kernel
theorem part46023 : scan (.fork 59 deck) 1 7 5 f46023 4 6036 7395 = true := by decide +kernel
theorem part46024 : scan (.fork 59 deck) 1 7 5 f46024 4 7036 7396 = true := by decide +kernel
theorem part46025 : scan (.fork 59 deck) 1 7 5 f46025 4 8036 7397 = true := by decide +kernel
theorem part46026 : scan (.fork 59 deck) 1 7 5 f46026 4 9036 7398 = true := by decide +kernel
theorem part874515 : scan (.fork 59 deck) 1 7 4 f874515 5 30036 73992 = true := by decide +kernel
theorem part874516 : scan (.fork 59 deck) 1 7 4 f874516 5 40036 73993 = true := by decide +kernel
theorem part874517 : scan (.fork 59 deck) 1 7 4 f874517 5 50036 73994 = true := by decide +kernel
theorem part874519 : scan (.fork 59 deck) 1 7 4 f874519 5 70036 73996 = true := by decide +kernel
theorem part874522 : scan (.fork 59 deck) 1 7 4 f874522 5 100036 73999 = true := by decide +kernel
theorem part874523 : scan (.fork 59 deck) 1 7 4 f874523 5 110036 74000 = true := by decide +kernel
theorem part874524 : scan (.fork 59 deck) 1 7 4 f874524 5 120036 74001 = true := by decide +kernel
theorem part874525 : scan (.fork 59 deck) 1 7 4 f874525 5 130036 74002 = true := by decide +kernel
theorem part874526 : scan (.fork 59 deck) 1 7 4 f874526 5 140036 74003 = true := by decide +kernel
theorem part874527 : scan (.fork 59 deck) 1 7 4 f874527 5 150036 74004 = true := by decide +kernel
theorem part874530 : scan (.fork 59 deck) 1 7 4 f874530 5 180036 74007 = true := by decide +kernel
theorem part46027 : scan (.fork 59 deck) 1 7 5 f46027 4 10036 7399 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part874515
  · apply takeCell
    · decide +kernel
    · exact part874516
  · apply takeCell
    · decide +kernel
    · exact part874517
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part874519
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part874522
  · apply takeCell
    · decide +kernel
    · exact part874523
  · apply takeCell
    · decide +kernel
    · exact part874524
  · apply takeCell
    · decide +kernel
    · exact part874525
  · apply takeCell
    · decide +kernel
    · exact part874526
  · apply takeCell
    · decide +kernel
    · exact part874527
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part874530
  · decide +kernel

theorem part46028 : scan (.fork 59 deck) 1 7 5 f46028 4 11036 7400 = true := by decide +kernel
theorem part46029 : scan (.fork 59 deck) 1 7 5 f46029 4 12036 7401 = true := by decide +kernel
theorem part46030 : scan (.fork 59 deck) 1 7 5 f46030 4 13036 7402 = true := by decide +kernel
theorem part2422 : scan (.fork 59 deck) 1 7 6 f2422 3 1036 739 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part46018
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46020
  · apply takeCell
    · decide +kernel
    · exact part46021
  · apply takeCell
    · decide +kernel
    · exact part46022
  · apply takeCell
    · decide +kernel
    · exact part46023
  · apply takeCell
    · decide +kernel
    · exact part46024
  · apply takeCell
    · decide +kernel
    · exact part46025
  · apply takeCell
    · decide +kernel
    · exact part46026
  · apply takeCell
    · decide +kernel
    · exact part46027
  · apply takeCell
    · decide +kernel
    · exact part46028
  · apply takeCell
    · decide +kernel
    · exact part46029
  · apply takeCell
    · decide +kernel
    · exact part46030
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2423 : scan (.fork 59 deck) 1 7 6 f2423 3 1136 740 = true := by decide +kernel
theorem part2424 : scan (.fork 59 deck) 1 7 6 f2424 3 1236 741 = true := by decide +kernel
theorem part46083 : scan (.fork 59 deck) 1 7 5 f46083 4 9336 7428 = true := by decide +kernel
theorem part46086 : scan (.fork 59 deck) 1 7 5 f46086 4 12336 7431 = true := by decide +kernel
theorem part46088 : scan (.fork 59 deck) 1 7 5 f46088 4 14336 7433 = true := by decide +kernel
theorem part46089 : scan (.fork 59 deck) 1 7 5 f46089 4 15336 7434 = true := by decide +kernel
theorem part46090 : scan (.fork 59 deck) 1 7 5 f46090 4 16336 7435 = true := by decide +kernel
theorem part2425 : scan (.fork 59 deck) 1 7 6 f2425 3 1336 742 = true := by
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
    · exact part46083
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46086
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46088
  · apply takeCell
    · decide +kernel
    · exact part46089
  · apply takeCell
    · decide +kernel
    · exact part46090
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2426 : scan (.fork 59 deck) 1 7 6 f2426 3 1436 743 = true := by decide +kernel
theorem part2428 : scan (.fork 59 deck) 1 7 6 f2428 3 1636 745 = true := by decide +kernel
theorem part2429 : scan (.fork 59 deck) 1 7 6 f2429 3 1736 746 = true := by decide +kernel
theorem part2430 : scan (.fork 59 deck) 1 7 6 f2430 3 1836 747 = true := by decide +kernel
theorem part127 : scan (.fork 59 deck) 1 7 7 f127 2 136 73 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2413
  · apply takeCell
    · decide +kernel
    · exact part2414
  · apply takeCell
    · decide +kernel
    · exact part2415
  · apply takeCell
    · decide +kernel
    · exact part2416
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2418
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2420
  · apply takeCell
    · decide +kernel
    · exact part2421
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
  · apply takeCell
    · decide +kernel
    · exact part2426
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2428
  · apply takeCell
    · decide +kernel
    · exact part2429
  · apply takeCell
    · decide +kernel
    · exact part2430
  · decide +kernel

theorem part2439 : scan (.fork 59 deck) 1 7 6 f2439 3 846 747 = true := by decide +kernel
theorem part2440 : scan (.fork 59 deck) 1 7 6 f2440 3 946 748 = true := by decide +kernel
theorem part2445 : scan (.fork 59 deck) 1 7 6 f2445 3 1446 753 = true := by decide +kernel
theorem part46479 : scan (.fork 59 deck) 1 7 5 f46479 4 6546 7545 = true := by decide +kernel
theorem part883120 : scan (.fork 59 deck) 1 7 4 f883120 5 7546 75460 = true := by decide +kernel
theorem part883121 : scan (.fork 59 deck) 1 7 4 f883121 5 17546 75461 = true := by decide +kernel
theorem part883122 : scan (.fork 59 deck) 1 7 4 f883122 5 27546 75462 = true := by decide +kernel
theorem part883124 : scan (.fork 59 deck) 1 7 4 f883124 5 47546 75464 = true := by decide +kernel
theorem part883126 : scan (.fork 59 deck) 1 7 4 f883126 5 67546 75466 = true := by decide +kernel
theorem part883128 : scan (.fork 59 deck) 1 7 4 f883128 5 87546 75468 = true := by decide +kernel
theorem part46480 : scan (.fork 59 deck) 1 7 5 f46480 4 7546 7546 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part883120
  · apply takeCell
    · decide +kernel
    · exact part883121
  · apply takeCell
    · decide +kernel
    · exact part883122
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part883124
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part883126
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part883128
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part46481 : scan (.fork 59 deck) 1 7 5 f46481 4 8546 7547 = true := by decide +kernel
theorem part46482 : scan (.fork 59 deck) 1 7 5 f46482 4 9546 7548 = true := by decide +kernel
theorem part46483 : scan (.fork 59 deck) 1 7 5 f46483 4 10546 7549 = true := by decide +kernel
theorem part46484 : scan (.fork 59 deck) 1 7 5 f46484 4 11546 7550 = true := by decide +kernel
theorem part46485 : scan (.fork 59 deck) 1 7 5 f46485 4 12546 7551 = true := by decide +kernel
theorem part46486 : scan (.fork 59 deck) 1 7 5 f46486 4 13546 7552 = true := by decide +kernel
theorem part46487 : scan (.fork 59 deck) 1 7 5 f46487 4 14546 7553 = true := by decide +kernel
theorem part883282 : scan (.fork 59 deck) 1 7 4 f883282 5 115546 75550 = true := by decide +kernel
theorem part883283 : scan (.fork 59 deck) 1 7 4 f883283 5 125546 75551 = true := by decide +kernel
theorem part883284 : scan (.fork 59 deck) 1 7 4 f883284 5 135546 75552 = true := by decide +kernel
theorem part883285 : scan (.fork 59 deck) 1 7 4 f883285 5 145546 75553 = true := by decide +kernel
theorem part883286 : scan (.fork 59 deck) 1 7 4 f883286 5 155546 75554 = true := by decide +kernel
theorem part883287 : scan (.fork 59 deck) 1 7 4 f883287 5 165546 75555 = true := by decide +kernel
theorem part883289 : scan (.fork 59 deck) 1 7 4 f883289 5 185546 75557 = true := by decide +kernel
theorem part46488 : scan (.fork 59 deck) 1 7 5 f46488 4 15546 7554 = true := by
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
    · exact part883282
  · apply takeCell
    · decide +kernel
    · exact part883283
  · apply takeCell
    · decide +kernel
    · exact part883284
  · apply takeCell
    · decide +kernel
    · exact part883285
  · apply takeCell
    · decide +kernel
    · exact part883286
  · apply takeCell
    · decide +kernel
    · exact part883287
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part883289
  · decide +kernel

theorem part2446 : scan (.fork 59 deck) 1 7 6 f2446 3 1546 754 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46479
  · apply takeCell
    · decide +kernel
    · exact part46480
  · apply takeCell
    · decide +kernel
    · exact part46481
  · apply takeCell
    · decide +kernel
    · exact part46482
  · apply takeCell
    · decide +kernel
    · exact part46483
  · apply takeCell
    · decide +kernel
    · exact part46484
  · apply takeCell
    · decide +kernel
    · exact part46485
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

theorem part2447 : scan (.fork 59 deck) 1 7 6 f2447 3 1646 755 = true := by decide +kernel
theorem part46519 : scan (.fork 59 deck) 1 7 5 f46519 4 8746 7567 = true := by decide +kernel
theorem part46520 : scan (.fork 59 deck) 1 7 5 f46520 4 9746 7568 = true := by decide +kernel
theorem part46521 : scan (.fork 59 deck) 1 7 5 f46521 4 10746 7569 = true := by decide +kernel
theorem part46522 : scan (.fork 59 deck) 1 7 5 f46522 4 11746 7570 = true := by decide +kernel
theorem part46523 : scan (.fork 59 deck) 1 7 5 f46523 4 12746 7571 = true := by decide +kernel
theorem part46524 : scan (.fork 59 deck) 1 7 5 f46524 4 13746 7572 = true := by decide +kernel
theorem part46525 : scan (.fork 59 deck) 1 7 5 f46525 4 14746 7573 = true := by decide +kernel
theorem part46526 : scan (.fork 59 deck) 1 7 5 f46526 4 15746 7574 = true := by decide +kernel
theorem part46527 : scan (.fork 59 deck) 1 7 5 f46527 4 16746 7575 = true := by decide +kernel
theorem part46528 : scan (.fork 59 deck) 1 7 5 f46528 4 17746 7576 = true := by decide +kernel
theorem part46529 : scan (.fork 59 deck) 1 7 5 f46529 4 18746 7577 = true := by decide +kernel
theorem part2448 : scan (.fork 59 deck) 1 7 6 f2448 3 1746 756 = true := by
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
    · exact part46519
  · apply takeCell
    · decide +kernel
    · exact part46520
  · apply takeCell
    · decide +kernel
    · exact part46521
  · apply takeCell
    · decide +kernel
    · exact part46522
  · apply takeCell
    · decide +kernel
    · exact part46523
  · apply takeCell
    · decide +kernel
    · exact part46524
  · apply takeCell
    · decide +kernel
    · exact part46525
  · apply takeCell
    · decide +kernel
    · exact part46526
  · apply takeCell
    · decide +kernel
    · exact part46527
  · apply takeCell
    · decide +kernel
    · exact part46528
  · apply takeCell
    · decide +kernel
    · exact part46529
  · decide +kernel

theorem part46536 : scan (.fork 59 deck) 1 7 5 f46536 4 6846 7575 = true := by decide +kernel
theorem part46539 : scan (.fork 59 deck) 1 7 5 f46539 4 9846 7578 = true := by decide +kernel
theorem part46541 : scan (.fork 59 deck) 1 7 5 f46541 4 11846 7580 = true := by decide +kernel
theorem part46542 : scan (.fork 59 deck) 1 7 5 f46542 4 12846 7581 = true := by decide +kernel
theorem part46544 : scan (.fork 59 deck) 1 7 5 f46544 4 14846 7583 = true := by decide +kernel
theorem part46545 : scan (.fork 59 deck) 1 7 5 f46545 4 15846 7584 = true := by decide +kernel
theorem part46546 : scan (.fork 59 deck) 1 7 5 f46546 4 16846 7585 = true := by decide +kernel
theorem part46548 : scan (.fork 59 deck) 1 7 5 f46548 4 18846 7587 = true := by decide +kernel
theorem part46549 : scan (.fork 59 deck) 1 7 5 f46549 4 19846 7588 = true := by decide +kernel
theorem part2449 : scan (.fork 59 deck) 1 7 6 f2449 3 1846 757 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46536
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46539
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46541
  · apply takeCell
    · decide +kernel
    · exact part46542
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46544
  · apply takeCell
    · decide +kernel
    · exact part46545
  · apply takeCell
    · decide +kernel
    · exact part46546
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46548
  · apply takeCell
    · decide +kernel
    · exact part46549

theorem part46550 : scan (.fork 59 deck) 1 7 5 f46550 4 1946 7580 = true := by decide +kernel
theorem part46551 : scan (.fork 59 deck) 1 7 5 f46551 4 2946 7581 = true := by decide +kernel
theorem part46552 : scan (.fork 59 deck) 1 7 5 f46552 4 3946 7582 = true := by decide +kernel
theorem part46553 : scan (.fork 59 deck) 1 7 5 f46553 4 4946 7583 = true := by decide +kernel
theorem part884530 : scan (.fork 59 deck) 1 7 4 f884530 5 45946 75844 = true := by decide +kernel
theorem part884531 : scan (.fork 59 deck) 1 7 4 f884531 5 55946 75845 = true := by decide +kernel
theorem part884532 : scan (.fork 59 deck) 1 7 4 f884532 5 65946 75846 = true := by decide +kernel
theorem part884534 : scan (.fork 59 deck) 1 7 4 f884534 5 85946 75848 = true := by decide +kernel
theorem part884536 : scan (.fork 59 deck) 1 7 4 f884536 5 105946 75850 = true := by decide +kernel
theorem part46554 : scan (.fork 59 deck) 1 7 5 f46554 4 5946 7584 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part884530
  · apply takeCell
    · decide +kernel
    · exact part884531
  · apply takeCell
    · decide +kernel
    · exact part884532
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part884534
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part884536
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part46557 : scan (.fork 59 deck) 1 7 5 f46557 4 8946 7587 = true := by decide +kernel
theorem part46558 : scan (.fork 59 deck) 1 7 5 f46558 4 9946 7588 = true := by decide +kernel
theorem part46559 : scan (.fork 59 deck) 1 7 5 f46559 4 10946 7589 = true := by decide +kernel
theorem part46560 : scan (.fork 59 deck) 1 7 5 f46560 4 11946 7590 = true := by decide +kernel
theorem part46564 : scan (.fork 59 deck) 1 7 5 f46564 4 15946 7594 = true := by decide +kernel
theorem part46566 : scan (.fork 59 deck) 1 7 5 f46566 4 17946 7596 = true := by decide +kernel
theorem part2450 : scan (.fork 59 deck) 1 7 6 f2450 3 1946 758 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part46550
  · apply takeCell
    · decide +kernel
    · exact part46551
  · apply takeCell
    · decide +kernel
    · exact part46552
  · apply takeCell
    · decide +kernel
    · exact part46553
  · apply takeCell
    · decide +kernel
    · exact part46554
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46557
  · apply takeCell
    · decide +kernel
    · exact part46558
  · apply takeCell
    · decide +kernel
    · exact part46559
  · apply takeCell
    · decide +kernel
    · exact part46560
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46564
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46566
  · decide +kernel
  · decide +kernel

theorem part128 : scan (.fork 59 deck) 1 7 7 f128 2 146 74 = true := by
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
    · exact part2439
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

theorem part2451 : scan (.fork 59 deck) 1 7 6 f2451 3 156 750 = true := by decide +kernel
theorem part2452 : scan (.fork 59 deck) 1 7 6 f2452 3 256 751 = true := by decide +kernel
theorem part2453 : scan (.fork 59 deck) 1 7 6 f2453 3 356 752 = true := by decide +kernel
theorem part2454 : scan (.fork 59 deck) 1 7 6 f2454 3 456 753 = true := by decide +kernel
theorem part2455 : scan (.fork 59 deck) 1 7 6 f2455 3 556 754 = true := by decide +kernel
theorem part2456 : scan (.fork 59 deck) 1 7 6 f2456 3 656 755 = true := by decide +kernel
theorem part46747 : scan (.fork 59 deck) 1 7 5 f46747 4 8056 7597 = true := by decide +kernel
theorem part46749 : scan (.fork 59 deck) 1 7 5 f46749 4 10056 7599 = true := by decide +kernel
theorem part46750 : scan (.fork 59 deck) 1 7 5 f46750 4 11056 7600 = true := by decide +kernel
theorem part2460 : scan (.fork 59 deck) 1 7 6 f2460 3 1056 759 = true := by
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
    · exact part46747
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part46749
  · apply takeCell
    · decide +kernel
    · exact part46750
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part129 : scan (.fork 59 deck) 1 7 7 f129 2 156 75 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part2451
  · apply takeCell
    · decide +kernel
    · exact part2452
  · apply takeCell
    · decide +kernel
    · exact part2453
  · apply takeCell
    · decide +kernel
    · exact part2454
  · apply takeCell
    · decide +kernel
    · exact part2455
  · apply takeCell
    · decide +kernel
    · exact part2456
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2460
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2482 : scan (.fork 59 deck) 1 7 6 f2482 3 1366 772 = true := by decide +kernel
theorem part47200 : scan (.fork 59 deck) 1 7 5 f47200 4 5566 7744 = true := by decide +kernel
theorem part47202 : scan (.fork 59 deck) 1 7 5 f47202 4 7566 7746 = true := by decide +kernel
theorem part47204 : scan (.fork 59 deck) 1 7 5 f47204 4 9566 7748 = true := by decide +kernel
theorem part47208 : scan (.fork 59 deck) 1 7 5 f47208 4 13566 7752 = true := by decide +kernel
theorem part2484 : scan (.fork 59 deck) 1 7 6 f2484 3 1566 774 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47200
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47202
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47204
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47208
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2485 : scan (.fork 59 deck) 1 7 6 f2485 3 1666 775 = true := by decide +kernel
theorem part2486 : scan (.fork 59 deck) 1 7 6 f2486 3 1766 776 = true := by decide +kernel
theorem part2488 : scan (.fork 59 deck) 1 7 6 f2488 3 1966 778 = true := by decide +kernel
theorem part130 : scan (.fork 59 deck) 1 7 7 f130 2 166 76 = true := by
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
    · exact part2482
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2484
  · apply takeCell
    · decide +kernel
    · exact part2485
  · apply takeCell
    · decide +kernel
    · exact part2486
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2488

theorem part2490 : scan (.fork 59 deck) 1 7 6 f2490 3 276 771 = true := by decide +kernel
theorem part2491 : scan (.fork 59 deck) 1 7 6 f2491 3 376 772 = true := by decide +kernel
theorem part2492 : scan (.fork 59 deck) 1 7 6 f2492 3 476 773 = true := by decide +kernel
theorem part47391 : scan (.fork 59 deck) 1 7 5 f47391 4 5676 7755 = true := by decide +kernel
theorem part900448 : scan (.fork 59 deck) 1 7 4 f900448 5 6676 77560 = true := by decide +kernel
theorem part900449 : scan (.fork 59 deck) 1 7 4 f900449 5 16676 77561 = true := by decide +kernel
theorem part900450 : scan (.fork 59 deck) 1 7 4 f900450 5 26676 77562 = true := by decide +kernel
theorem part900451 : scan (.fork 59 deck) 1 7 4 f900451 5 36676 77563 = true := by decide +kernel
theorem part900452 : scan (.fork 59 deck) 1 7 4 f900452 5 46676 77564 = true := by decide +kernel
theorem part47392 : scan (.fork 59 deck) 1 7 5 f47392 4 6676 7756 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part900448
  · apply takeCell
    · decide +kernel
    · exact part900449
  · apply takeCell
    · decide +kernel
    · exact part900450
  · apply takeCell
    · decide +kernel
    · exact part900451
  · apply takeCell
    · decide +kernel
    · exact part900452
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2494 : scan (.fork 59 deck) 1 7 6 f2494 3 676 775 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47391
  · apply takeCell
    · decide +kernel
    · exact part47392
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2495 : scan (.fork 59 deck) 1 7 6 f2495 3 776 776 = true := by decide +kernel
theorem part47425 : scan (.fork 59 deck) 1 7 5 f47425 4 1876 7771 = true := by decide +kernel
theorem part47426 : scan (.fork 59 deck) 1 7 5 f47426 4 2876 7772 = true := by decide +kernel
theorem part47430 : scan (.fork 59 deck) 1 7 5 f47430 4 6876 7776 = true := by decide +kernel
theorem part47436 : scan (.fork 59 deck) 1 7 5 f47436 4 12876 7782 = true := by decide +kernel
theorem part2496 : scan (.fork 59 deck) 1 7 6 f2496 3 876 777 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47425
  · apply takeCell
    · decide +kernel
    · exact part47426
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47430
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47436
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part47476 : scan (.fork 59 deck) 1 7 5 f47476 4 15076 7804 = true := by decide +kernel
theorem part47480 : scan (.fork 59 deck) 1 7 5 f47480 4 19076 7808 = true := by decide +kernel
theorem part2498 : scan (.fork 59 deck) 1 7 6 f2498 3 1076 779 = true := by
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
    · exact part47476
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47480

theorem part2499 : scan (.fork 59 deck) 1 7 6 f2499 3 1176 780 = true := by decide +kernel
theorem part131 : scan (.fork 59 deck) 1 7 7 f131 2 176 77 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2490
  · apply takeCell
    · decide +kernel
    · exact part2491
  · apply takeCell
    · decide +kernel
    · exact part2492
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2494
  · apply takeCell
    · decide +kernel
    · exact part2495
  · apply takeCell
    · decide +kernel
    · exact part2496
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part2498
  · apply takeCell
    · decide +kernel
    · exact part2499
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2508 : scan (.fork 59 deck) 1 7 6 f2508 3 186 780 = true := by decide +kernel
theorem part47674 : scan (.fork 59 deck) 1 7 5 f47674 4 3286 7813 = true := by decide +kernel
theorem part47675 : scan (.fork 59 deck) 1 7 5 f47675 4 4286 7814 = true := by decide +kernel
theorem part47678 : scan (.fork 59 deck) 1 7 5 f47678 4 7286 7817 = true := by decide +kernel
theorem part47680 : scan (.fork 59 deck) 1 7 5 f47680 4 9286 7819 = true := by decide +kernel
theorem part47683 : scan (.fork 59 deck) 1 7 5 f47683 4 12286 7822 = true := by decide +kernel
theorem part47687 : scan (.fork 59 deck) 1 7 5 f47687 4 16286 7826 = true := by decide +kernel
theorem part2509 : scan (.fork 59 deck) 1 7 6 f2509 3 286 781 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47674
  · apply takeCell
    · decide +kernel
    · exact part47675
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47678
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47680
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47683
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47687
  · decide +kernel
  · decide +kernel

theorem part2510 : scan (.fork 59 deck) 1 7 6 f2510 3 386 782 = true := by decide +kernel
theorem part2512 : scan (.fork 59 deck) 1 7 6 f2512 3 586 784 = true := by decide +kernel
theorem part47749 : scan (.fork 59 deck) 1 7 5 f47749 4 2686 7852 = true := by decide +kernel
theorem part47750 : scan (.fork 59 deck) 1 7 5 f47750 4 3686 7853 = true := by decide +kernel
theorem part47751 : scan (.fork 59 deck) 1 7 5 f47751 4 4686 7854 = true := by decide +kernel
theorem part47756 : scan (.fork 59 deck) 1 7 5 f47756 4 9686 7859 = true := by decide +kernel
theorem part47759 : scan (.fork 59 deck) 1 7 5 f47759 4 12686 7862 = true := by decide +kernel
theorem part2513 : scan (.fork 59 deck) 1 7 6 f2513 3 686 785 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47749
  · apply takeCell
    · decide +kernel
    · exact part47750
  · apply takeCell
    · decide +kernel
    · exact part47751
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47756
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47759
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part47766 : scan (.fork 59 deck) 1 7 5 f47766 4 786 7860 = true := by decide +kernel
theorem part47770 : scan (.fork 59 deck) 1 7 5 f47770 4 4786 7864 = true := by decide +kernel
theorem part47774 : scan (.fork 59 deck) 1 7 5 f47774 4 8786 7868 = true := by decide +kernel
theorem part47775 : scan (.fork 59 deck) 1 7 5 f47775 4 9786 7869 = true := by decide +kernel
theorem part2514 : scan (.fork 59 deck) 1 7 6 f2514 3 786 786 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part47766
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47770
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47774
  · apply takeCell
    · decide +kernel
    · exact part47775
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2517 : scan (.fork 59 deck) 1 7 6 f2517 3 1086 789 = true := by decide +kernel
theorem part47842 : scan (.fork 59 deck) 1 7 5 f47842 4 1186 7900 = true := by decide +kernel
theorem part47846 : scan (.fork 59 deck) 1 7 5 f47846 4 5186 7904 = true := by decide +kernel
theorem part47850 : scan (.fork 59 deck) 1 7 5 f47850 4 9186 7908 = true := by decide +kernel
theorem part47854 : scan (.fork 59 deck) 1 7 5 f47854 4 13186 7912 = true := by decide +kernel
theorem part47855 : scan (.fork 59 deck) 1 7 5 f47855 4 14186 7913 = true := by decide +kernel
theorem part47860 : scan (.fork 59 deck) 1 7 5 f47860 4 19186 7918 = true := by decide +kernel
theorem part2518 : scan (.fork 59 deck) 1 7 6 f2518 3 1186 790 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part47842
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47846
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47850
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47854
  · apply takeCell
    · decide +kernel
    · exact part47855
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47860

theorem part47861 : scan (.fork 59 deck) 1 7 5 f47861 4 1286 7910 = true := by decide +kernel
theorem part47869 : scan (.fork 59 deck) 1 7 5 f47869 4 9286 7918 = true := by decide +kernel
theorem part47870 : scan (.fork 59 deck) 1 7 5 f47870 4 10286 7919 = true := by decide +kernel
theorem part47872 : scan (.fork 59 deck) 1 7 5 f47872 4 12286 7921 = true := by decide +kernel
theorem part47874 : scan (.fork 59 deck) 1 7 5 f47874 4 14286 7923 = true := by decide +kernel
theorem part47878 : scan (.fork 59 deck) 1 7 5 f47878 4 18286 7927 = true := by decide +kernel
theorem part2519 : scan (.fork 59 deck) 1 7 6 f2519 3 1286 791 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part47861
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47869
  · apply takeCell
    · decide +kernel
    · exact part47870
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47872
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47874
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47878
  · decide +kernel

theorem part47880 : scan (.fork 59 deck) 1 7 5 f47880 4 1386 7920 = true := by decide +kernel
theorem part47882 : scan (.fork 59 deck) 1 7 5 f47882 4 3386 7922 = true := by decide +kernel
theorem part47884 : scan (.fork 59 deck) 1 7 5 f47884 4 5386 7924 = true := by decide +kernel
theorem part47886 : scan (.fork 59 deck) 1 7 5 f47886 4 7386 7926 = true := by decide +kernel
theorem part47888 : scan (.fork 59 deck) 1 7 5 f47888 4 9386 7928 = true := by decide +kernel
theorem part47889 : scan (.fork 59 deck) 1 7 5 f47889 4 10386 7929 = true := by decide +kernel
theorem part2520 : scan (.fork 59 deck) 1 7 6 f2520 3 1386 792 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part47880
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47884
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47886
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47888
  · apply takeCell
    · decide +kernel
    · exact part47889
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part2521 : scan (.fork 59 deck) 1 7 6 f2521 3 1486 793 = true := by decide +kernel
theorem part47918 : scan (.fork 59 deck) 1 7 5 f47918 4 1586 7940 = true := by decide +kernel
theorem part47920 : scan (.fork 59 deck) 1 7 5 f47920 4 3586 7942 = true := by decide +kernel
theorem part47922 : scan (.fork 59 deck) 1 7 5 f47922 4 5586 7944 = true := by decide +kernel
theorem part47923 : scan (.fork 59 deck) 1 7 5 f47923 4 6586 7945 = true := by decide +kernel
theorem part47924 : scan (.fork 59 deck) 1 7 5 f47924 4 7586 7946 = true := by decide +kernel
theorem part47925 : scan (.fork 59 deck) 1 7 5 f47925 4 8586 7947 = true := by decide +kernel
theorem part47926 : scan (.fork 59 deck) 1 7 5 f47926 4 9586 7948 = true := by decide +kernel
theorem part47927 : scan (.fork 59 deck) 1 7 5 f47927 4 10586 7949 = true := by decide +kernel
theorem part47930 : scan (.fork 59 deck) 1 7 5 f47930 4 13586 7952 = true := by decide +kernel
theorem part47934 : scan (.fork 59 deck) 1 7 5 f47934 4 17586 7956 = true := by decide +kernel
theorem part47935 : scan (.fork 59 deck) 1 7 5 f47935 4 18586 7957 = true := by decide +kernel
theorem part2522 : scan (.fork 59 deck) 1 7 6 f2522 3 1586 794 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part47918
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47920
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47922
  · apply takeCell
    · decide +kernel
    · exact part47923
  · apply takeCell
    · decide +kernel
    · exact part47924
  · apply takeCell
    · decide +kernel
    · exact part47925
  · apply takeCell
    · decide +kernel
    · exact part47926
  · apply takeCell
    · decide +kernel
    · exact part47927
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47930
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47934
  · apply takeCell
    · decide +kernel
    · exact part47935
  · decide +kernel

theorem part2524 : scan (.fork 59 deck) 1 7 6 f2524 3 1786 796 = true := by decide +kernel
theorem part2525 : scan (.fork 59 deck) 1 7 6 f2525 3 1886 797 = true := by decide +kernel
theorem part47994 : scan (.fork 59 deck) 1 7 5 f47994 4 1986 7980 = true := by decide +kernel
theorem part47998 : scan (.fork 59 deck) 1 7 5 f47998 4 5986 7984 = true := by decide +kernel
theorem part48001 : scan (.fork 59 deck) 1 7 5 f48001 4 8986 7987 = true := by decide +kernel
theorem part48002 : scan (.fork 59 deck) 1 7 5 f48002 4 9986 7988 = true := by decide +kernel
theorem part48006 : scan (.fork 59 deck) 1 7 5 f48006 4 13986 7992 = true := by decide +kernel
theorem part48010 : scan (.fork 59 deck) 1 7 5 f48010 4 17986 7996 = true := by decide +kernel
theorem part48012 : scan (.fork 59 deck) 1 7 5 f48012 4 19986 7998 = true := by decide +kernel
theorem part2526 : scan (.fork 59 deck) 1 7 6 f2526 3 1986 798 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part47994
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part47998
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48001
  · apply takeCell
    · decide +kernel
    · exact part48002
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48006
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48010
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part48012

theorem part132 : scan (.fork 59 deck) 1 7 7 f132 2 186 78 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part2517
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

theorem part6 : scan (.fork 59 deck) 1 7 8 f6 1 6 6 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part114
  · apply takeCell
    · decide +kernel
    · exact part115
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

end FourPhase.Prefix.Numeric.CardsSeven
