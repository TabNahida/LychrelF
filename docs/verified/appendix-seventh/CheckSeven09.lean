import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part3256 : scan (.fork 59 deck) 1 7 6 f3256 3 709 907 = true := by decide +kernel
theorem part3257 : scan (.fork 59 deck) 1 7 6 f3257 3 809 908 = true := by decide +kernel
theorem part61906 : scan (.fork 59 deck) 1 7 5 f61906 4 4909 9094 = true := by decide +kernel
theorem part61907 : scan (.fork 59 deck) 1 7 5 f61907 4 5909 9095 = true := by decide +kernel
theorem part61909 : scan (.fork 59 deck) 1 7 5 f61909 4 7909 9097 = true := by decide +kernel
theorem part61910 : scan (.fork 59 deck) 1 7 5 f61910 4 8909 9098 = true := by decide +kernel
theorem part61913 : scan (.fork 59 deck) 1 7 5 f61913 4 11909 9101 = true := by decide +kernel
theorem part61915 : scan (.fork 59 deck) 1 7 5 f61915 4 13909 9103 = true := by decide +kernel
theorem part61916 : scan (.fork 59 deck) 1 7 5 f61916 4 14909 9104 = true := by decide +kernel
theorem part3258 : scan (.fork 59 deck) 1 7 6 f3258 3 909 909 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61906
  · apply takeCell
    · decide +kernel
    · exact part61907
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61909
  · apply takeCell
    · decide +kernel
    · exact part61910
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61913
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part61915
  · apply takeCell
    · decide +kernel
    · exact part61916
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3259 : scan (.fork 59 deck) 1 7 6 f3259 3 1009 910 = true := by decide +kernel
theorem part3260 : scan (.fork 59 deck) 1 7 6 f3260 3 1109 911 = true := by decide +kernel
theorem part3262 : scan (.fork 59 deck) 1 7 6 f3262 3 1309 913 = true := by decide +kernel
theorem part61997 : scan (.fork 59 deck) 1 7 5 f61997 4 1409 9140 = true := by decide +kernel
theorem part62002 : scan (.fork 59 deck) 1 7 5 f62002 4 6409 9145 = true := by decide +kernel
theorem part1178114 : scan (.fork 59 deck) 1 7 4 f1178114 5 10409 91490 = true := by decide +kernel
theorem part1178116 : scan (.fork 59 deck) 1 7 4 f1178116 5 30409 91492 = true := by decide +kernel
theorem part1178123 : scan (.fork 59 deck) 1 7 4 f1178123 5 100409 91499 = true := by decide +kernel
theorem part1178129 : scan (.fork 59 deck) 1 7 4 f1178129 5 160409 91505 = true := by decide +kernel
theorem part1178131 : scan (.fork 59 deck) 1 7 4 f1178131 5 180409 91507 = true := by decide +kernel
theorem part62006 : scan (.fork 59 deck) 1 7 5 f62006 4 10409 9149 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1178114
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1178116
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1178123
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1178129
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1178131
  · decide +kernel

theorem part3263 : scan (.fork 59 deck) 1 7 6 f3263 3 1409 914 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part61997
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62002
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62006
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3265 : scan (.fork 59 deck) 1 7 6 f3265 3 1609 916 = true := by decide +kernel
theorem part3266 : scan (.fork 59 deck) 1 7 6 f3266 3 1709 917 = true := by decide +kernel
theorem part3267 : scan (.fork 59 deck) 1 7 6 f3267 3 1809 918 = true := by decide +kernel
theorem part171 : scan (.fork 59 deck) 1 7 7 f171 2 9 90 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3260
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3262
  · apply takeCell
    · decide +kernel
    · exact part3263
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3265
  · apply takeCell
    · decide +kernel
    · exact part3266
  · apply takeCell
    · decide +kernel
    · exact part3267

theorem part3268 : scan (.fork 59 deck) 1 7 6 f3268 3 19 910 = true := by decide +kernel
theorem part3269 : scan (.fork 59 deck) 1 7 6 f3269 3 119 911 = true := by decide +kernel
theorem part3270 : scan (.fork 59 deck) 1 7 6 f3270 3 219 912 = true := by decide +kernel
theorem part3273 : scan (.fork 59 deck) 1 7 6 f3273 3 519 915 = true := by decide +kernel
theorem part3274 : scan (.fork 59 deck) 1 7 6 f3274 3 619 916 = true := by decide +kernel
theorem part3276 : scan (.fork 59 deck) 1 7 6 f3276 3 819 918 = true := by decide +kernel
theorem part3277 : scan (.fork 59 deck) 1 7 6 f3277 3 919 919 = true := by decide +kernel
theorem part62285 : scan (.fork 59 deck) 1 7 5 f62285 4 4019 9203 = true := by decide +kernel
theorem part62287 : scan (.fork 59 deck) 1 7 5 f62287 4 6019 9205 = true := by decide +kernel
theorem part62290 : scan (.fork 59 deck) 1 7 5 f62290 4 9019 9208 = true := by decide +kernel
theorem part62291 : scan (.fork 59 deck) 1 7 5 f62291 4 10019 9209 = true := by decide +kernel
theorem part62294 : scan (.fork 59 deck) 1 7 5 f62294 4 13019 9212 = true := by decide +kernel
theorem part62298 : scan (.fork 59 deck) 1 7 5 f62298 4 17019 9216 = true := by decide +kernel
theorem part3278 : scan (.fork 59 deck) 1 7 6 f3278 3 1019 920 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62285
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62287
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62290
  · apply takeCell
    · decide +kernel
    · exact part62291
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62294
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62298
  · decide +kernel
  · decide +kernel

theorem part3279 : scan (.fork 59 deck) 1 7 6 f3279 3 1119 921 = true := by decide +kernel
theorem part62323 : scan (.fork 59 deck) 1 7 5 f62323 4 4219 9223 = true := by decide +kernel
theorem part62324 : scan (.fork 59 deck) 1 7 5 f62324 4 5219 9224 = true := by decide +kernel
theorem part62330 : scan (.fork 59 deck) 1 7 5 f62330 4 11219 9230 = true := by decide +kernel
theorem part62332 : scan (.fork 59 deck) 1 7 5 f62332 4 13219 9232 = true := by decide +kernel
theorem part62334 : scan (.fork 59 deck) 1 7 5 f62334 4 15219 9234 = true := by decide +kernel
theorem part62335 : scan (.fork 59 deck) 1 7 5 f62335 4 16219 9235 = true := by decide +kernel
theorem part62338 : scan (.fork 59 deck) 1 7 5 f62338 4 19219 9238 = true := by decide +kernel
theorem part3280 : scan (.fork 59 deck) 1 7 6 f3280 3 1219 922 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62323
  · apply takeCell
    · decide +kernel
    · exact part62324
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62330
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62332
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62334
  · apply takeCell
    · decide +kernel
    · exact part62335
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62338

theorem part62340 : scan (.fork 59 deck) 1 7 5 f62340 4 2319 9231 = true := by decide +kernel
theorem part62342 : scan (.fork 59 deck) 1 7 5 f62342 4 4319 9233 = true := by decide +kernel
theorem part62343 : scan (.fork 59 deck) 1 7 5 f62343 4 5319 9234 = true := by decide +kernel
theorem part62344 : scan (.fork 59 deck) 1 7 5 f62344 4 6319 9235 = true := by decide +kernel
theorem part62346 : scan (.fork 59 deck) 1 7 5 f62346 4 8319 9237 = true := by decide +kernel
theorem part62348 : scan (.fork 59 deck) 1 7 5 f62348 4 10319 9239 = true := by decide +kernel
theorem part62350 : scan (.fork 59 deck) 1 7 5 f62350 4 12319 9241 = true := by decide +kernel
theorem part62351 : scan (.fork 59 deck) 1 7 5 f62351 4 13319 9242 = true := by decide +kernel
theorem part62352 : scan (.fork 59 deck) 1 7 5 f62352 4 14319 9243 = true := by decide +kernel
theorem part62355 : scan (.fork 59 deck) 1 7 5 f62355 4 17319 9246 = true := by decide +kernel
theorem part62357 : scan (.fork 59 deck) 1 7 5 f62357 4 19319 9248 = true := by decide +kernel
theorem part3281 : scan (.fork 59 deck) 1 7 6 f3281 3 1319 923 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62340
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62342
  · apply takeCell
    · decide +kernel
    · exact part62343
  · apply takeCell
    · decide +kernel
    · exact part62344
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62346
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62348
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62350
  · apply takeCell
    · decide +kernel
    · exact part62351
  · apply takeCell
    · decide +kernel
    · exact part62352
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62355
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62357

theorem part3285 : scan (.fork 59 deck) 1 7 6 f3285 3 1719 927 = true := by decide +kernel
theorem part3286 : scan (.fork 59 deck) 1 7 6 f3286 3 1819 928 = true := by decide +kernel
theorem part172 : scan (.fork 59 deck) 1 7 7 f172 2 19 91 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3268
  · apply takeCell
    · decide +kernel
    · exact part3269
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
  · apply takeCell
    · decide +kernel
    · exact part3277
  · apply takeCell
    · decide +kernel
    · exact part3278
  · apply takeCell
    · decide +kernel
    · exact part3279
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

theorem part3294 : scan (.fork 59 deck) 1 7 6 f3294 3 729 927 = true := by decide +kernel
theorem part3295 : scan (.fork 59 deck) 1 7 6 f3295 3 829 928 = true := by decide +kernel
theorem part62628 : scan (.fork 59 deck) 1 7 5 f62628 4 4929 9294 = true := by decide +kernel
theorem part62633 : scan (.fork 59 deck) 1 7 5 f62633 4 9929 9299 = true := by decide +kernel
theorem part62635 : scan (.fork 59 deck) 1 7 5 f62635 4 11929 9301 = true := by decide +kernel
theorem part62638 : scan (.fork 59 deck) 1 7 5 f62638 4 14929 9304 = true := by decide +kernel
theorem part62640 : scan (.fork 59 deck) 1 7 5 f62640 4 16929 9306 = true := by decide +kernel
theorem part62642 : scan (.fork 59 deck) 1 7 5 f62642 4 18929 9308 = true := by decide +kernel
theorem part3296 : scan (.fork 59 deck) 1 7 6 f3296 3 929 929 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62628
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62633
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62635
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62638
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62640
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62642

theorem part3301 : scan (.fork 59 deck) 1 7 6 f3301 3 1429 934 = true := by decide +kernel
theorem part1192022 : scan (.fork 59 deck) 1 7 4 f1192022 5 1529 93500 = true := by decide +kernel
theorem part1192024 : scan (.fork 59 deck) 1 7 4 f1192024 5 21529 93502 = true := by decide +kernel
theorem part1192030 : scan (.fork 59 deck) 1 7 4 f1192030 5 81529 93508 = true := by decide +kernel
theorem part1192031 : scan (.fork 59 deck) 1 7 4 f1192031 5 91529 93509 = true := by decide +kernel
theorem part1192034 : scan (.fork 59 deck) 1 7 4 f1192034 5 121529 93512 = true := by decide +kernel
theorem part1192035 : scan (.fork 59 deck) 1 7 4 f1192035 5 131529 93513 = true := by decide +kernel
theorem part1192038 : scan (.fork 59 deck) 1 7 4 f1192038 5 161529 93516 = true := by decide +kernel
theorem part62738 : scan (.fork 59 deck) 1 7 5 f62738 4 1529 9350 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1192022
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1192024
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1192030
  · apply takeCell
    · decide +kernel
    · exact part1192031
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1192034
  · apply takeCell
    · decide +kernel
    · exact part1192035
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1192038
  · decide +kernel
  · decide +kernel

theorem part62740 : scan (.fork 59 deck) 1 7 5 f62740 4 3529 9352 = true := by decide +kernel
theorem part62741 : scan (.fork 59 deck) 1 7 5 f62741 4 4529 9353 = true := by decide +kernel
theorem part62742 : scan (.fork 59 deck) 1 7 5 f62742 4 5529 9354 = true := by decide +kernel
theorem part62743 : scan (.fork 59 deck) 1 7 5 f62743 4 6529 9355 = true := by decide +kernel
theorem part62744 : scan (.fork 59 deck) 1 7 5 f62744 4 7529 9356 = true := by decide +kernel
theorem part62745 : scan (.fork 59 deck) 1 7 5 f62745 4 8529 9357 = true := by decide +kernel
theorem part62746 : scan (.fork 59 deck) 1 7 5 f62746 4 9529 9358 = true := by decide +kernel
theorem part62747 : scan (.fork 59 deck) 1 7 5 f62747 4 10529 9359 = true := by decide +kernel
theorem part62748 : scan (.fork 59 deck) 1 7 5 f62748 4 11529 9360 = true := by decide +kernel
theorem part62749 : scan (.fork 59 deck) 1 7 5 f62749 4 12529 9361 = true := by decide +kernel
theorem part62753 : scan (.fork 59 deck) 1 7 5 f62753 4 16529 9365 = true := by decide +kernel
theorem part3302 : scan (.fork 59 deck) 1 7 6 f3302 3 1529 935 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part62738
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62740
  · apply takeCell
    · decide +kernel
    · exact part62741
  · apply takeCell
    · decide +kernel
    · exact part62742
  · apply takeCell
    · decide +kernel
    · exact part62743
  · apply takeCell
    · decide +kernel
    · exact part62744
  · apply takeCell
    · decide +kernel
    · exact part62745
  · apply takeCell
    · decide +kernel
    · exact part62746
  · apply takeCell
    · decide +kernel
    · exact part62747
  · apply takeCell
    · decide +kernel
    · exact part62748
  · apply takeCell
    · decide +kernel
    · exact part62749
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62753
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3304 : scan (.fork 59 deck) 1 7 6 f3304 3 1729 937 = true := by decide +kernel
theorem part3305 : scan (.fork 59 deck) 1 7 6 f3305 3 1829 938 = true := by decide +kernel
theorem part173 : scan (.fork 59 deck) 1 7 7 f173 2 29 92 = true := by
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
    · exact part3294
  · apply takeCell
    · decide +kernel
    · exact part3295
  · apply takeCell
    · decide +kernel
    · exact part3296
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3301
  · apply takeCell
    · decide +kernel
    · exact part3302
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3304
  · apply takeCell
    · decide +kernel
    · exact part3305

theorem part62814 : scan (.fork 59 deck) 1 7 5 f62814 4 39 9300 = true := by decide +kernel
theorem part62816 : scan (.fork 59 deck) 1 7 5 f62816 4 2039 9302 = true := by decide +kernel
theorem part62817 : scan (.fork 59 deck) 1 7 5 f62817 4 3039 9303 = true := by decide +kernel
theorem part62818 : scan (.fork 59 deck) 1 7 5 f62818 4 4039 9304 = true := by decide +kernel
theorem part62819 : scan (.fork 59 deck) 1 7 5 f62819 4 5039 9305 = true := by decide +kernel
theorem part3306 : scan (.fork 59 deck) 1 7 6 f3306 3 39 930 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part62814
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62816
  · apply takeCell
    · decide +kernel
    · exact part62817
  · apply takeCell
    · decide +kernel
    · exact part62818
  · apply takeCell
    · decide +kernel
    · exact part62819
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part62839 : scan (.fork 59 deck) 1 7 5 f62839 4 6139 9316 = true := by decide +kernel
theorem part62840 : scan (.fork 59 deck) 1 7 5 f62840 4 7139 9317 = true := by decide +kernel
theorem part62842 : scan (.fork 59 deck) 1 7 5 f62842 4 9139 9319 = true := by decide +kernel
theorem part62850 : scan (.fork 59 deck) 1 7 5 f62850 4 17139 9327 = true := by decide +kernel
theorem part62851 : scan (.fork 59 deck) 1 7 5 f62851 4 18139 9328 = true := by decide +kernel
theorem part3307 : scan (.fork 59 deck) 1 7 6 f3307 3 139 931 = true := by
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
    · exact part62839
  · apply takeCell
    · decide +kernel
    · exact part62840
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62842
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62850
  · apply takeCell
    · decide +kernel
    · exact part62851

theorem part62852 : scan (.fork 59 deck) 1 7 5 f62852 4 239 9320 = true := by decide +kernel
theorem part62854 : scan (.fork 59 deck) 1 7 5 f62854 4 2239 9322 = true := by decide +kernel
theorem part62856 : scan (.fork 59 deck) 1 7 5 f62856 4 4239 9324 = true := by decide +kernel
theorem part62858 : scan (.fork 59 deck) 1 7 5 f62858 4 6239 9326 = true := by decide +kernel
theorem part62859 : scan (.fork 59 deck) 1 7 5 f62859 4 7239 9327 = true := by decide +kernel
theorem part3308 : scan (.fork 59 deck) 1 7 6 f3308 3 239 932 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part62852
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62854
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62856
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62858
  · apply takeCell
    · decide +kernel
    · exact part62859
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3309 : scan (.fork 59 deck) 1 7 6 f3309 3 339 933 = true := by decide +kernel
theorem part62890 : scan (.fork 59 deck) 1 7 5 f62890 4 439 9340 = true := by decide +kernel
theorem part62891 : scan (.fork 59 deck) 1 7 5 f62891 4 1439 9341 = true := by decide +kernel
theorem part62894 : scan (.fork 59 deck) 1 7 5 f62894 4 4439 9344 = true := by decide +kernel
theorem part62896 : scan (.fork 59 deck) 1 7 5 f62896 4 6439 9346 = true := by decide +kernel
theorem part62898 : scan (.fork 59 deck) 1 7 5 f62898 4 8439 9348 = true := by decide +kernel
theorem part62899 : scan (.fork 59 deck) 1 7 5 f62899 4 9439 9349 = true := by decide +kernel
theorem part3310 : scan (.fork 59 deck) 1 7 6 f3310 3 439 934 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part62890
  · apply takeCell
    · decide +kernel
    · exact part62891
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62894
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62896
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62898
  · apply takeCell
    · decide +kernel
    · exact part62899
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3311 : scan (.fork 59 deck) 1 7 6 f3311 3 539 935 = true := by decide +kernel
theorem part3312 : scan (.fork 59 deck) 1 7 6 f3312 3 639 936 = true := by decide +kernel
theorem part3313 : scan (.fork 59 deck) 1 7 6 f3313 3 739 937 = true := by decide +kernel
theorem part62966 : scan (.fork 59 deck) 1 7 5 f62966 4 839 9380 = true := by decide +kernel
theorem part62968 : scan (.fork 59 deck) 1 7 5 f62968 4 2839 9382 = true := by decide +kernel
theorem part62970 : scan (.fork 59 deck) 1 7 5 f62970 4 4839 9384 = true := by decide +kernel
theorem part62974 : scan (.fork 59 deck) 1 7 5 f62974 4 8839 9388 = true := by decide +kernel
theorem part62975 : scan (.fork 59 deck) 1 7 5 f62975 4 9839 9389 = true := by decide +kernel
theorem part62976 : scan (.fork 59 deck) 1 7 5 f62976 4 10839 9390 = true := by decide +kernel
theorem part62979 : scan (.fork 59 deck) 1 7 5 f62979 4 13839 9393 = true := by decide +kernel
theorem part3314 : scan (.fork 59 deck) 1 7 6 f3314 3 839 938 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part62966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62968
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62970
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62974
  · apply takeCell
    · decide +kernel
    · exact part62975
  · apply takeCell
    · decide +kernel
    · exact part62976
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part62979
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3318 : scan (.fork 59 deck) 1 7 6 f3318 3 1239 942 = true := by decide +kernel
theorem part174 : scan (.fork 59 deck) 1 7 7 f174 2 39 93 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3318
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part63349 : scan (.fork 59 deck) 1 7 5 f63349 4 3949 9493 = true := by decide +kernel
theorem part63350 : scan (.fork 59 deck) 1 7 5 f63350 4 4949 9494 = true := by decide +kernel
theorem part63352 : scan (.fork 59 deck) 1 7 5 f63352 4 6949 9496 = true := by decide +kernel
theorem part63353 : scan (.fork 59 deck) 1 7 5 f63353 4 7949 9497 = true := by decide +kernel
theorem part63357 : scan (.fork 59 deck) 1 7 5 f63357 4 11949 9501 = true := by decide +kernel
theorem part63360 : scan (.fork 59 deck) 1 7 5 f63360 4 14949 9504 = true := by decide +kernel
theorem part63362 : scan (.fork 59 deck) 1 7 5 f63362 4 16949 9506 = true := by decide +kernel
theorem part3334 : scan (.fork 59 deck) 1 7 6 f3334 3 949 949 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63349
  · apply takeCell
    · decide +kernel
    · exact part63350
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63352
  · apply takeCell
    · decide +kernel
    · exact part63353
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63357
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63360
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63362
  · decide +kernel
  · decide +kernel

theorem part3338 : scan (.fork 59 deck) 1 7 6 f3338 3 1349 953 = true := by decide +kernel
theorem part3339 : scan (.fork 59 deck) 1 7 6 f3339 3 1449 954 = true := by decide +kernel
theorem part3340 : scan (.fork 59 deck) 1 7 6 f3340 3 1549 955 = true := by decide +kernel
theorem part63481 : scan (.fork 59 deck) 1 7 5 f63481 4 3649 9562 = true := by decide +kernel
theorem part63483 : scan (.fork 59 deck) 1 7 5 f63483 4 5649 9564 = true := by decide +kernel
theorem part63488 : scan (.fork 59 deck) 1 7 5 f63488 4 10649 9569 = true := by decide +kernel
theorem part63489 : scan (.fork 59 deck) 1 7 5 f63489 4 11649 9570 = true := by decide +kernel
theorem part63490 : scan (.fork 59 deck) 1 7 5 f63490 4 12649 9571 = true := by decide +kernel
theorem part63495 : scan (.fork 59 deck) 1 7 5 f63495 4 17649 9576 = true := by decide +kernel
theorem part3341 : scan (.fork 59 deck) 1 7 6 f3341 3 1649 956 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63481
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63483
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63488
  · apply takeCell
    · decide +kernel
    · exact part63489
  · apply takeCell
    · decide +kernel
    · exact part63490
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63495
  · decide +kernel
  · decide +kernel

theorem part63498 : scan (.fork 59 deck) 1 7 5 f63498 4 1749 9570 = true := by decide +kernel
theorem part63499 : scan (.fork 59 deck) 1 7 5 f63499 4 2749 9571 = true := by decide +kernel
theorem part63500 : scan (.fork 59 deck) 1 7 5 f63500 4 3749 9572 = true := by decide +kernel
theorem part63502 : scan (.fork 59 deck) 1 7 5 f63502 4 5749 9574 = true := by decide +kernel
theorem part63504 : scan (.fork 59 deck) 1 7 5 f63504 4 7749 9576 = true := by decide +kernel
theorem part63506 : scan (.fork 59 deck) 1 7 5 f63506 4 9749 9578 = true := by decide +kernel
theorem part63507 : scan (.fork 59 deck) 1 7 5 f63507 4 10749 9579 = true := by decide +kernel
theorem part63508 : scan (.fork 59 deck) 1 7 5 f63508 4 11749 9580 = true := by decide +kernel
theorem part63509 : scan (.fork 59 deck) 1 7 5 f63509 4 12749 9581 = true := by decide +kernel
theorem part63511 : scan (.fork 59 deck) 1 7 5 f63511 4 14749 9583 = true := by decide +kernel
theorem part63512 : scan (.fork 59 deck) 1 7 5 f63512 4 15749 9584 = true := by decide +kernel
theorem part63514 : scan (.fork 59 deck) 1 7 5 f63514 4 17749 9586 = true := by decide +kernel
theorem part63515 : scan (.fork 59 deck) 1 7 5 f63515 4 18749 9587 = true := by decide +kernel
theorem part3342 : scan (.fork 59 deck) 1 7 6 f3342 3 1749 957 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part63498
  · apply takeCell
    · decide +kernel
    · exact part63499
  · apply takeCell
    · decide +kernel
    · exact part63500
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63502
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63504
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63506
  · apply takeCell
    · decide +kernel
    · exact part63507
  · apply takeCell
    · decide +kernel
    · exact part63508
  · apply takeCell
    · decide +kernel
    · exact part63509
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63511
  · apply takeCell
    · decide +kernel
    · exact part63512
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63514
  · apply takeCell
    · decide +kernel
    · exact part63515
  · decide +kernel

theorem part63517 : scan (.fork 59 deck) 1 7 5 f63517 4 1849 9580 = true := by decide +kernel
theorem part63522 : scan (.fork 59 deck) 1 7 5 f63522 4 6849 9585 = true := by decide +kernel
theorem part63526 : scan (.fork 59 deck) 1 7 5 f63526 4 10849 9589 = true := by decide +kernel
theorem part63530 : scan (.fork 59 deck) 1 7 5 f63530 4 14849 9593 = true := by decide +kernel
theorem part63531 : scan (.fork 59 deck) 1 7 5 f63531 4 15849 9594 = true := by decide +kernel
theorem part63532 : scan (.fork 59 deck) 1 7 5 f63532 4 16849 9595 = true := by decide +kernel
theorem part63533 : scan (.fork 59 deck) 1 7 5 f63533 4 17849 9596 = true := by decide +kernel
theorem part63534 : scan (.fork 59 deck) 1 7 5 f63534 4 18849 9597 = true := by decide +kernel
theorem part3343 : scan (.fork 59 deck) 1 7 6 f3343 3 1849 958 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part63517
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63522
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63526
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63530
  · apply takeCell
    · decide +kernel
    · exact part63531
  · apply takeCell
    · decide +kernel
    · exact part63532
  · apply takeCell
    · decide +kernel
    · exact part63533
  · apply takeCell
    · decide +kernel
    · exact part63534
  · decide +kernel

theorem part175 : scan (.fork 59 deck) 1 7 7 f175 2 49 94 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3339
  · apply takeCell
    · decide +kernel
    · exact part3340
  · apply takeCell
    · decide +kernel
    · exact part3341
  · apply takeCell
    · decide +kernel
    · exact part3342
  · apply takeCell
    · decide +kernel
    · exact part3343

theorem part63536 : scan (.fork 59 deck) 1 7 5 f63536 4 59 9500 = true := by decide +kernel
theorem part63537 : scan (.fork 59 deck) 1 7 5 f63537 4 1059 9501 = true := by decide +kernel
theorem part63538 : scan (.fork 59 deck) 1 7 5 f63538 4 2059 9502 = true := by decide +kernel
theorem part63539 : scan (.fork 59 deck) 1 7 5 f63539 4 3059 9503 = true := by decide +kernel
theorem part63544 : scan (.fork 59 deck) 1 7 5 f63544 4 8059 9508 = true := by decide +kernel
theorem part63545 : scan (.fork 59 deck) 1 7 5 f63545 4 9059 9509 = true := by decide +kernel
theorem part63547 : scan (.fork 59 deck) 1 7 5 f63547 4 11059 9511 = true := by decide +kernel
theorem part63552 : scan (.fork 59 deck) 1 7 5 f63552 4 16059 9516 = true := by decide +kernel
theorem part3344 : scan (.fork 59 deck) 1 7 6 f3344 3 59 950 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part63536
  · apply takeCell
    · decide +kernel
    · exact part63537
  · apply takeCell
    · decide +kernel
    · exact part63538
  · apply takeCell
    · decide +kernel
    · exact part63539
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63544
  · apply takeCell
    · decide +kernel
    · exact part63545
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63547
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63552
  · decide +kernel
  · decide +kernel

theorem part3345 : scan (.fork 59 deck) 1 7 6 f3345 3 159 951 = true := by decide +kernel
theorem part3346 : scan (.fork 59 deck) 1 7 6 f3346 3 259 952 = true := by decide +kernel
theorem part3347 : scan (.fork 59 deck) 1 7 6 f3347 3 359 953 = true := by decide +kernel
theorem part63612 : scan (.fork 59 deck) 1 7 5 f63612 4 459 9540 = true := by decide +kernel
theorem part63617 : scan (.fork 59 deck) 1 7 5 f63617 4 5459 9545 = true := by decide +kernel
theorem part63618 : scan (.fork 59 deck) 1 7 5 f63618 4 6459 9546 = true := by decide +kernel
theorem part63619 : scan (.fork 59 deck) 1 7 5 f63619 4 7459 9547 = true := by decide +kernel
theorem part3348 : scan (.fork 59 deck) 1 7 6 f3348 3 459 954 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part63612
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63617
  · apply takeCell
    · decide +kernel
    · exact part63618
  · apply takeCell
    · decide +kernel
    · exact part63619
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part63636 : scan (.fork 59 deck) 1 7 5 f63636 4 5559 9555 = true := by decide +kernel
theorem part63637 : scan (.fork 59 deck) 1 7 5 f63637 4 6559 9556 = true := by decide +kernel
theorem part63638 : scan (.fork 59 deck) 1 7 5 f63638 4 7559 9557 = true := by decide +kernel
theorem part63639 : scan (.fork 59 deck) 1 7 5 f63639 4 8559 9558 = true := by decide +kernel
theorem part63640 : scan (.fork 59 deck) 1 7 5 f63640 4 9559 9559 = true := by decide +kernel
theorem part63643 : scan (.fork 59 deck) 1 7 5 f63643 4 12559 9562 = true := by decide +kernel
theorem part63646 : scan (.fork 59 deck) 1 7 5 f63646 4 15559 9565 = true := by decide +kernel
theorem part63648 : scan (.fork 59 deck) 1 7 5 f63648 4 17559 9567 = true := by decide +kernel
theorem part63649 : scan (.fork 59 deck) 1 7 5 f63649 4 18559 9568 = true := by decide +kernel
theorem part3349 : scan (.fork 59 deck) 1 7 6 f3349 3 559 955 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63636
  · apply takeCell
    · decide +kernel
    · exact part63637
  · apply takeCell
    · decide +kernel
    · exact part63638
  · apply takeCell
    · decide +kernel
    · exact part63639
  · apply takeCell
    · decide +kernel
    · exact part63640
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63643
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63646
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63648
  · apply takeCell
    · decide +kernel
    · exact part63649

theorem part63650 : scan (.fork 59 deck) 1 7 5 f63650 4 659 9560 = true := by decide +kernel
theorem part63651 : scan (.fork 59 deck) 1 7 5 f63651 4 1659 9561 = true := by decide +kernel
theorem part63652 : scan (.fork 59 deck) 1 7 5 f63652 4 2659 9562 = true := by decide +kernel
theorem part63654 : scan (.fork 59 deck) 1 7 5 f63654 4 4659 9564 = true := by decide +kernel
theorem part63655 : scan (.fork 59 deck) 1 7 5 f63655 4 5659 9565 = true := by decide +kernel
theorem part1209464 : scan (.fork 59 deck) 1 7 4 f1209464 5 6659 95660 = true := by decide +kernel
theorem part1209469 : scan (.fork 59 deck) 1 7 4 f1209469 5 56659 95665 = true := by decide +kernel
theorem part1209470 : scan (.fork 59 deck) 1 7 4 f1209470 5 66659 95666 = true := by decide +kernel
theorem part1209471 : scan (.fork 59 deck) 1 7 4 f1209471 5 76659 95667 = true := by decide +kernel
theorem part1209478 : scan (.fork 59 deck) 1 7 4 f1209478 5 146659 95674 = true := by decide +kernel
theorem part1209479 : scan (.fork 59 deck) 1 7 4 f1209479 5 156659 95675 = true := by decide +kernel
theorem part63656 : scan (.fork 59 deck) 1 7 5 f63656 4 6659 9566 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1209464
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1209469
  · apply takeCell
    · decide +kernel
    · exact part1209470
  · apply takeCell
    · decide +kernel
    · exact part1209471
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1209478
  · apply takeCell
    · decide +kernel
    · exact part1209479
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part63657 : scan (.fork 59 deck) 1 7 5 f63657 4 7659 9567 = true := by decide +kernel
theorem part63658 : scan (.fork 59 deck) 1 7 5 f63658 4 8659 9568 = true := by decide +kernel
theorem part63659 : scan (.fork 59 deck) 1 7 5 f63659 4 9659 9569 = true := by decide +kernel
theorem part63664 : scan (.fork 59 deck) 1 7 5 f63664 4 14659 9574 = true := by decide +kernel
theorem part63665 : scan (.fork 59 deck) 1 7 5 f63665 4 15659 9575 = true := by decide +kernel
theorem part63666 : scan (.fork 59 deck) 1 7 5 f63666 4 16659 9576 = true := by decide +kernel
theorem part3350 : scan (.fork 59 deck) 1 7 6 f3350 3 659 956 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part63650
  · apply takeCell
    · decide +kernel
    · exact part63651
  · apply takeCell
    · decide +kernel
    · exact part63652
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63654
  · apply takeCell
    · decide +kernel
    · exact part63655
  · apply takeCell
    · decide +kernel
    · exact part63656
  · apply takeCell
    · decide +kernel
    · exact part63657
  · apply takeCell
    · decide +kernel
    · exact part63658
  · apply takeCell
    · decide +kernel
    · exact part63659
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63664
  · apply takeCell
    · decide +kernel
    · exact part63665
  · apply takeCell
    · decide +kernel
    · exact part63666
  · decide +kernel
  · decide +kernel

theorem part3351 : scan (.fork 59 deck) 1 7 6 f3351 3 759 957 = true := by decide +kernel
theorem part63690 : scan (.fork 59 deck) 1 7 5 f63690 4 2859 9582 = true := by decide +kernel
theorem part63696 : scan (.fork 59 deck) 1 7 5 f63696 4 8859 9588 = true := by decide +kernel
theorem part63698 : scan (.fork 59 deck) 1 7 5 f63698 4 10859 9590 = true := by decide +kernel
theorem part63699 : scan (.fork 59 deck) 1 7 5 f63699 4 11859 9591 = true := by decide +kernel
theorem part63704 : scan (.fork 59 deck) 1 7 5 f63704 4 16859 9596 = true := by decide +kernel
theorem part3352 : scan (.fork 59 deck) 1 7 6 f3352 3 859 958 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63690
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63696
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63698
  · apply takeCell
    · decide +kernel
    · exact part63699
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63704
  · decide +kernel
  · decide +kernel

theorem part1210528 : scan (.fork 59 deck) 1 7 4 f1210528 5 5959 95950 = true := by decide +kernel
theorem part1210533 : scan (.fork 59 deck) 1 7 4 f1210533 5 55959 95955 = true := by decide +kernel
theorem part1210535 : scan (.fork 59 deck) 1 7 4 f1210535 5 75959 95957 = true := by decide +kernel
theorem part1210536 : scan (.fork 59 deck) 1 7 4 f1210536 5 85959 95958 = true := by decide +kernel
theorem part1210541 : scan (.fork 59 deck) 1 7 4 f1210541 5 135959 95963 = true := by decide +kernel
theorem part1210542 : scan (.fork 59 deck) 1 7 4 f1210542 5 145959 95964 = true := by decide +kernel
theorem part63712 : scan (.fork 59 deck) 1 7 5 f63712 4 5959 9595 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1210528
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1210533
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1210535
  · apply takeCell
    · decide +kernel
    · exact part1210536
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1210541
  · apply takeCell
    · decide +kernel
    · exact part1210542
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part63713 : scan (.fork 59 deck) 1 7 5 f63713 4 6959 9596 = true := by decide +kernel
theorem part63714 : scan (.fork 59 deck) 1 7 5 f63714 4 7959 9597 = true := by decide +kernel
theorem part63715 : scan (.fork 59 deck) 1 7 5 f63715 4 8959 9598 = true := by decide +kernel
theorem part63716 : scan (.fork 59 deck) 1 7 5 f63716 4 9959 9599 = true := by decide +kernel
theorem part3353 : scan (.fork 59 deck) 1 7 6 f3353 3 959 959 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63712
  · apply takeCell
    · decide +kernel
    · exact part63713
  · apply takeCell
    · decide +kernel
    · exact part63714
  · apply takeCell
    · decide +kernel
    · exact part63715
  · apply takeCell
    · decide +kernel
    · exact part63716
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3354 : scan (.fork 59 deck) 1 7 6 f3354 3 1059 960 = true := by decide +kernel
theorem part3355 : scan (.fork 59 deck) 1 7 6 f3355 3 1159 961 = true := by decide +kernel
theorem part63767 : scan (.fork 59 deck) 1 7 5 f63767 4 4259 9623 = true := by decide +kernel
theorem part63768 : scan (.fork 59 deck) 1 7 5 f63768 4 5259 9624 = true := by decide +kernel
theorem part63769 : scan (.fork 59 deck) 1 7 5 f63769 4 6259 9625 = true := by decide +kernel
theorem part63770 : scan (.fork 59 deck) 1 7 5 f63770 4 7259 9626 = true := by decide +kernel
theorem part63772 : scan (.fork 59 deck) 1 7 5 f63772 4 9259 9628 = true := by decide +kernel
theorem part63773 : scan (.fork 59 deck) 1 7 5 f63773 4 10259 9629 = true := by decide +kernel
theorem part63777 : scan (.fork 59 deck) 1 7 5 f63777 4 14259 9633 = true := by decide +kernel
theorem part63778 : scan (.fork 59 deck) 1 7 5 f63778 4 15259 9634 = true := by decide +kernel
theorem part3356 : scan (.fork 59 deck) 1 7 6 f3356 3 1259 962 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63767
  · apply takeCell
    · decide +kernel
    · exact part63768
  · apply takeCell
    · decide +kernel
    · exact part63769
  · apply takeCell
    · decide +kernel
    · exact part63770
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63772
  · apply takeCell
    · decide +kernel
    · exact part63773
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63777
  · apply takeCell
    · decide +kernel
    · exact part63778
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3357 : scan (.fork 59 deck) 1 7 6 f3357 3 1359 963 = true := by decide +kernel
theorem part63802 : scan (.fork 59 deck) 1 7 5 f63802 4 1459 9640 = true := by decide +kernel
theorem part63807 : scan (.fork 59 deck) 1 7 5 f63807 4 6459 9645 = true := by decide +kernel
theorem part63811 : scan (.fork 59 deck) 1 7 5 f63811 4 10459 9649 = true := by decide +kernel
theorem part63815 : scan (.fork 59 deck) 1 7 5 f63815 4 14459 9653 = true := by decide +kernel
theorem part63816 : scan (.fork 59 deck) 1 7 5 f63816 4 15459 9654 = true := by decide +kernel
theorem part63818 : scan (.fork 59 deck) 1 7 5 f63818 4 17459 9656 = true := by decide +kernel
theorem part3358 : scan (.fork 59 deck) 1 7 6 f3358 3 1459 964 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part63802
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63807
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63811
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63815
  · apply takeCell
    · decide +kernel
    · exact part63816
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63818
  · decide +kernel
  · decide +kernel

theorem part63823 : scan (.fork 59 deck) 1 7 5 f63823 4 3559 9652 = true := by decide +kernel
theorem part63830 : scan (.fork 59 deck) 1 7 5 f63830 4 10559 9659 = true := by decide +kernel
theorem part63831 : scan (.fork 59 deck) 1 7 5 f63831 4 11559 9660 = true := by decide +kernel
theorem part63832 : scan (.fork 59 deck) 1 7 5 f63832 4 12559 9661 = true := by decide +kernel
theorem part63833 : scan (.fork 59 deck) 1 7 5 f63833 4 13559 9662 = true := by decide +kernel
theorem part63839 : scan (.fork 59 deck) 1 7 5 f63839 4 19559 9668 = true := by decide +kernel
theorem part3359 : scan (.fork 59 deck) 1 7 6 f3359 3 1559 965 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63823
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63830
  · apply takeCell
    · decide +kernel
    · exact part63831
  · apply takeCell
    · decide +kernel
    · exact part63832
  · apply takeCell
    · decide +kernel
    · exact part63833
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63839

theorem part63840 : scan (.fork 59 deck) 1 7 5 f63840 4 1659 9660 = true := by decide +kernel
theorem part63847 : scan (.fork 59 deck) 1 7 5 f63847 4 8659 9667 = true := by decide +kernel
theorem part63848 : scan (.fork 59 deck) 1 7 5 f63848 4 9659 9668 = true := by decide +kernel
theorem part63850 : scan (.fork 59 deck) 1 7 5 f63850 4 11659 9670 = true := by decide +kernel
theorem part63856 : scan (.fork 59 deck) 1 7 5 f63856 4 17659 9676 = true := by decide +kernel
theorem part63858 : scan (.fork 59 deck) 1 7 5 f63858 4 19659 9678 = true := by decide +kernel
theorem part3360 : scan (.fork 59 deck) 1 7 6 f3360 3 1659 966 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part63840
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63847
  · apply takeCell
    · decide +kernel
    · exact part63848
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63850
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63856
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63858

theorem part63864 : scan (.fork 59 deck) 1 7 5 f63864 4 6759 9675 = true := by decide +kernel
theorem part63865 : scan (.fork 59 deck) 1 7 5 f63865 4 7759 9676 = true := by decide +kernel
theorem part63866 : scan (.fork 59 deck) 1 7 5 f63866 4 8759 9677 = true := by decide +kernel
theorem part63872 : scan (.fork 59 deck) 1 7 5 f63872 4 14759 9683 = true := by decide +kernel
theorem part63875 : scan (.fork 59 deck) 1 7 5 f63875 4 17759 9686 = true := by decide +kernel
theorem part3361 : scan (.fork 59 deck) 1 7 6 f3361 3 1759 967 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63864
  · apply takeCell
    · decide +kernel
    · exact part63865
  · apply takeCell
    · decide +kernel
    · exact part63866
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63872
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63875
  · decide +kernel
  · decide +kernel

theorem part3362 : scan (.fork 59 deck) 1 7 6 f3362 3 1859 968 = true := by decide +kernel
theorem part176 : scan (.fork 59 deck) 1 7 7 f176 2 59 95 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3347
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
  · apply takeCell
    · decide +kernel
    · exact part3354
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
  · apply takeCell
    · decide +kernel
    · exact part3362

theorem part63941 : scan (.fork 59 deck) 1 7 5 f63941 4 6269 9626 = true := by decide +kernel
theorem part63942 : scan (.fork 59 deck) 1 7 5 f63942 4 7269 9627 = true := by decide +kernel
theorem part63943 : scan (.fork 59 deck) 1 7 5 f63943 4 8269 9628 = true := by decide +kernel
theorem part63944 : scan (.fork 59 deck) 1 7 5 f63944 4 9269 9629 = true := by decide +kernel
theorem part63949 : scan (.fork 59 deck) 1 7 5 f63949 4 14269 9634 = true := by decide +kernel
theorem part63950 : scan (.fork 59 deck) 1 7 5 f63950 4 15269 9635 = true := by decide +kernel
theorem part3365 : scan (.fork 59 deck) 1 7 6 f3365 3 269 962 = true := by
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
    · exact part63941
  · apply takeCell
    · decide +kernel
    · exact part63942
  · apply takeCell
    · decide +kernel
    · exact part63943
  · apply takeCell
    · decide +kernel
    · exact part63944
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63949
  · apply takeCell
    · decide +kernel
    · exact part63950
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part63957 : scan (.fork 59 deck) 1 7 5 f63957 4 3369 9633 = true := by decide +kernel
theorem part63958 : scan (.fork 59 deck) 1 7 5 f63958 4 4369 9634 = true := by decide +kernel
theorem part63959 : scan (.fork 59 deck) 1 7 5 f63959 4 5369 9635 = true := by decide +kernel
theorem part63960 : scan (.fork 59 deck) 1 7 5 f63960 4 6369 9636 = true := by decide +kernel
theorem part63965 : scan (.fork 59 deck) 1 7 5 f63965 4 11369 9641 = true := by decide +kernel
theorem part63966 : scan (.fork 59 deck) 1 7 5 f63966 4 12369 9642 = true := by decide +kernel
theorem part63967 : scan (.fork 59 deck) 1 7 5 f63967 4 13369 9643 = true := by decide +kernel
theorem part3366 : scan (.fork 59 deck) 1 7 6 f3366 3 369 963 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63957
  · apply takeCell
    · decide +kernel
    · exact part63958
  · apply takeCell
    · decide +kernel
    · exact part63959
  · apply takeCell
    · decide +kernel
    · exact part63960
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63965
  · apply takeCell
    · decide +kernel
    · exact part63966
  · apply takeCell
    · decide +kernel
    · exact part63967
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part63973 : scan (.fork 59 deck) 1 7 5 f63973 4 469 9640 = true := by decide +kernel
theorem part1215506 : scan (.fork 59 deck) 1 7 4 f1215506 5 1469 96410 = true := by decide +kernel
theorem part1215507 : scan (.fork 59 deck) 1 7 4 f1215507 5 11469 96411 = true := by decide +kernel
theorem part1215508 : scan (.fork 59 deck) 1 7 4 f1215508 5 21469 96412 = true := by decide +kernel
theorem part1215509 : scan (.fork 59 deck) 1 7 4 f1215509 5 31469 96413 = true := by decide +kernel
theorem part1215510 : scan (.fork 59 deck) 1 7 4 f1215510 5 41469 96414 = true := by decide +kernel
theorem part1215514 : scan (.fork 59 deck) 1 7 4 f1215514 5 81469 96418 = true := by decide +kernel
theorem part1215515 : scan (.fork 59 deck) 1 7 4 f1215515 5 91469 96419 = true := by decide +kernel
theorem part1215516 : scan (.fork 59 deck) 1 7 4 f1215516 5 101469 96420 = true := by decide +kernel
theorem part1215523 : scan (.fork 59 deck) 1 7 4 f1215523 5 171469 96427 = true := by decide +kernel
theorem part63974 : scan (.fork 59 deck) 1 7 5 f63974 4 1469 9641 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1215506
  · apply takeCell
    · decide +kernel
    · exact part1215507
  · apply takeCell
    · decide +kernel
    · exact part1215508
  · apply takeCell
    · decide +kernel
    · exact part1215509
  · apply takeCell
    · decide +kernel
    · exact part1215510
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1215514
  · apply takeCell
    · decide +kernel
    · exact part1215515
  · apply takeCell
    · decide +kernel
    · exact part1215516
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1215523
  · decide +kernel

theorem part63975 : scan (.fork 59 deck) 1 7 5 f63975 4 2469 9642 = true := by decide +kernel
theorem part63976 : scan (.fork 59 deck) 1 7 5 f63976 4 3469 9643 = true := by decide +kernel
theorem part63977 : scan (.fork 59 deck) 1 7 5 f63977 4 4469 9644 = true := by decide +kernel
theorem part63981 : scan (.fork 59 deck) 1 7 5 f63981 4 8469 9648 = true := by decide +kernel
theorem part63982 : scan (.fork 59 deck) 1 7 5 f63982 4 9469 9649 = true := by decide +kernel
theorem part63983 : scan (.fork 59 deck) 1 7 5 f63983 4 10469 9650 = true := by decide +kernel
theorem part3367 : scan (.fork 59 deck) 1 7 6 f3367 3 469 964 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part63973
  · apply takeCell
    · decide +kernel
    · exact part63974
  · apply takeCell
    · decide +kernel
    · exact part63975
  · apply takeCell
    · decide +kernel
    · exact part63976
  · apply takeCell
    · decide +kernel
    · exact part63977
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part63981
  · apply takeCell
    · decide +kernel
    · exact part63982
  · apply takeCell
    · decide +kernel
    · exact part63983
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3368 : scan (.fork 59 deck) 1 7 6 f3368 3 569 965 = true := by decide +kernel
theorem part3369 : scan (.fork 59 deck) 1 7 6 f3369 3 669 966 = true := by decide +kernel
theorem part3370 : scan (.fork 59 deck) 1 7 6 f3370 3 769 967 = true := by decide +kernel
theorem part64071 : scan (.fork 59 deck) 1 7 5 f64071 4 3969 9693 = true := by decide +kernel
theorem part1217368 : scan (.fork 59 deck) 1 7 4 f1217368 5 4969 96940 = true := by decide +kernel
theorem part1217369 : scan (.fork 59 deck) 1 7 4 f1217369 5 14969 96941 = true := by decide +kernel
theorem part1217375 : scan (.fork 59 deck) 1 7 4 f1217375 5 74969 96947 = true := by decide +kernel
theorem part1217376 : scan (.fork 59 deck) 1 7 4 f1217376 5 84969 96948 = true := by decide +kernel
theorem part1217377 : scan (.fork 59 deck) 1 7 4 f1217377 5 94969 96949 = true := by decide +kernel
theorem part1217378 : scan (.fork 59 deck) 1 7 4 f1217378 5 104969 96950 = true := by decide +kernel
theorem part64072 : scan (.fork 59 deck) 1 7 5 f64072 4 4969 9694 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1217368
  · apply takeCell
    · decide +kernel
    · exact part1217369
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1217375
  · apply takeCell
    · decide +kernel
    · exact part1217376
  · apply takeCell
    · decide +kernel
    · exact part1217377
  · apply takeCell
    · decide +kernel
    · exact part1217378
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part64073 : scan (.fork 59 deck) 1 7 5 f64073 4 5969 9695 = true := by decide +kernel
theorem part64077 : scan (.fork 59 deck) 1 7 5 f64077 4 9969 9699 = true := by decide +kernel
theorem part64079 : scan (.fork 59 deck) 1 7 5 f64079 4 11969 9701 = true := by decide +kernel
theorem part64080 : scan (.fork 59 deck) 1 7 5 f64080 4 12969 9702 = true := by decide +kernel
theorem part64081 : scan (.fork 59 deck) 1 7 5 f64081 4 13969 9703 = true := by decide +kernel
theorem part64082 : scan (.fork 59 deck) 1 7 5 f64082 4 14969 9704 = true := by decide +kernel
theorem part3372 : scan (.fork 59 deck) 1 7 6 f3372 3 969 969 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64071
  · apply takeCell
    · decide +kernel
    · exact part64072
  · apply takeCell
    · decide +kernel
    · exact part64073
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64077
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64079
  · apply takeCell
    · decide +kernel
    · exact part64080
  · apply takeCell
    · decide +kernel
    · exact part64081
  · apply takeCell
    · decide +kernel
    · exact part64082
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3373 : scan (.fork 59 deck) 1 7 6 f3373 3 1069 970 = true := by decide +kernel
theorem part3374 : scan (.fork 59 deck) 1 7 6 f3374 3 1169 971 = true := by decide +kernel
theorem part64125 : scan (.fork 59 deck) 1 7 5 f64125 4 1269 9720 = true := by decide +kernel
theorem part64126 : scan (.fork 59 deck) 1 7 5 f64126 4 2269 9721 = true := by decide +kernel
theorem part64132 : scan (.fork 59 deck) 1 7 5 f64132 4 8269 9727 = true := by decide +kernel
theorem part64133 : scan (.fork 59 deck) 1 7 5 f64133 4 9269 9728 = true := by decide +kernel
theorem part1218547 : scan (.fork 59 deck) 1 7 4 f1218547 5 20269 97291 = true := by decide +kernel
theorem part1218548 : scan (.fork 59 deck) 1 7 4 f1218548 5 30269 97292 = true := by decide +kernel
theorem part1218556 : scan (.fork 59 deck) 1 7 4 f1218556 5 110269 97300 = true := by decide +kernel
theorem part1218560 : scan (.fork 59 deck) 1 7 4 f1218560 5 150269 97304 = true := by decide +kernel
theorem part1218561 : scan (.fork 59 deck) 1 7 4 f1218561 5 160269 97305 = true := by decide +kernel
theorem part1218564 : scan (.fork 59 deck) 1 7 4 f1218564 5 190269 97308 = true := by decide +kernel
theorem part64134 : scan (.fork 59 deck) 1 7 5 f64134 4 10269 9729 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1218547
  · apply takeCell
    · decide +kernel
    · exact part1218548
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1218556
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1218560
  · apply takeCell
    · decide +kernel
    · exact part1218561
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1218564

theorem part64136 : scan (.fork 59 deck) 1 7 5 f64136 4 12269 9731 = true := by decide +kernel
theorem part64141 : scan (.fork 59 deck) 1 7 5 f64141 4 17269 9736 = true := by decide +kernel
theorem part64142 : scan (.fork 59 deck) 1 7 5 f64142 4 18269 9737 = true := by decide +kernel
theorem part3375 : scan (.fork 59 deck) 1 7 6 f3375 3 1269 972 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64125
  · apply takeCell
    · decide +kernel
    · exact part64126
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64132
  · apply takeCell
    · decide +kernel
    · exact part64133
  · apply takeCell
    · decide +kernel
    · exact part64134
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64136
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64141
  · apply takeCell
    · decide +kernel
    · exact part64142
  · decide +kernel

theorem part3376 : scan (.fork 59 deck) 1 7 6 f3376 3 1369 973 = true := by decide +kernel
theorem part3377 : scan (.fork 59 deck) 1 7 6 f3377 3 1469 974 = true := by decide +kernel
theorem part177 : scan (.fork 59 deck) 1 7 7 f177 2 69 96 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3370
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
  · apply takeCell
    · decide +kernel
    · exact part3376
  · apply takeCell
    · decide +kernel
    · exact part3377
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part64258 : scan (.fork 59 deck) 1 7 5 f64258 4 79 9700 = true := by decide +kernel
theorem part64259 : scan (.fork 59 deck) 1 7 5 f64259 4 1079 9701 = true := by decide +kernel
theorem part64260 : scan (.fork 59 deck) 1 7 5 f64260 4 2079 9702 = true := by decide +kernel
theorem part64266 : scan (.fork 59 deck) 1 7 5 f64266 4 8079 9708 = true := by decide +kernel
theorem part1221077 : scan (.fork 59 deck) 1 7 4 f1221077 5 49079 97094 = true := by decide +kernel
theorem part1221078 : scan (.fork 59 deck) 1 7 4 f1221078 5 59079 97095 = true := by decide +kernel
theorem part1221085 : scan (.fork 59 deck) 1 7 4 f1221085 5 129079 97102 = true := by decide +kernel
theorem part64267 : scan (.fork 59 deck) 1 7 5 f64267 4 9079 9709 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1221077
  · apply takeCell
    · decide +kernel
    · exact part1221078
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1221085
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part64268 : scan (.fork 59 deck) 1 7 5 f64268 4 10079 9710 = true := by decide +kernel
theorem part64269 : scan (.fork 59 deck) 1 7 5 f64269 4 11079 9711 = true := by decide +kernel
theorem part64270 : scan (.fork 59 deck) 1 7 5 f64270 4 12079 9712 = true := by decide +kernel
theorem part64275 : scan (.fork 59 deck) 1 7 5 f64275 4 17079 9717 = true := by decide +kernel
theorem part64276 : scan (.fork 59 deck) 1 7 5 f64276 4 18079 9718 = true := by decide +kernel
theorem part3382 : scan (.fork 59 deck) 1 7 6 f3382 3 79 970 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64258
  · apply takeCell
    · decide +kernel
    · exact part64259
  · apply takeCell
    · decide +kernel
    · exact part64260
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64266
  · apply takeCell
    · decide +kernel
    · exact part64267
  · apply takeCell
    · decide +kernel
    · exact part64268
  · apply takeCell
    · decide +kernel
    · exact part64269
  · apply takeCell
    · decide +kernel
    · exact part64270
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64275
  · apply takeCell
    · decide +kernel
    · exact part64276

theorem part64283 : scan (.fork 59 deck) 1 7 5 f64283 4 6179 9716 = true := by decide +kernel
theorem part64284 : scan (.fork 59 deck) 1 7 5 f64284 4 7179 9717 = true := by decide +kernel
theorem part64285 : scan (.fork 59 deck) 1 7 5 f64285 4 8179 9718 = true := by decide +kernel
theorem part64286 : scan (.fork 59 deck) 1 7 5 f64286 4 9179 9719 = true := by decide +kernel
theorem part64292 : scan (.fork 59 deck) 1 7 5 f64292 4 15179 9725 = true := by decide +kernel
theorem part64293 : scan (.fork 59 deck) 1 7 5 f64293 4 16179 9726 = true := by decide +kernel
theorem part3383 : scan (.fork 59 deck) 1 7 6 f3383 3 179 971 = true := by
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
    · exact part64283
  · apply takeCell
    · decide +kernel
    · exact part64284
  · apply takeCell
    · decide +kernel
    · exact part64285
  · apply takeCell
    · decide +kernel
    · exact part64286
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64292
  · apply takeCell
    · decide +kernel
    · exact part64293
  · decide +kernel
  · decide +kernel

theorem part64296 : scan (.fork 59 deck) 1 7 5 f64296 4 279 9720 = true := by decide +kernel
theorem part64298 : scan (.fork 59 deck) 1 7 5 f64298 4 2279 9722 = true := by decide +kernel
theorem part64299 : scan (.fork 59 deck) 1 7 5 f64299 4 3279 9723 = true := by decide +kernel
theorem part64300 : scan (.fork 59 deck) 1 7 5 f64300 4 4279 9724 = true := by decide +kernel
theorem part64301 : scan (.fork 59 deck) 1 7 5 f64301 4 5279 9725 = true := by decide +kernel
theorem part64305 : scan (.fork 59 deck) 1 7 5 f64305 4 9279 9729 = true := by decide +kernel
theorem part64307 : scan (.fork 59 deck) 1 7 5 f64307 4 11279 9731 = true := by decide +kernel
theorem part64308 : scan (.fork 59 deck) 1 7 5 f64308 4 12279 9732 = true := by decide +kernel
theorem part64309 : scan (.fork 59 deck) 1 7 5 f64309 4 13279 9733 = true := by decide +kernel
theorem part64310 : scan (.fork 59 deck) 1 7 5 f64310 4 14279 9734 = true := by decide +kernel
theorem part3384 : scan (.fork 59 deck) 1 7 6 f3384 3 279 972 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64296
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64298
  · apply takeCell
    · decide +kernel
    · exact part64299
  · apply takeCell
    · decide +kernel
    · exact part64300
  · apply takeCell
    · decide +kernel
    · exact part64301
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64305
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64307
  · apply takeCell
    · decide +kernel
    · exact part64308
  · apply takeCell
    · decide +kernel
    · exact part64309
  · apply takeCell
    · decide +kernel
    · exact part64310
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3385 : scan (.fork 59 deck) 1 7 6 f3385 3 379 973 = true := by decide +kernel
theorem part3389 : scan (.fork 59 deck) 1 7 6 f3389 3 779 977 = true := by decide +kernel
theorem part64410 : scan (.fork 59 deck) 1 7 5 f64410 4 879 9780 = true := by decide +kernel
theorem part64411 : scan (.fork 59 deck) 1 7 5 f64411 4 1879 9781 = true := by decide +kernel
theorem part64412 : scan (.fork 59 deck) 1 7 5 f64412 4 2879 9782 = true := by decide +kernel
theorem part64417 : scan (.fork 59 deck) 1 7 5 f64417 4 7879 9787 = true := by decide +kernel
theorem part64418 : scan (.fork 59 deck) 1 7 5 f64418 4 8879 9788 = true := by decide +kernel
theorem part64419 : scan (.fork 59 deck) 1 7 5 f64419 4 9879 9789 = true := by decide +kernel
theorem part64420 : scan (.fork 59 deck) 1 7 5 f64420 4 10879 9790 = true := by decide +kernel
theorem part64422 : scan (.fork 59 deck) 1 7 5 f64422 4 12879 9792 = true := by decide +kernel
theorem part64426 : scan (.fork 59 deck) 1 7 5 f64426 4 16879 9796 = true := by decide +kernel
theorem part64427 : scan (.fork 59 deck) 1 7 5 f64427 4 17879 9797 = true := by decide +kernel
theorem part3390 : scan (.fork 59 deck) 1 7 6 f3390 3 879 978 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64410
  · apply takeCell
    · decide +kernel
    · exact part64411
  · apply takeCell
    · decide +kernel
    · exact part64412
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64417
  · apply takeCell
    · decide +kernel
    · exact part64418
  · apply takeCell
    · decide +kernel
    · exact part64419
  · apply takeCell
    · decide +kernel
    · exact part64420
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64422
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64426
  · apply takeCell
    · decide +kernel
    · exact part64427
  · decide +kernel

theorem part64434 : scan (.fork 59 deck) 1 7 5 f64434 4 5979 9795 = true := by decide +kernel
theorem part64435 : scan (.fork 59 deck) 1 7 5 f64435 4 6979 9796 = true := by decide +kernel
theorem part64436 : scan (.fork 59 deck) 1 7 5 f64436 4 7979 9797 = true := by decide +kernel
theorem part64438 : scan (.fork 59 deck) 1 7 5 f64438 4 9979 9799 = true := by decide +kernel
theorem part3391 : scan (.fork 59 deck) 1 7 6 f3391 3 979 979 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64434
  · apply takeCell
    · decide +kernel
    · exact part64435
  · apply takeCell
    · decide +kernel
    · exact part64436
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64438
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3392 : scan (.fork 59 deck) 1 7 6 f3392 3 1079 980 = true := by decide +kernel
theorem part3393 : scan (.fork 59 deck) 1 7 6 f3393 3 1179 981 = true := by decide +kernel
theorem part3397 : scan (.fork 59 deck) 1 7 6 f3397 3 1579 985 = true := by decide +kernel
theorem part64562 : scan (.fork 59 deck) 1 7 5 f64562 4 1679 9860 = true := by decide +kernel
theorem part64563 : scan (.fork 59 deck) 1 7 5 f64563 4 2679 9861 = true := by decide +kernel
theorem part64564 : scan (.fork 59 deck) 1 7 5 f64564 4 3679 9862 = true := by decide +kernel
theorem part64569 : scan (.fork 59 deck) 1 7 5 f64569 4 8679 9867 = true := by decide +kernel
theorem part64570 : scan (.fork 59 deck) 1 7 5 f64570 4 9679 9868 = true := by decide +kernel
theorem part64572 : scan (.fork 59 deck) 1 7 5 f64572 4 11679 9870 = true := by decide +kernel
theorem part64578 : scan (.fork 59 deck) 1 7 5 f64578 4 17679 9876 = true := by decide +kernel
theorem part64580 : scan (.fork 59 deck) 1 7 5 f64580 4 19679 9878 = true := by decide +kernel
theorem part3398 : scan (.fork 59 deck) 1 7 6 f3398 3 1679 986 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64562
  · apply takeCell
    · decide +kernel
    · exact part64563
  · apply takeCell
    · decide +kernel
    · exact part64564
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64569
  · apply takeCell
    · decide +kernel
    · exact part64570
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64572
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64578
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64580

theorem part178 : scan (.fork 59 deck) 1 7 7 f178 2 79 97 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3397
  · apply takeCell
    · decide +kernel
    · exact part3398
  · decide +kernel
  · decide +kernel

theorem part3403 : scan (.fork 59 deck) 1 7 6 f3403 3 289 982 = true := by decide +kernel
theorem part3404 : scan (.fork 59 deck) 1 7 6 f3404 3 389 983 = true := by decide +kernel
theorem part3405 : scan (.fork 59 deck) 1 7 6 f3405 3 489 984 = true := by decide +kernel
theorem part64714 : scan (.fork 59 deck) 1 7 5 f64714 4 589 9850 = true := by decide +kernel
theorem part64719 : scan (.fork 59 deck) 1 7 5 f64719 4 5589 9855 = true := by decide +kernel
theorem part64720 : scan (.fork 59 deck) 1 7 5 f64720 4 6589 9856 = true := by decide +kernel
theorem part64722 : scan (.fork 59 deck) 1 7 5 f64722 4 8589 9858 = true := by decide +kernel
theorem part64723 : scan (.fork 59 deck) 1 7 5 f64723 4 9589 9859 = true := by decide +kernel
theorem part3406 : scan (.fork 59 deck) 1 7 6 f3406 3 589 985 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64714
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64719
  · apply takeCell
    · decide +kernel
    · exact part64720
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64722
  · apply takeCell
    · decide +kernel
    · exact part64723
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3407 : scan (.fork 59 deck) 1 7 6 f3407 3 689 986 = true := by decide +kernel
theorem part64752 : scan (.fork 59 deck) 1 7 5 f64752 4 789 9870 = true := by decide +kernel
theorem part64753 : scan (.fork 59 deck) 1 7 5 f64753 4 1789 9871 = true := by decide +kernel
theorem part64754 : scan (.fork 59 deck) 1 7 5 f64754 4 2789 9872 = true := by decide +kernel
theorem part64759 : scan (.fork 59 deck) 1 7 5 f64759 4 7789 9877 = true := by decide +kernel
theorem part64761 : scan (.fork 59 deck) 1 7 5 f64761 4 9789 9879 = true := by decide +kernel
theorem part64768 : scan (.fork 59 deck) 1 7 5 f64768 4 16789 9886 = true := by decide +kernel
theorem part64769 : scan (.fork 59 deck) 1 7 5 f64769 4 17789 9887 = true := by decide +kernel
theorem part64770 : scan (.fork 59 deck) 1 7 5 f64770 4 18789 9888 = true := by decide +kernel
theorem part3408 : scan (.fork 59 deck) 1 7 6 f3408 3 789 987 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64752
  · apply takeCell
    · decide +kernel
    · exact part64753
  · apply takeCell
    · decide +kernel
    · exact part64754
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64759
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64761
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64768
  · apply takeCell
    · decide +kernel
    · exact part64769
  · apply takeCell
    · decide +kernel
    · exact part64770

theorem part3409 : scan (.fork 59 deck) 1 7 6 f3409 3 889 988 = true := by decide +kernel
theorem part3410 : scan (.fork 59 deck) 1 7 6 f3410 3 989 989 = true := by decide +kernel
theorem part3417 : scan (.fork 59 deck) 1 7 6 f3417 3 1689 996 = true := by decide +kernel
theorem part3418 : scan (.fork 59 deck) 1 7 6 f3418 3 1789 997 = true := by decide +kernel
theorem part3419 : scan (.fork 59 deck) 1 7 6 f3419 3 1889 998 = true := by decide +kernel
theorem part179 : scan (.fork 59 deck) 1 7 7 f179 2 89 98 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3403
  · apply takeCell
    · decide +kernel
    · exact part3404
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
  · apply takeCell
    · decide +kernel
    · exact part3410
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

theorem part64980 : scan (.fork 59 deck) 1 7 5 f64980 4 99 9900 = true := by decide +kernel
theorem part64983 : scan (.fork 59 deck) 1 7 5 f64983 4 3099 9903 = true := by decide +kernel
theorem part64984 : scan (.fork 59 deck) 1 7 5 f64984 4 4099 9904 = true := by decide +kernel
theorem part64985 : scan (.fork 59 deck) 1 7 5 f64985 4 5099 9905 = true := by decide +kernel
theorem part64987 : scan (.fork 59 deck) 1 7 5 f64987 4 7099 9907 = true := by decide +kernel
theorem part64988 : scan (.fork 59 deck) 1 7 5 f64988 4 8099 9908 = true := by decide +kernel
theorem part64989 : scan (.fork 59 deck) 1 7 5 f64989 4 9099 9909 = true := by decide +kernel
theorem part64995 : scan (.fork 59 deck) 1 7 5 f64995 4 15099 9915 = true := by decide +kernel
theorem part3420 : scan (.fork 59 deck) 1 7 6 f3420 3 99 990 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64980
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64983
  · apply takeCell
    · decide +kernel
    · exact part64984
  · apply takeCell
    · decide +kernel
    · exact part64985
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64987
  · apply takeCell
    · decide +kernel
    · exact part64988
  · apply takeCell
    · decide +kernel
    · exact part64989
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part64995
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part64999 : scan (.fork 59 deck) 1 7 5 f64999 4 199 9910 = true := by decide +kernel
theorem part65000 : scan (.fork 59 deck) 1 7 5 f65000 4 1199 9911 = true := by decide +kernel
theorem part65001 : scan (.fork 59 deck) 1 7 5 f65001 4 2199 9912 = true := by decide +kernel
theorem part65002 : scan (.fork 59 deck) 1 7 5 f65002 4 3199 9913 = true := by decide +kernel
theorem part65003 : scan (.fork 59 deck) 1 7 5 f65003 4 4199 9914 = true := by decide +kernel
theorem part65004 : scan (.fork 59 deck) 1 7 5 f65004 4 5199 9915 = true := by decide +kernel
theorem part65005 : scan (.fork 59 deck) 1 7 5 f65005 4 6199 9916 = true := by decide +kernel
theorem part65007 : scan (.fork 59 deck) 1 7 5 f65007 4 8199 9918 = true := by decide +kernel
theorem part65010 : scan (.fork 59 deck) 1 7 5 f65010 4 11199 9921 = true := by decide +kernel
theorem part3421 : scan (.fork 59 deck) 1 7 6 f3421 3 199 991 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part64999
  · apply takeCell
    · decide +kernel
    · exact part65000
  · apply takeCell
    · decide +kernel
    · exact part65001
  · apply takeCell
    · decide +kernel
    · exact part65002
  · apply takeCell
    · decide +kernel
    · exact part65003
  · apply takeCell
    · decide +kernel
    · exact part65004
  · apply takeCell
    · decide +kernel
    · exact part65005
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65007
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65010
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65019 : scan (.fork 59 deck) 1 7 5 f65019 4 1299 9921 = true := by decide +kernel
theorem part65021 : scan (.fork 59 deck) 1 7 5 f65021 4 3299 9923 = true := by decide +kernel
theorem part65024 : scan (.fork 59 deck) 1 7 5 f65024 4 6299 9926 = true := by decide +kernel
theorem part65026 : scan (.fork 59 deck) 1 7 5 f65026 4 8299 9928 = true := by decide +kernel
theorem part65027 : scan (.fork 59 deck) 1 7 5 f65027 4 9299 9929 = true := by decide +kernel
theorem part65035 : scan (.fork 59 deck) 1 7 5 f65035 4 17299 9937 = true := by decide +kernel
theorem part65036 : scan (.fork 59 deck) 1 7 5 f65036 4 18299 9938 = true := by decide +kernel
theorem part3422 : scan (.fork 59 deck) 1 7 6 f3422 3 299 992 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65019
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65021
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65024
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65026
  · apply takeCell
    · decide +kernel
    · exact part65027
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65035
  · apply takeCell
    · decide +kernel
    · exact part65036

theorem part65037 : scan (.fork 59 deck) 1 7 5 f65037 4 399 9930 = true := by decide +kernel
theorem part65038 : scan (.fork 59 deck) 1 7 5 f65038 4 1399 9931 = true := by decide +kernel
theorem part65039 : scan (.fork 59 deck) 1 7 5 f65039 4 2399 9932 = true := by decide +kernel
theorem part65040 : scan (.fork 59 deck) 1 7 5 f65040 4 3399 9933 = true := by decide +kernel
theorem part65041 : scan (.fork 59 deck) 1 7 5 f65041 4 4399 9934 = true := by decide +kernel
theorem part65042 : scan (.fork 59 deck) 1 7 5 f65042 4 5399 9935 = true := by decide +kernel
theorem part65043 : scan (.fork 59 deck) 1 7 5 f65043 4 6399 9936 = true := by decide +kernel
theorem part65045 : scan (.fork 59 deck) 1 7 5 f65045 4 8399 9938 = true := by decide +kernel
theorem part3423 : scan (.fork 59 deck) 1 7 6 f3423 3 399 993 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part65037
  · apply takeCell
    · decide +kernel
    · exact part65038
  · apply takeCell
    · decide +kernel
    · exact part65039
  · apply takeCell
    · decide +kernel
    · exact part65040
  · apply takeCell
    · decide +kernel
    · exact part65041
  · apply takeCell
    · decide +kernel
    · exact part65042
  · apply takeCell
    · decide +kernel
    · exact part65043
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65045
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65060 : scan (.fork 59 deck) 1 7 5 f65060 4 4499 9944 = true := by decide +kernel
theorem part65062 : scan (.fork 59 deck) 1 7 5 f65062 4 6499 9946 = true := by decide +kernel
theorem part65063 : scan (.fork 59 deck) 1 7 5 f65063 4 7499 9947 = true := by decide +kernel
theorem part65065 : scan (.fork 59 deck) 1 7 5 f65065 4 9499 9949 = true := by decide +kernel
theorem part65073 : scan (.fork 59 deck) 1 7 5 f65073 4 17499 9957 = true := by decide +kernel
theorem part3424 : scan (.fork 59 deck) 1 7 6 f3424 3 499 994 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65060
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65062
  · apply takeCell
    · decide +kernel
    · exact part65063
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65065
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65073
  · decide +kernel

theorem part65075 : scan (.fork 59 deck) 1 7 5 f65075 4 599 9950 = true := by decide +kernel
theorem part65076 : scan (.fork 59 deck) 1 7 5 f65076 4 1599 9951 = true := by decide +kernel
theorem part65077 : scan (.fork 59 deck) 1 7 5 f65077 4 2599 9952 = true := by decide +kernel
theorem part65078 : scan (.fork 59 deck) 1 7 5 f65078 4 3599 9953 = true := by decide +kernel
theorem part65079 : scan (.fork 59 deck) 1 7 5 f65079 4 4599 9954 = true := by decide +kernel
theorem part65080 : scan (.fork 59 deck) 1 7 5 f65080 4 5599 9955 = true := by decide +kernel
theorem part65081 : scan (.fork 59 deck) 1 7 5 f65081 4 6599 9956 = true := by decide +kernel
theorem part65082 : scan (.fork 59 deck) 1 7 5 f65082 4 7599 9957 = true := by decide +kernel
theorem part65083 : scan (.fork 59 deck) 1 7 5 f65083 4 8599 9958 = true := by decide +kernel
theorem part65084 : scan (.fork 59 deck) 1 7 5 f65084 4 9599 9959 = true := by decide +kernel
theorem part65085 : scan (.fork 59 deck) 1 7 5 f65085 4 10599 9960 = true := by decide +kernel
theorem part65086 : scan (.fork 59 deck) 1 7 5 f65086 4 11599 9961 = true := by decide +kernel
theorem part65088 : scan (.fork 59 deck) 1 7 5 f65088 4 13599 9963 = true := by decide +kernel
theorem part65089 : scan (.fork 59 deck) 1 7 5 f65089 4 14599 9964 = true := by decide +kernel
theorem part3425 : scan (.fork 59 deck) 1 7 6 f3425 3 599 995 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part65075
  · apply takeCell
    · decide +kernel
    · exact part65076
  · apply takeCell
    · decide +kernel
    · exact part65077
  · apply takeCell
    · decide +kernel
    · exact part65078
  · apply takeCell
    · decide +kernel
    · exact part65079
  · apply takeCell
    · decide +kernel
    · exact part65080
  · apply takeCell
    · decide +kernel
    · exact part65081
  · apply takeCell
    · decide +kernel
    · exact part65082
  · apply takeCell
    · decide +kernel
    · exact part65083
  · apply takeCell
    · decide +kernel
    · exact part65084
  · apply takeCell
    · decide +kernel
    · exact part65085
  · apply takeCell
    · decide +kernel
    · exact part65086
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65088
  · apply takeCell
    · decide +kernel
    · exact part65089
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65100 : scan (.fork 59 deck) 1 7 5 f65100 4 6699 9966 = true := by decide +kernel
theorem part65101 : scan (.fork 59 deck) 1 7 5 f65101 4 7699 9967 = true := by decide +kernel
theorem part65102 : scan (.fork 59 deck) 1 7 5 f65102 4 8699 9968 = true := by decide +kernel
theorem part65103 : scan (.fork 59 deck) 1 7 5 f65103 4 9699 9969 = true := by decide +kernel
theorem part65105 : scan (.fork 59 deck) 1 7 5 f65105 4 11699 9971 = true := by decide +kernel
theorem part65106 : scan (.fork 59 deck) 1 7 5 f65106 4 12699 9972 = true := by decide +kernel
theorem part65107 : scan (.fork 59 deck) 1 7 5 f65107 4 13699 9973 = true := by decide +kernel
theorem part65108 : scan (.fork 59 deck) 1 7 5 f65108 4 14699 9974 = true := by decide +kernel
theorem part3426 : scan (.fork 59 deck) 1 7 6 f3426 3 699 996 = true := by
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
    · exact part65100
  · apply takeCell
    · decide +kernel
    · exact part65101
  · apply takeCell
    · decide +kernel
    · exact part65102
  · apply takeCell
    · decide +kernel
    · exact part65103
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65105
  · apply takeCell
    · decide +kernel
    · exact part65106
  · apply takeCell
    · decide +kernel
    · exact part65107
  · apply takeCell
    · decide +kernel
    · exact part65108
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65113 : scan (.fork 59 deck) 1 7 5 f65113 4 799 9970 = true := by decide +kernel
theorem part65114 : scan (.fork 59 deck) 1 7 5 f65114 4 1799 9971 = true := by decide +kernel
theorem part65115 : scan (.fork 59 deck) 1 7 5 f65115 4 2799 9972 = true := by decide +kernel
theorem part65119 : scan (.fork 59 deck) 1 7 5 f65119 4 6799 9976 = true := by decide +kernel
theorem part65120 : scan (.fork 59 deck) 1 7 5 f65120 4 7799 9977 = true := by decide +kernel
theorem part65121 : scan (.fork 59 deck) 1 7 5 f65121 4 8799 9978 = true := by decide +kernel
theorem part65122 : scan (.fork 59 deck) 1 7 5 f65122 4 9799 9979 = true := by decide +kernel
theorem part65123 : scan (.fork 59 deck) 1 7 5 f65123 4 10799 9980 = true := by decide +kernel
theorem part65129 : scan (.fork 59 deck) 1 7 5 f65129 4 16799 9986 = true := by decide +kernel
theorem part3427 : scan (.fork 59 deck) 1 7 6 f3427 3 799 997 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part65113
  · apply takeCell
    · decide +kernel
    · exact part65114
  · apply takeCell
    · decide +kernel
    · exact part65115
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65119
  · apply takeCell
    · decide +kernel
    · exact part65120
  · apply takeCell
    · decide +kernel
    · exact part65121
  · apply takeCell
    · decide +kernel
    · exact part65122
  · apply takeCell
    · decide +kernel
    · exact part65123
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65129
  · decide +kernel
  · decide +kernel

theorem part65137 : scan (.fork 59 deck) 1 7 5 f65137 4 5899 9985 = true := by decide +kernel
theorem part65138 : scan (.fork 59 deck) 1 7 5 f65138 4 6899 9986 = true := by decide +kernel
theorem part65139 : scan (.fork 59 deck) 1 7 5 f65139 4 7899 9987 = true := by decide +kernel
theorem part65140 : scan (.fork 59 deck) 1 7 5 f65140 4 8899 9988 = true := by decide +kernel
theorem part65141 : scan (.fork 59 deck) 1 7 5 f65141 4 9899 9989 = true := by decide +kernel
theorem part65142 : scan (.fork 59 deck) 1 7 5 f65142 4 10899 9990 = true := by decide +kernel
theorem part65144 : scan (.fork 59 deck) 1 7 5 f65144 4 12899 9992 = true := by decide +kernel
theorem part65146 : scan (.fork 59 deck) 1 7 5 f65146 4 14899 9994 = true := by decide +kernel
theorem part65148 : scan (.fork 59 deck) 1 7 5 f65148 4 16899 9996 = true := by decide +kernel
theorem part65150 : scan (.fork 59 deck) 1 7 5 f65150 4 18899 9998 = true := by decide +kernel
theorem part3428 : scan (.fork 59 deck) 1 7 6 f3428 3 899 998 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65137
  · apply takeCell
    · decide +kernel
    · exact part65138
  · apply takeCell
    · decide +kernel
    · exact part65139
  · apply takeCell
    · decide +kernel
    · exact part65140
  · apply takeCell
    · decide +kernel
    · exact part65141
  · apply takeCell
    · decide +kernel
    · exact part65142
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65144
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65146
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65148
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65150

theorem part65151 : scan (.fork 59 deck) 1 7 5 f65151 4 999 9990 = true := by decide +kernel
theorem part65152 : scan (.fork 59 deck) 1 7 5 f65152 4 1999 9991 = true := by decide +kernel
theorem part65153 : scan (.fork 59 deck) 1 7 5 f65153 4 2999 9992 = true := by decide +kernel
theorem part65154 : scan (.fork 59 deck) 1 7 5 f65154 4 3999 9993 = true := by decide +kernel
theorem part65156 : scan (.fork 59 deck) 1 7 5 f65156 4 5999 9995 = true := by decide +kernel
theorem part65157 : scan (.fork 59 deck) 1 7 5 f65157 4 6999 9996 = true := by decide +kernel
theorem part65158 : scan (.fork 59 deck) 1 7 5 f65158 4 7999 9997 = true := by decide +kernel
theorem part65159 : scan (.fork 59 deck) 1 7 5 f65159 4 8999 9998 = true := by decide +kernel
theorem part65160 : scan (.fork 59 deck) 1 7 5 f65160 4 9999 9999 = true := by decide +kernel
theorem part65161 : scan (.fork 59 deck) 1 7 5 f65161 4 10999 10000 = true := by decide +kernel
theorem part65162 : scan (.fork 59 deck) 1 7 5 f65162 4 11999 10001 = true := by decide +kernel
theorem part65163 : scan (.fork 59 deck) 1 7 5 f65163 4 12999 10002 = true := by decide +kernel
theorem part65165 : scan (.fork 59 deck) 1 7 5 f65165 4 14999 10004 = true := by decide +kernel
theorem part65166 : scan (.fork 59 deck) 1 7 5 f65166 4 15999 10005 = true := by decide +kernel
theorem part65167 : scan (.fork 59 deck) 1 7 5 f65167 4 16999 10006 = true := by decide +kernel
theorem part65168 : scan (.fork 59 deck) 1 7 5 f65168 4 17999 10007 = true := by decide +kernel
theorem part65169 : scan (.fork 59 deck) 1 7 5 f65169 4 18999 10008 = true := by decide +kernel
theorem part3429 : scan (.fork 59 deck) 1 7 6 f3429 3 999 999 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part65151
  · apply takeCell
    · decide +kernel
    · exact part65152
  · apply takeCell
    · decide +kernel
    · exact part65153
  · apply takeCell
    · decide +kernel
    · exact part65154
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65156
  · apply takeCell
    · decide +kernel
    · exact part65157
  · apply takeCell
    · decide +kernel
    · exact part65158
  · apply takeCell
    · decide +kernel
    · exact part65159
  · apply takeCell
    · decide +kernel
    · exact part65160
  · apply takeCell
    · decide +kernel
    · exact part65161
  · apply takeCell
    · decide +kernel
    · exact part65162
  · apply takeCell
    · decide +kernel
    · exact part65163
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65165
  · apply takeCell
    · decide +kernel
    · exact part65166
  · apply takeCell
    · decide +kernel
    · exact part65167
  · apply takeCell
    · decide +kernel
    · exact part65168
  · apply takeCell
    · decide +kernel
    · exact part65169

theorem part65171 : scan (.fork 59 deck) 1 7 5 f65171 4 2099 10001 = true := by decide +kernel
theorem part65172 : scan (.fork 59 deck) 1 7 5 f65172 4 3099 10002 = true := by decide +kernel
theorem part65178 : scan (.fork 59 deck) 1 7 5 f65178 4 9099 10008 = true := by decide +kernel
theorem part65179 : scan (.fork 59 deck) 1 7 5 f65179 4 10099 10009 = true := by decide +kernel
theorem part65180 : scan (.fork 59 deck) 1 7 5 f65180 4 11099 10010 = true := by decide +kernel
theorem part65183 : scan (.fork 59 deck) 1 7 5 f65183 4 14099 10013 = true := by decide +kernel
theorem part65185 : scan (.fork 59 deck) 1 7 5 f65185 4 16099 10015 = true := by decide +kernel
theorem part65187 : scan (.fork 59 deck) 1 7 5 f65187 4 18099 10017 = true := by decide +kernel
theorem part65188 : scan (.fork 59 deck) 1 7 5 f65188 4 19099 10018 = true := by decide +kernel
theorem part3430 : scan (.fork 59 deck) 1 7 6 f3430 3 1099 1000 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65171
  · apply takeCell
    · decide +kernel
    · exact part65172
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65178
  · apply takeCell
    · decide +kernel
    · exact part65179
  · apply takeCell
    · decide +kernel
    · exact part65180
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65183
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65185
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65187
  · apply takeCell
    · decide +kernel
    · exact part65188

theorem part3431 : scan (.fork 59 deck) 1 7 6 f3431 3 1199 1001 = true := by decide +kernel
theorem part65272 : scan (.fork 59 deck) 1 7 5 f65272 4 8599 10057 = true := by decide +kernel
theorem part65274 : scan (.fork 59 deck) 1 7 5 f65274 4 10599 10059 = true := by decide +kernel
theorem part65275 : scan (.fork 59 deck) 1 7 5 f65275 4 11599 10060 = true := by decide +kernel
theorem part65281 : scan (.fork 59 deck) 1 7 5 f65281 4 17599 10066 = true := by decide +kernel
theorem part65282 : scan (.fork 59 deck) 1 7 5 f65282 4 18599 10067 = true := by decide +kernel
theorem part3435 : scan (.fork 59 deck) 1 7 6 f3435 3 1599 1005 = true := by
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
    · exact part65272
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65274
  · apply takeCell
    · decide +kernel
    · exact part65275
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65281
  · apply takeCell
    · decide +kernel
    · exact part65282
  · decide +kernel

theorem part3437 : scan (.fork 59 deck) 1 7 6 f3437 3 1799 1007 = true := by decide +kernel
theorem part3438 : scan (.fork 59 deck) 1 7 6 f3438 3 1899 1008 = true := by decide +kernel
theorem part180 : scan (.fork 59 deck) 1 7 7 f180 2 99 99 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3431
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

theorem part65360 : scan (.fork 59 deck) 1 7 5 f65360 4 209 10010 = true := by decide +kernel
theorem part65361 : scan (.fork 59 deck) 1 7 5 f65361 4 1209 10011 = true := by decide +kernel
theorem part65362 : scan (.fork 59 deck) 1 7 5 f65362 4 2209 10012 = true := by decide +kernel
theorem part65363 : scan (.fork 59 deck) 1 7 5 f65363 4 3209 10013 = true := by decide +kernel
theorem part65364 : scan (.fork 59 deck) 1 7 5 f65364 4 4209 10014 = true := by decide +kernel
theorem part65367 : scan (.fork 59 deck) 1 7 5 f65367 4 7209 10017 = true := by decide +kernel
theorem part65368 : scan (.fork 59 deck) 1 7 5 f65368 4 8209 10018 = true := by decide +kernel
theorem part65369 : scan (.fork 59 deck) 1 7 5 f65369 4 9209 10019 = true := by decide +kernel
theorem part65370 : scan (.fork 59 deck) 1 7 5 f65370 4 10209 10020 = true := by decide +kernel
theorem part3440 : scan (.fork 59 deck) 1 7 6 f3440 3 209 1001 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part65360
  · apply takeCell
    · decide +kernel
    · exact part65361
  · apply takeCell
    · decide +kernel
    · exact part65362
  · apply takeCell
    · decide +kernel
    · exact part65363
  · apply takeCell
    · decide +kernel
    · exact part65364
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65367
  · apply takeCell
    · decide +kernel
    · exact part65368
  · apply takeCell
    · decide +kernel
    · exact part65369
  · apply takeCell
    · decide +kernel
    · exact part65370
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65381 : scan (.fork 59 deck) 1 7 5 f65381 4 2309 10022 = true := by decide +kernel
theorem part65382 : scan (.fork 59 deck) 1 7 5 f65382 4 3309 10023 = true := by decide +kernel
theorem part65383 : scan (.fork 59 deck) 1 7 5 f65383 4 4309 10024 = true := by decide +kernel
theorem part65384 : scan (.fork 59 deck) 1 7 5 f65384 4 5309 10025 = true := by decide +kernel
theorem part65385 : scan (.fork 59 deck) 1 7 5 f65385 4 6309 10026 = true := by decide +kernel
theorem part65387 : scan (.fork 59 deck) 1 7 5 f65387 4 8309 10028 = true := by decide +kernel
theorem part65389 : scan (.fork 59 deck) 1 7 5 f65389 4 10309 10030 = true := by decide +kernel
theorem part3441 : scan (.fork 59 deck) 1 7 6 f3441 3 309 1002 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65381
  · apply takeCell
    · decide +kernel
    · exact part65382
  · apply takeCell
    · decide +kernel
    · exact part65383
  · apply takeCell
    · decide +kernel
    · exact part65384
  · apply takeCell
    · decide +kernel
    · exact part65385
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65387
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65389
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65399 : scan (.fork 59 deck) 1 7 5 f65399 4 1409 10031 = true := by decide +kernel
theorem part65400 : scan (.fork 59 deck) 1 7 5 f65400 4 2409 10032 = true := by decide +kernel
theorem part65401 : scan (.fork 59 deck) 1 7 5 f65401 4 3409 10033 = true := by decide +kernel
theorem part65403 : scan (.fork 59 deck) 1 7 5 f65403 4 5409 10035 = true := by decide +kernel
theorem part65404 : scan (.fork 59 deck) 1 7 5 f65404 4 6409 10036 = true := by decide +kernel
theorem part65405 : scan (.fork 59 deck) 1 7 5 f65405 4 7409 10037 = true := by decide +kernel
theorem part65406 : scan (.fork 59 deck) 1 7 5 f65406 4 8409 10038 = true := by decide +kernel
theorem part65407 : scan (.fork 59 deck) 1 7 5 f65407 4 9409 10039 = true := by decide +kernel
theorem part65408 : scan (.fork 59 deck) 1 7 5 f65408 4 10409 10040 = true := by decide +kernel
theorem part3442 : scan (.fork 59 deck) 1 7 6 f3442 3 409 1003 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65399
  · apply takeCell
    · decide +kernel
    · exact part65400
  · apply takeCell
    · decide +kernel
    · exact part65401
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65403
  · apply takeCell
    · decide +kernel
    · exact part65404
  · apply takeCell
    · decide +kernel
    · exact part65405
  · apply takeCell
    · decide +kernel
    · exact part65406
  · apply takeCell
    · decide +kernel
    · exact part65407
  · apply takeCell
    · decide +kernel
    · exact part65408
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65422 : scan (.fork 59 deck) 1 7 5 f65422 4 5509 10045 = true := by decide +kernel
theorem part65423 : scan (.fork 59 deck) 1 7 5 f65423 4 6509 10046 = true := by decide +kernel
theorem part65424 : scan (.fork 59 deck) 1 7 5 f65424 4 7509 10047 = true := by decide +kernel
theorem part65425 : scan (.fork 59 deck) 1 7 5 f65425 4 8509 10048 = true := by decide +kernel
theorem part65426 : scan (.fork 59 deck) 1 7 5 f65426 4 9509 10049 = true := by decide +kernel
theorem part65427 : scan (.fork 59 deck) 1 7 5 f65427 4 10509 10050 = true := by decide +kernel
theorem part65428 : scan (.fork 59 deck) 1 7 5 f65428 4 11509 10051 = true := by decide +kernel
theorem part3443 : scan (.fork 59 deck) 1 7 6 f3443 3 509 1004 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65422
  · apply takeCell
    · decide +kernel
    · exact part65423
  · apply takeCell
    · decide +kernel
    · exact part65424
  · apply takeCell
    · decide +kernel
    · exact part65425
  · apply takeCell
    · decide +kernel
    · exact part65426
  · apply takeCell
    · decide +kernel
    · exact part65427
  · apply takeCell
    · decide +kernel
    · exact part65428
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65439 : scan (.fork 59 deck) 1 7 5 f65439 4 3609 10053 = true := by decide +kernel
theorem part65440 : scan (.fork 59 deck) 1 7 5 f65440 4 4609 10054 = true := by decide +kernel
theorem part65441 : scan (.fork 59 deck) 1 7 5 f65441 4 5609 10055 = true := by decide +kernel
theorem part65442 : scan (.fork 59 deck) 1 7 5 f65442 4 6609 10056 = true := by decide +kernel
theorem part65443 : scan (.fork 59 deck) 1 7 5 f65443 4 7609 10057 = true := by decide +kernel
theorem part65450 : scan (.fork 59 deck) 1 7 5 f65450 4 14609 10064 = true := by decide +kernel
theorem part3444 : scan (.fork 59 deck) 1 7 6 f3444 3 609 1005 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65439
  · apply takeCell
    · decide +kernel
    · exact part65440
  · apply takeCell
    · decide +kernel
    · exact part65441
  · apply takeCell
    · decide +kernel
    · exact part65442
  · apply takeCell
    · decide +kernel
    · exact part65443
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65450
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3445 : scan (.fork 59 deck) 1 7 6 f3445 3 709 1006 = true := by decide +kernel
theorem part3446 : scan (.fork 59 deck) 1 7 6 f3446 3 809 1007 = true := by decide +kernel
theorem part3447 : scan (.fork 59 deck) 1 7 6 f3447 3 909 1008 = true := by decide +kernel
theorem part65513 : scan (.fork 59 deck) 1 7 5 f65513 4 2009 10091 = true := by decide +kernel
theorem part65516 : scan (.fork 59 deck) 1 7 5 f65516 4 5009 10094 = true := by decide +kernel
theorem part65517 : scan (.fork 59 deck) 1 7 5 f65517 4 6009 10095 = true := by decide +kernel
theorem part65518 : scan (.fork 59 deck) 1 7 5 f65518 4 7009 10096 = true := by decide +kernel
theorem part65520 : scan (.fork 59 deck) 1 7 5 f65520 4 9009 10098 = true := by decide +kernel
theorem part1244901 : scan (.fork 59 deck) 1 7 4 f1244901 5 30009 100992 = true := by decide +kernel
theorem part1244902 : scan (.fork 59 deck) 1 7 4 f1244902 5 40009 100993 = true := by decide +kernel
theorem part1244903 : scan (.fork 59 deck) 1 7 4 f1244903 5 50009 100994 = true := by decide +kernel
theorem part1244904 : scan (.fork 59 deck) 1 7 4 f1244904 5 60009 100995 = true := by decide +kernel
theorem part1244908 : scan (.fork 59 deck) 1 7 4 f1244908 5 100009 100999 = true := by decide +kernel
theorem part1244909 : scan (.fork 59 deck) 1 7 4 f1244909 5 110009 101000 = true := by decide +kernel
theorem part1244917 : scan (.fork 59 deck) 1 7 4 f1244917 5 190009 101008 = true := by decide +kernel
theorem part65521 : scan (.fork 59 deck) 1 7 5 f65521 4 10009 10099 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1244901
  · apply takeCell
    · decide +kernel
    · exact part1244902
  · apply takeCell
    · decide +kernel
    · exact part1244903
  · apply takeCell
    · decide +kernel
    · exact part1244904
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1244908
  · apply takeCell
    · decide +kernel
    · exact part1244909
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1244917

theorem part65522 : scan (.fork 59 deck) 1 7 5 f65522 4 11009 10100 = true := by decide +kernel
theorem part1244940 : scan (.fork 59 deck) 1 7 4 f1244940 5 42009 101013 = true := by decide +kernel
theorem part1244942 : scan (.fork 59 deck) 1 7 4 f1244942 5 62009 101015 = true := by decide +kernel
theorem part1244945 : scan (.fork 59 deck) 1 7 4 f1244945 5 92009 101018 = true := by decide +kernel
theorem part1244946 : scan (.fork 59 deck) 1 7 4 f1244946 5 102009 101019 = true := by decide +kernel
theorem part1244947 : scan (.fork 59 deck) 1 7 4 f1244947 5 112009 101020 = true := by decide +kernel
theorem part1244949 : scan (.fork 59 deck) 1 7 4 f1244949 5 132009 101022 = true := by decide +kernel
theorem part65523 : scan (.fork 59 deck) 1 7 5 f65523 4 12009 10101 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1244940
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1244942
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1244945
  · apply takeCell
    · decide +kernel
    · exact part1244946
  · apply takeCell
    · decide +kernel
    · exact part1244947
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1244949
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65524 : scan (.fork 59 deck) 1 7 5 f65524 4 13009 10102 = true := by decide +kernel
theorem part65525 : scan (.fork 59 deck) 1 7 5 f65525 4 14009 10103 = true := by decide +kernel
theorem part65526 : scan (.fork 59 deck) 1 7 5 f65526 4 15009 10104 = true := by decide +kernel
theorem part65527 : scan (.fork 59 deck) 1 7 5 f65527 4 16009 10105 = true := by decide +kernel
theorem part65529 : scan (.fork 59 deck) 1 7 5 f65529 4 18009 10107 = true := by decide +kernel
theorem part65530 : scan (.fork 59 deck) 1 7 5 f65530 4 19009 10108 = true := by decide +kernel
theorem part3448 : scan (.fork 59 deck) 1 7 6 f3448 3 1009 1009 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65513
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65516
  · apply takeCell
    · decide +kernel
    · exact part65517
  · apply takeCell
    · decide +kernel
    · exact part65518
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65520
  · apply takeCell
    · decide +kernel
    · exact part65521
  · apply takeCell
    · decide +kernel
    · exact part65522
  · apply takeCell
    · decide +kernel
    · exact part65523
  · apply takeCell
    · decide +kernel
    · exact part65524
  · apply takeCell
    · decide +kernel
    · exact part65525
  · apply takeCell
    · decide +kernel
    · exact part65526
  · apply takeCell
    · decide +kernel
    · exact part65527
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65529
  · apply takeCell
    · decide +kernel
    · exact part65530

theorem part65540 : scan (.fork 59 deck) 1 7 5 f65540 4 10109 10109 = true := by decide +kernel
theorem part65541 : scan (.fork 59 deck) 1 7 5 f65541 4 11109 10110 = true := by decide +kernel
theorem part65542 : scan (.fork 59 deck) 1 7 5 f65542 4 12109 10111 = true := by decide +kernel
theorem part65543 : scan (.fork 59 deck) 1 7 5 f65543 4 13109 10112 = true := by decide +kernel
theorem part65545 : scan (.fork 59 deck) 1 7 5 f65545 4 15109 10114 = true := by decide +kernel
theorem part65546 : scan (.fork 59 deck) 1 7 5 f65546 4 16109 10115 = true := by decide +kernel
theorem part65547 : scan (.fork 59 deck) 1 7 5 f65547 4 17109 10116 = true := by decide +kernel
theorem part65548 : scan (.fork 59 deck) 1 7 5 f65548 4 18109 10117 = true := by decide +kernel
theorem part65549 : scan (.fork 59 deck) 1 7 5 f65549 4 19109 10118 = true := by decide +kernel
theorem part3449 : scan (.fork 59 deck) 1 7 6 f3449 3 1109 1010 = true := by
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
    · exact part65540
  · apply takeCell
    · decide +kernel
    · exact part65541
  · apply takeCell
    · decide +kernel
    · exact part65542
  · apply takeCell
    · decide +kernel
    · exact part65543
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65545
  · apply takeCell
    · decide +kernel
    · exact part65546
  · apply takeCell
    · decide +kernel
    · exact part65547
  · apply takeCell
    · decide +kernel
    · exact part65548
  · apply takeCell
    · decide +kernel
    · exact part65549

theorem part3450 : scan (.fork 59 deck) 1 7 6 f3450 3 1209 1011 = true := by decide +kernel
theorem part181 : scan (.fork 59 deck) 1 7 7 f181 2 109 100 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3446
  · apply takeCell
    · decide +kernel
    · exact part3447
  · apply takeCell
    · decide +kernel
    · exact part3448
  · apply takeCell
    · decide +kernel
    · exact part3449
  · apply takeCell
    · decide +kernel
    · exact part3450
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3459 : scan (.fork 59 deck) 1 7 6 f3459 3 219 1011 = true := by decide +kernel
theorem part3460 : scan (.fork 59 deck) 1 7 6 f3460 3 319 1012 = true := by decide +kernel
theorem part3461 : scan (.fork 59 deck) 1 7 6 f3461 3 419 1013 = true := by decide +kernel
theorem part65780 : scan (.fork 59 deck) 1 7 5 f65780 4 2519 10142 = true := by decide +kernel
theorem part65782 : scan (.fork 59 deck) 1 7 5 f65782 4 4519 10144 = true := by decide +kernel
theorem part65783 : scan (.fork 59 deck) 1 7 5 f65783 4 5519 10145 = true := by decide +kernel
theorem part65784 : scan (.fork 59 deck) 1 7 5 f65784 4 6519 10146 = true := by decide +kernel
theorem part65785 : scan (.fork 59 deck) 1 7 5 f65785 4 7519 10147 = true := by decide +kernel
theorem part65786 : scan (.fork 59 deck) 1 7 5 f65786 4 8519 10148 = true := by decide +kernel
theorem part65789 : scan (.fork 59 deck) 1 7 5 f65789 4 11519 10151 = true := by decide +kernel
theorem part3462 : scan (.fork 59 deck) 1 7 6 f3462 3 519 1014 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65780
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65782
  · apply takeCell
    · decide +kernel
    · exact part65783
  · apply takeCell
    · decide +kernel
    · exact part65784
  · apply takeCell
    · decide +kernel
    · exact part65785
  · apply takeCell
    · decide +kernel
    · exact part65786
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65789
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65800 : scan (.fork 59 deck) 1 7 5 f65800 4 3619 10153 = true := by decide +kernel
theorem part65801 : scan (.fork 59 deck) 1 7 5 f65801 4 4619 10154 = true := by decide +kernel
theorem part65802 : scan (.fork 59 deck) 1 7 5 f65802 4 5619 10155 = true := by decide +kernel
theorem part65804 : scan (.fork 59 deck) 1 7 5 f65804 4 7619 10157 = true := by decide +kernel
theorem part65807 : scan (.fork 59 deck) 1 7 5 f65807 4 10619 10160 = true := by decide +kernel
theorem part65808 : scan (.fork 59 deck) 1 7 5 f65808 4 11619 10161 = true := by decide +kernel
theorem part65809 : scan (.fork 59 deck) 1 7 5 f65809 4 12619 10162 = true := by decide +kernel
theorem part3463 : scan (.fork 59 deck) 1 7 6 f3463 3 619 1015 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65800
  · apply takeCell
    · decide +kernel
    · exact part65801
  · apply takeCell
    · decide +kernel
    · exact part65802
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65804
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65807
  · apply takeCell
    · decide +kernel
    · exact part65808
  · apply takeCell
    · decide +kernel
    · exact part65809
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65820 : scan (.fork 59 deck) 1 7 5 f65820 4 4719 10164 = true := by decide +kernel
theorem part65821 : scan (.fork 59 deck) 1 7 5 f65821 4 5719 10165 = true := by decide +kernel
theorem part65822 : scan (.fork 59 deck) 1 7 5 f65822 4 6719 10166 = true := by decide +kernel
theorem part65823 : scan (.fork 59 deck) 1 7 5 f65823 4 7719 10167 = true := by decide +kernel
theorem part65824 : scan (.fork 59 deck) 1 7 5 f65824 4 8719 10168 = true := by decide +kernel
theorem part65825 : scan (.fork 59 deck) 1 7 5 f65825 4 9719 10169 = true := by decide +kernel
theorem part65827 : scan (.fork 59 deck) 1 7 5 f65827 4 11719 10171 = true := by decide +kernel
theorem part65828 : scan (.fork 59 deck) 1 7 5 f65828 4 12719 10172 = true := by decide +kernel
theorem part65829 : scan (.fork 59 deck) 1 7 5 f65829 4 13719 10173 = true := by decide +kernel
theorem part65830 : scan (.fork 59 deck) 1 7 5 f65830 4 14719 10174 = true := by decide +kernel
theorem part3464 : scan (.fork 59 deck) 1 7 6 f3464 3 719 1016 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65820
  · apply takeCell
    · decide +kernel
    · exact part65821
  · apply takeCell
    · decide +kernel
    · exact part65822
  · apply takeCell
    · decide +kernel
    · exact part65823
  · apply takeCell
    · decide +kernel
    · exact part65824
  · apply takeCell
    · decide +kernel
    · exact part65825
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65827
  · apply takeCell
    · decide +kernel
    · exact part65828
  · apply takeCell
    · decide +kernel
    · exact part65829
  · apply takeCell
    · decide +kernel
    · exact part65830
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part65840 : scan (.fork 59 deck) 1 7 5 f65840 4 5819 10175 = true := by decide +kernel
theorem part65841 : scan (.fork 59 deck) 1 7 5 f65841 4 6819 10176 = true := by decide +kernel
theorem part65842 : scan (.fork 59 deck) 1 7 5 f65842 4 7819 10177 = true := by decide +kernel
theorem part65845 : scan (.fork 59 deck) 1 7 5 f65845 4 10819 10180 = true := by decide +kernel
theorem part65847 : scan (.fork 59 deck) 1 7 5 f65847 4 12819 10182 = true := by decide +kernel
theorem part65848 : scan (.fork 59 deck) 1 7 5 f65848 4 13819 10183 = true := by decide +kernel
theorem part65849 : scan (.fork 59 deck) 1 7 5 f65849 4 14819 10184 = true := by decide +kernel
theorem part3465 : scan (.fork 59 deck) 1 7 6 f3465 3 819 1017 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65840
  · apply takeCell
    · decide +kernel
    · exact part65841
  · apply takeCell
    · decide +kernel
    · exact part65842
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65845
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part65847
  · apply takeCell
    · decide +kernel
    · exact part65848
  · apply takeCell
    · decide +kernel
    · exact part65849
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3466 : scan (.fork 59 deck) 1 7 6 f3466 3 919 1018 = true := by decide +kernel
theorem part3467 : scan (.fork 59 deck) 1 7 6 f3467 3 1019 1019 = true := by decide +kernel
theorem part3468 : scan (.fork 59 deck) 1 7 6 f3468 3 1119 1020 = true := by decide +kernel
theorem part3469 : scan (.fork 59 deck) 1 7 6 f3469 3 1219 1021 = true := by decide +kernel
theorem part182 : scan (.fork 59 deck) 1 7 7 f182 2 119 101 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3459
  · apply takeCell
    · decide +kernel
    · exact part3460
  · apply takeCell
    · decide +kernel
    · exact part3461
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

theorem part3479 : scan (.fork 59 deck) 1 7 6 f3479 3 329 1022 = true := by decide +kernel
theorem part66120 : scan (.fork 59 deck) 1 7 5 f66120 4 429 10230 = true := by decide +kernel
theorem part66123 : scan (.fork 59 deck) 1 7 5 f66123 4 3429 10233 = true := by decide +kernel
theorem part66125 : scan (.fork 59 deck) 1 7 5 f66125 4 5429 10235 = true := by decide +kernel
theorem part66127 : scan (.fork 59 deck) 1 7 5 f66127 4 7429 10237 = true := by decide +kernel
theorem part66128 : scan (.fork 59 deck) 1 7 5 f66128 4 8429 10238 = true := by decide +kernel
theorem part66129 : scan (.fork 59 deck) 1 7 5 f66129 4 9429 10239 = true := by decide +kernel
theorem part66130 : scan (.fork 59 deck) 1 7 5 f66130 4 10429 10240 = true := by decide +kernel
theorem part3480 : scan (.fork 59 deck) 1 7 6 f3480 3 429 1023 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part66120
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66123
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66125
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66127
  · apply takeCell
    · decide +kernel
    · exact part66128
  · apply takeCell
    · decide +kernel
    · exact part66129
  · apply takeCell
    · decide +kernel
    · exact part66130
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66143 : scan (.fork 59 deck) 1 7 5 f66143 4 4529 10244 = true := by decide +kernel
theorem part66145 : scan (.fork 59 deck) 1 7 5 f66145 4 6529 10246 = true := by decide +kernel
theorem part66146 : scan (.fork 59 deck) 1 7 5 f66146 4 7529 10247 = true := by decide +kernel
theorem part66147 : scan (.fork 59 deck) 1 7 5 f66147 4 8529 10248 = true := by decide +kernel
theorem part3481 : scan (.fork 59 deck) 1 7 6 f3481 3 529 1024 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66143
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66145
  · apply takeCell
    · decide +kernel
    · exact part66146
  · apply takeCell
    · decide +kernel
    · exact part66147
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3482 : scan (.fork 59 deck) 1 7 6 f3482 3 629 1025 = true := by decide +kernel
theorem part3483 : scan (.fork 59 deck) 1 7 6 f3483 3 729 1026 = true := by decide +kernel
theorem part66200 : scan (.fork 59 deck) 1 7 5 f66200 4 4829 10274 = true := by decide +kernel
theorem part66203 : scan (.fork 59 deck) 1 7 5 f66203 4 7829 10277 = true := by decide +kernel
theorem part66205 : scan (.fork 59 deck) 1 7 5 f66205 4 9829 10279 = true := by decide +kernel
theorem part66207 : scan (.fork 59 deck) 1 7 5 f66207 4 11829 10281 = true := by decide +kernel
theorem part66208 : scan (.fork 59 deck) 1 7 5 f66208 4 12829 10282 = true := by decide +kernel
theorem part66209 : scan (.fork 59 deck) 1 7 5 f66209 4 13829 10283 = true := by decide +kernel
theorem part3484 : scan (.fork 59 deck) 1 7 6 f3484 3 829 1027 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66200
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66203
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66205
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66207
  · apply takeCell
    · decide +kernel
    · exact part66208
  · apply takeCell
    · decide +kernel
    · exact part66209
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66220 : scan (.fork 59 deck) 1 7 5 f66220 4 5929 10285 = true := by decide +kernel
theorem part66221 : scan (.fork 59 deck) 1 7 5 f66221 4 6929 10286 = true := by decide +kernel
theorem part66222 : scan (.fork 59 deck) 1 7 5 f66222 4 7929 10287 = true := by decide +kernel
theorem part66223 : scan (.fork 59 deck) 1 7 5 f66223 4 8929 10288 = true := by decide +kernel
theorem part66225 : scan (.fork 59 deck) 1 7 5 f66225 4 10929 10290 = true := by decide +kernel
theorem part66226 : scan (.fork 59 deck) 1 7 5 f66226 4 11929 10291 = true := by decide +kernel
theorem part66227 : scan (.fork 59 deck) 1 7 5 f66227 4 12929 10292 = true := by decide +kernel
theorem part66229 : scan (.fork 59 deck) 1 7 5 f66229 4 14929 10294 = true := by decide +kernel
theorem part66230 : scan (.fork 59 deck) 1 7 5 f66230 4 15929 10295 = true := by decide +kernel
theorem part3485 : scan (.fork 59 deck) 1 7 6 f3485 3 929 1028 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66220
  · apply takeCell
    · decide +kernel
    · exact part66221
  · apply takeCell
    · decide +kernel
    · exact part66222
  · apply takeCell
    · decide +kernel
    · exact part66223
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66225
  · apply takeCell
    · decide +kernel
    · exact part66226
  · apply takeCell
    · decide +kernel
    · exact part66227
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66229
  · apply takeCell
    · decide +kernel
    · exact part66230
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66240 : scan (.fork 59 deck) 1 7 5 f66240 4 7029 10296 = true := by decide +kernel
theorem part66241 : scan (.fork 59 deck) 1 7 5 f66241 4 8029 10297 = true := by decide +kernel
theorem part66243 : scan (.fork 59 deck) 1 7 5 f66243 4 10029 10299 = true := by decide +kernel
theorem part66244 : scan (.fork 59 deck) 1 7 5 f66244 4 11029 10300 = true := by decide +kernel
theorem part66245 : scan (.fork 59 deck) 1 7 5 f66245 4 12029 10301 = true := by decide +kernel
theorem part66246 : scan (.fork 59 deck) 1 7 5 f66246 4 13029 10302 = true := by decide +kernel
theorem part66247 : scan (.fork 59 deck) 1 7 5 f66247 4 14029 10303 = true := by decide +kernel
theorem part66248 : scan (.fork 59 deck) 1 7 5 f66248 4 15029 10304 = true := by decide +kernel
theorem part66249 : scan (.fork 59 deck) 1 7 5 f66249 4 16029 10305 = true := by decide +kernel
theorem part66250 : scan (.fork 59 deck) 1 7 5 f66250 4 17029 10306 = true := by decide +kernel
theorem part3486 : scan (.fork 59 deck) 1 7 6 f3486 3 1029 1029 = true := by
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
    · exact part66240
  · apply takeCell
    · decide +kernel
    · exact part66241
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66243
  · apply takeCell
    · decide +kernel
    · exact part66244
  · apply takeCell
    · decide +kernel
    · exact part66245
  · apply takeCell
    · decide +kernel
    · exact part66246
  · apply takeCell
    · decide +kernel
    · exact part66247
  · apply takeCell
    · decide +kernel
    · exact part66248
  · apply takeCell
    · decide +kernel
    · exact part66249
  · apply takeCell
    · decide +kernel
    · exact part66250
  · decide +kernel
  · decide +kernel

theorem part66262 : scan (.fork 59 deck) 1 7 5 f66262 4 10129 10309 = true := by decide +kernel
theorem part66264 : scan (.fork 59 deck) 1 7 5 f66264 4 12129 10311 = true := by decide +kernel
theorem part66265 : scan (.fork 59 deck) 1 7 5 f66265 4 13129 10312 = true := by decide +kernel
theorem part66266 : scan (.fork 59 deck) 1 7 5 f66266 4 14129 10313 = true := by decide +kernel
theorem part66268 : scan (.fork 59 deck) 1 7 5 f66268 4 16129 10315 = true := by decide +kernel
theorem part3487 : scan (.fork 59 deck) 1 7 6 f3487 3 1129 1030 = true := by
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
    · exact part66262
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66264
  · apply takeCell
    · decide +kernel
    · exact part66265
  · apply takeCell
    · decide +kernel
    · exact part66266
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66268
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66280 : scan (.fork 59 deck) 1 7 5 f66280 4 9229 10318 = true := by decide +kernel
theorem part66281 : scan (.fork 59 deck) 1 7 5 f66281 4 10229 10319 = true := by decide +kernel
theorem part1259360 : scan (.fork 59 deck) 1 7 4 f1259360 5 31229 103202 = true := by decide +kernel
theorem part1259361 : scan (.fork 59 deck) 1 7 4 f1259361 5 41229 103203 = true := by decide +kernel
theorem part1259362 : scan (.fork 59 deck) 1 7 4 f1259362 5 51229 103204 = true := by decide +kernel
theorem part1259364 : scan (.fork 59 deck) 1 7 4 f1259364 5 71229 103206 = true := by decide +kernel
theorem part1259368 : scan (.fork 59 deck) 1 7 4 f1259368 5 111229 103210 = true := by decide +kernel
theorem part1259369 : scan (.fork 59 deck) 1 7 4 f1259369 5 121229 103211 = true := by decide +kernel
theorem part66282 : scan (.fork 59 deck) 1 7 5 f66282 4 11229 10320 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1259360
  · apply takeCell
    · decide +kernel
    · exact part1259361
  · apply takeCell
    · decide +kernel
    · exact part1259362
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1259364
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1259368
  · apply takeCell
    · decide +kernel
    · exact part1259369
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66283 : scan (.fork 59 deck) 1 7 5 f66283 4 12229 10321 = true := by decide +kernel
theorem part66284 : scan (.fork 59 deck) 1 7 5 f66284 4 13229 10322 = true := by decide +kernel
theorem part66286 : scan (.fork 59 deck) 1 7 5 f66286 4 15229 10324 = true := by decide +kernel
theorem part66287 : scan (.fork 59 deck) 1 7 5 f66287 4 16229 10325 = true := by decide +kernel
theorem part66288 : scan (.fork 59 deck) 1 7 5 f66288 4 17229 10326 = true := by decide +kernel
theorem part66289 : scan (.fork 59 deck) 1 7 5 f66289 4 18229 10327 = true := by decide +kernel
theorem part3488 : scan (.fork 59 deck) 1 7 6 f3488 3 1229 1031 = true := by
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
    · exact part66280
  · apply takeCell
    · decide +kernel
    · exact part66281
  · apply takeCell
    · decide +kernel
    · exact part66282
  · apply takeCell
    · decide +kernel
    · exact part66283
  · apply takeCell
    · decide +kernel
    · exact part66284
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66286
  · apply takeCell
    · decide +kernel
    · exact part66287
  · apply takeCell
    · decide +kernel
    · exact part66288
  · apply takeCell
    · decide +kernel
    · exact part66289
  · decide +kernel

theorem part66299 : scan (.fork 59 deck) 1 7 5 f66299 4 9329 10328 = true := by decide +kernel
theorem part66300 : scan (.fork 59 deck) 1 7 5 f66300 4 10329 10329 = true := by decide +kernel
theorem part66301 : scan (.fork 59 deck) 1 7 5 f66301 4 11329 10330 = true := by decide +kernel
theorem part66306 : scan (.fork 59 deck) 1 7 5 f66306 4 16329 10335 = true := by decide +kernel
theorem part66307 : scan (.fork 59 deck) 1 7 5 f66307 4 17329 10336 = true := by decide +kernel
theorem part66308 : scan (.fork 59 deck) 1 7 5 f66308 4 18329 10337 = true := by decide +kernel
theorem part66309 : scan (.fork 59 deck) 1 7 5 f66309 4 19329 10338 = true := by decide +kernel
theorem part3489 : scan (.fork 59 deck) 1 7 6 f3489 3 1329 1032 = true := by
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
    · exact part66299
  · apply takeCell
    · decide +kernel
    · exact part66300
  · apply takeCell
    · decide +kernel
    · exact part66301
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66306
  · apply takeCell
    · decide +kernel
    · exact part66307
  · apply takeCell
    · decide +kernel
    · exact part66308
  · apply takeCell
    · decide +kernel
    · exact part66309

theorem part3490 : scan (.fork 59 deck) 1 7 6 f3490 3 1429 1033 = true := by decide +kernel
theorem part183 : scan (.fork 59 deck) 1 7 7 f183 2 129 102 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3490
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3497 : scan (.fork 59 deck) 1 7 6 f3497 3 239 1031 = true := by decide +kernel
theorem part3498 : scan (.fork 59 deck) 1 7 6 f3498 3 339 1032 = true := by decide +kernel
theorem part3499 : scan (.fork 59 deck) 1 7 6 f3499 3 439 1033 = true := by decide +kernel
theorem part3500 : scan (.fork 59 deck) 1 7 6 f3500 3 539 1034 = true := by decide +kernel
theorem part3501 : scan (.fork 59 deck) 1 7 6 f3501 3 639 1035 = true := by decide +kernel
theorem part66542 : scan (.fork 59 deck) 1 7 5 f66542 4 4739 10364 = true := by decide +kernel
theorem part66543 : scan (.fork 59 deck) 1 7 5 f66543 4 5739 10365 = true := by decide +kernel
theorem part66544 : scan (.fork 59 deck) 1 7 5 f66544 4 6739 10366 = true := by decide +kernel
theorem part66545 : scan (.fork 59 deck) 1 7 5 f66545 4 7739 10367 = true := by decide +kernel
theorem part66546 : scan (.fork 59 deck) 1 7 5 f66546 4 8739 10368 = true := by decide +kernel
theorem part66547 : scan (.fork 59 deck) 1 7 5 f66547 4 9739 10369 = true := by decide +kernel
theorem part66548 : scan (.fork 59 deck) 1 7 5 f66548 4 10739 10370 = true := by decide +kernel
theorem part66552 : scan (.fork 59 deck) 1 7 5 f66552 4 14739 10374 = true := by decide +kernel
theorem part66553 : scan (.fork 59 deck) 1 7 5 f66553 4 15739 10375 = true := by decide +kernel
theorem part66554 : scan (.fork 59 deck) 1 7 5 f66554 4 16739 10376 = true := by decide +kernel
theorem part66555 : scan (.fork 59 deck) 1 7 5 f66555 4 17739 10377 = true := by decide +kernel
theorem part66556 : scan (.fork 59 deck) 1 7 5 f66556 4 18739 10378 = true := by decide +kernel
theorem part3502 : scan (.fork 59 deck) 1 7 6 f3502 3 739 1036 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66542
  · apply takeCell
    · decide +kernel
    · exact part66543
  · apply takeCell
    · decide +kernel
    · exact part66544
  · apply takeCell
    · decide +kernel
    · exact part66545
  · apply takeCell
    · decide +kernel
    · exact part66546
  · apply takeCell
    · decide +kernel
    · exact part66547
  · apply takeCell
    · decide +kernel
    · exact part66548
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66552
  · apply takeCell
    · decide +kernel
    · exact part66553
  · apply takeCell
    · decide +kernel
    · exact part66554
  · apply takeCell
    · decide +kernel
    · exact part66555
  · apply takeCell
    · decide +kernel
    · exact part66556

theorem part66560 : scan (.fork 59 deck) 1 7 5 f66560 4 3839 10373 = true := by decide +kernel
theorem part66561 : scan (.fork 59 deck) 1 7 5 f66561 4 4839 10374 = true := by decide +kernel
theorem part66563 : scan (.fork 59 deck) 1 7 5 f66563 4 6839 10376 = true := by decide +kernel
theorem part66564 : scan (.fork 59 deck) 1 7 5 f66564 4 7839 10377 = true := by decide +kernel
theorem part66568 : scan (.fork 59 deck) 1 7 5 f66568 4 11839 10381 = true := by decide +kernel
theorem part66569 : scan (.fork 59 deck) 1 7 5 f66569 4 12839 10382 = true := by decide +kernel
theorem part3503 : scan (.fork 59 deck) 1 7 6 f3503 3 839 1037 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66560
  · apply takeCell
    · decide +kernel
    · exact part66561
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66563
  · apply takeCell
    · decide +kernel
    · exact part66564
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66568
  · apply takeCell
    · decide +kernel
    · exact part66569
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66581 : scan (.fork 59 deck) 1 7 5 f66581 4 5939 10385 = true := by decide +kernel
theorem part66582 : scan (.fork 59 deck) 1 7 5 f66582 4 6939 10386 = true := by decide +kernel
theorem part66583 : scan (.fork 59 deck) 1 7 5 f66583 4 7939 10387 = true := by decide +kernel
theorem part66584 : scan (.fork 59 deck) 1 7 5 f66584 4 8939 10388 = true := by decide +kernel
theorem part66587 : scan (.fork 59 deck) 1 7 5 f66587 4 11939 10391 = true := by decide +kernel
theorem part66588 : scan (.fork 59 deck) 1 7 5 f66588 4 12939 10392 = true := by decide +kernel
theorem part66589 : scan (.fork 59 deck) 1 7 5 f66589 4 13939 10393 = true := by decide +kernel
theorem part66590 : scan (.fork 59 deck) 1 7 5 f66590 4 14939 10394 = true := by decide +kernel
theorem part3504 : scan (.fork 59 deck) 1 7 6 f3504 3 939 1038 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66581
  · apply takeCell
    · decide +kernel
    · exact part66582
  · apply takeCell
    · decide +kernel
    · exact part66583
  · apply takeCell
    · decide +kernel
    · exact part66584
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66587
  · apply takeCell
    · decide +kernel
    · exact part66588
  · apply takeCell
    · decide +kernel
    · exact part66589
  · apply takeCell
    · decide +kernel
    · exact part66590
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66600 : scan (.fork 59 deck) 1 7 5 f66600 4 6039 10395 = true := by decide +kernel
theorem part66603 : scan (.fork 59 deck) 1 7 5 f66603 4 9039 10398 = true := by decide +kernel
theorem part66604 : scan (.fork 59 deck) 1 7 5 f66604 4 10039 10399 = true := by decide +kernel
theorem part66605 : scan (.fork 59 deck) 1 7 5 f66605 4 11039 10400 = true := by decide +kernel
theorem part66606 : scan (.fork 59 deck) 1 7 5 f66606 4 12039 10401 = true := by decide +kernel
theorem part66607 : scan (.fork 59 deck) 1 7 5 f66607 4 13039 10402 = true := by decide +kernel
theorem part3505 : scan (.fork 59 deck) 1 7 6 f3505 3 1039 1039 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66600
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66603
  · apply takeCell
    · decide +kernel
    · exact part66604
  · apply takeCell
    · decide +kernel
    · exact part66605
  · apply takeCell
    · decide +kernel
    · exact part66606
  · apply takeCell
    · decide +kernel
    · exact part66607
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3506 : scan (.fork 59 deck) 1 7 6 f3506 3 1139 1040 = true := by decide +kernel
theorem part3507 : scan (.fork 59 deck) 1 7 6 f3507 3 1239 1041 = true := by decide +kernel
theorem part3508 : scan (.fork 59 deck) 1 7 6 f3508 3 1339 1042 = true := by decide +kernel
theorem part66679 : scan (.fork 59 deck) 1 7 5 f66679 4 9439 10438 = true := by decide +kernel
theorem part66680 : scan (.fork 59 deck) 1 7 5 f66680 4 10439 10439 = true := by decide +kernel
theorem part66681 : scan (.fork 59 deck) 1 7 5 f66681 4 11439 10440 = true := by decide +kernel
theorem part66682 : scan (.fork 59 deck) 1 7 5 f66682 4 12439 10441 = true := by decide +kernel
theorem part66683 : scan (.fork 59 deck) 1 7 5 f66683 4 13439 10442 = true := by decide +kernel
theorem part66687 : scan (.fork 59 deck) 1 7 5 f66687 4 17439 10446 = true := by decide +kernel
theorem part66688 : scan (.fork 59 deck) 1 7 5 f66688 4 18439 10447 = true := by decide +kernel
theorem part66689 : scan (.fork 59 deck) 1 7 5 f66689 4 19439 10448 = true := by decide +kernel
theorem part3509 : scan (.fork 59 deck) 1 7 6 f3509 3 1439 1043 = true := by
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
    · exact part66679
  · apply takeCell
    · decide +kernel
    · exact part66680
  · apply takeCell
    · decide +kernel
    · exact part66681
  · apply takeCell
    · decide +kernel
    · exact part66682
  · apply takeCell
    · decide +kernel
    · exact part66683
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66687
  · apply takeCell
    · decide +kernel
    · exact part66688
  · apply takeCell
    · decide +kernel
    · exact part66689

theorem part66695 : scan (.fork 59 deck) 1 7 5 f66695 4 6539 10445 = true := by decide +kernel
theorem part66696 : scan (.fork 59 deck) 1 7 5 f66696 4 7539 10446 = true := by decide +kernel
theorem part66697 : scan (.fork 59 deck) 1 7 5 f66697 4 8539 10447 = true := by decide +kernel
theorem part66699 : scan (.fork 59 deck) 1 7 5 f66699 4 10539 10449 = true := by decide +kernel
theorem part66704 : scan (.fork 59 deck) 1 7 5 f66704 4 15539 10454 = true := by decide +kernel
theorem part66705 : scan (.fork 59 deck) 1 7 5 f66705 4 16539 10455 = true := by decide +kernel
theorem part66708 : scan (.fork 59 deck) 1 7 5 f66708 4 19539 10458 = true := by decide +kernel
theorem part3510 : scan (.fork 59 deck) 1 7 6 f3510 3 1539 1044 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66695
  · apply takeCell
    · decide +kernel
    · exact part66696
  · apply takeCell
    · decide +kernel
    · exact part66697
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66699
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66704
  · apply takeCell
    · decide +kernel
    · exact part66705
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66708

theorem part66713 : scan (.fork 59 deck) 1 7 5 f66713 4 5639 10454 = true := by decide +kernel
theorem part66714 : scan (.fork 59 deck) 1 7 5 f66714 4 6639 10455 = true := by decide +kernel
theorem part66715 : scan (.fork 59 deck) 1 7 5 f66715 4 7639 10456 = true := by decide +kernel
theorem part66718 : scan (.fork 59 deck) 1 7 5 f66718 4 10639 10459 = true := by decide +kernel
theorem part66720 : scan (.fork 59 deck) 1 7 5 f66720 4 12639 10461 = true := by decide +kernel
theorem part66721 : scan (.fork 59 deck) 1 7 5 f66721 4 13639 10462 = true := by decide +kernel
theorem part66722 : scan (.fork 59 deck) 1 7 5 f66722 4 14639 10463 = true := by decide +kernel
theorem part66723 : scan (.fork 59 deck) 1 7 5 f66723 4 15639 10464 = true := by decide +kernel
theorem part66724 : scan (.fork 59 deck) 1 7 5 f66724 4 16639 10465 = true := by decide +kernel
theorem part3511 : scan (.fork 59 deck) 1 7 6 f3511 3 1639 1045 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66713
  · apply takeCell
    · decide +kernel
    · exact part66714
  · apply takeCell
    · decide +kernel
    · exact part66715
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66718
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66720
  · apply takeCell
    · decide +kernel
    · exact part66721
  · apply takeCell
    · decide +kernel
    · exact part66722
  · apply takeCell
    · decide +kernel
    · exact part66723
  · apply takeCell
    · decide +kernel
    · exact part66724
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66728 : scan (.fork 59 deck) 1 7 5 f66728 4 1739 10460 = true := by decide +kernel
theorem part66729 : scan (.fork 59 deck) 1 7 5 f66729 4 2739 10461 = true := by decide +kernel
theorem part66731 : scan (.fork 59 deck) 1 7 5 f66731 4 4739 10463 = true := by decide +kernel
theorem part66736 : scan (.fork 59 deck) 1 7 5 f66736 4 9739 10468 = true := by decide +kernel
theorem part66744 : scan (.fork 59 deck) 1 7 5 f66744 4 17739 10476 = true := by decide +kernel
theorem part3512 : scan (.fork 59 deck) 1 7 6 f3512 3 1739 1046 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part66728
  · apply takeCell
    · decide +kernel
    · exact part66729
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66731
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66736
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66744
  · decide +kernel
  · decide +kernel

theorem part66749 : scan (.fork 59 deck) 1 7 5 f66749 4 3839 10472 = true := by decide +kernel
theorem part66752 : scan (.fork 59 deck) 1 7 5 f66752 4 6839 10475 = true := by decide +kernel
theorem part66754 : scan (.fork 59 deck) 1 7 5 f66754 4 8839 10477 = true := by decide +kernel
theorem part66756 : scan (.fork 59 deck) 1 7 5 f66756 4 10839 10479 = true := by decide +kernel
theorem part66757 : scan (.fork 59 deck) 1 7 5 f66757 4 11839 10480 = true := by decide +kernel
theorem part66758 : scan (.fork 59 deck) 1 7 5 f66758 4 12839 10481 = true := by decide +kernel
theorem part3513 : scan (.fork 59 deck) 1 7 6 f3513 3 1839 1047 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66749
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66752
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66754
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66756
  · apply takeCell
    · decide +kernel
    · exact part66757
  · apply takeCell
    · decide +kernel
    · exact part66758
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3514 : scan (.fork 59 deck) 1 7 6 f3514 3 1939 1048 = true := by decide +kernel
theorem part184 : scan (.fork 59 deck) 1 7 7 f184 2 139 103 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part3500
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
  · apply takeCell
    · decide +kernel
    · exact part3506
  · apply takeCell
    · decide +kernel
    · exact part3507
  · apply takeCell
    · decide +kernel
    · exact part3508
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

theorem part3516 : scan (.fork 59 deck) 1 7 6 f3516 3 249 1041 = true := by decide +kernel
theorem part66823 : scan (.fork 59 deck) 1 7 5 f66823 4 349 10420 = true := by decide +kernel
theorem part66824 : scan (.fork 59 deck) 1 7 5 f66824 4 1349 10421 = true := by decide +kernel
theorem part66829 : scan (.fork 59 deck) 1 7 5 f66829 4 6349 10426 = true := by decide +kernel
theorem part66830 : scan (.fork 59 deck) 1 7 5 f66830 4 7349 10427 = true := by decide +kernel
theorem part66831 : scan (.fork 59 deck) 1 7 5 f66831 4 8349 10428 = true := by decide +kernel
theorem part66832 : scan (.fork 59 deck) 1 7 5 f66832 4 9349 10429 = true := by decide +kernel
theorem part66834 : scan (.fork 59 deck) 1 7 5 f66834 4 11349 10431 = true := by decide +kernel
theorem part66838 : scan (.fork 59 deck) 1 7 5 f66838 4 15349 10435 = true := by decide +kernel
theorem part66839 : scan (.fork 59 deck) 1 7 5 f66839 4 16349 10436 = true := by decide +kernel
theorem part3517 : scan (.fork 59 deck) 1 7 6 f3517 3 349 1042 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part66823
  · apply takeCell
    · decide +kernel
    · exact part66824
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66829
  · apply takeCell
    · decide +kernel
    · exact part66830
  · apply takeCell
    · decide +kernel
    · exact part66831
  · apply takeCell
    · decide +kernel
    · exact part66832
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66834
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66838
  · apply takeCell
    · decide +kernel
    · exact part66839
  · decide +kernel
  · decide +kernel

theorem part66845 : scan (.fork 59 deck) 1 7 5 f66845 4 3449 10433 = true := by decide +kernel
theorem part66846 : scan (.fork 59 deck) 1 7 5 f66846 4 4449 10434 = true := by decide +kernel
theorem part66847 : scan (.fork 59 deck) 1 7 5 f66847 4 5449 10435 = true := by decide +kernel
theorem part66853 : scan (.fork 59 deck) 1 7 5 f66853 4 11449 10441 = true := by decide +kernel
theorem part66854 : scan (.fork 59 deck) 1 7 5 f66854 4 12449 10442 = true := by decide +kernel
theorem part3518 : scan (.fork 59 deck) 1 7 6 f3518 3 449 1043 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66845
  · apply takeCell
    · decide +kernel
    · exact part66846
  · apply takeCell
    · decide +kernel
    · exact part66847
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66853
  · apply takeCell
    · decide +kernel
    · exact part66854
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66861 : scan (.fork 59 deck) 1 7 5 f66861 4 549 10440 = true := by decide +kernel
theorem part66862 : scan (.fork 59 deck) 1 7 5 f66862 4 1549 10441 = true := by decide +kernel
theorem part66864 : scan (.fork 59 deck) 1 7 5 f66864 4 3549 10443 = true := by decide +kernel
theorem part66869 : scan (.fork 59 deck) 1 7 5 f66869 4 8549 10448 = true := by decide +kernel
theorem part66870 : scan (.fork 59 deck) 1 7 5 f66870 4 9549 10449 = true := by decide +kernel
theorem part66878 : scan (.fork 59 deck) 1 7 5 f66878 4 17549 10457 = true := by decide +kernel
theorem part3519 : scan (.fork 59 deck) 1 7 6 f3519 3 549 1044 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part66861
  · apply takeCell
    · decide +kernel
    · exact part66862
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66864
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66869
  · apply takeCell
    · decide +kernel
    · exact part66870
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66878
  · decide +kernel

theorem part66880 : scan (.fork 59 deck) 1 7 5 f66880 4 649 10450 = true := by decide +kernel
theorem part66881 : scan (.fork 59 deck) 1 7 5 f66881 4 1649 10451 = true := by decide +kernel
theorem part66882 : scan (.fork 59 deck) 1 7 5 f66882 4 2649 10452 = true := by decide +kernel
theorem part66884 : scan (.fork 59 deck) 1 7 5 f66884 4 4649 10454 = true := by decide +kernel
theorem part66885 : scan (.fork 59 deck) 1 7 5 f66885 4 5649 10455 = true := by decide +kernel
theorem part66886 : scan (.fork 59 deck) 1 7 5 f66886 4 6649 10456 = true := by decide +kernel
theorem part66887 : scan (.fork 59 deck) 1 7 5 f66887 4 7649 10457 = true := by decide +kernel
theorem part66888 : scan (.fork 59 deck) 1 7 5 f66888 4 8649 10458 = true := by decide +kernel
theorem part66889 : scan (.fork 59 deck) 1 7 5 f66889 4 9649 10459 = true := by decide +kernel
theorem part66897 : scan (.fork 59 deck) 1 7 5 f66897 4 17649 10467 = true := by decide +kernel
theorem part3520 : scan (.fork 59 deck) 1 7 6 f3520 3 649 1045 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part66880
  · apply takeCell
    · decide +kernel
    · exact part66881
  · apply takeCell
    · decide +kernel
    · exact part66882
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66884
  · apply takeCell
    · decide +kernel
    · exact part66885
  · apply takeCell
    · decide +kernel
    · exact part66886
  · apply takeCell
    · decide +kernel
    · exact part66887
  · apply takeCell
    · decide +kernel
    · exact part66888
  · apply takeCell
    · decide +kernel
    · exact part66889
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66897
  · decide +kernel

theorem part66900 : scan (.fork 59 deck) 1 7 5 f66900 4 1749 10461 = true := by decide +kernel
theorem part66901 : scan (.fork 59 deck) 1 7 5 f66901 4 2749 10462 = true := by decide +kernel
theorem part66902 : scan (.fork 59 deck) 1 7 5 f66902 4 3749 10463 = true := by decide +kernel
theorem part1271200 : scan (.fork 59 deck) 1 7 4 f1271200 5 56749 104665 = true := by decide +kernel
theorem part1271201 : scan (.fork 59 deck) 1 7 4 f1271201 5 66749 104666 = true := by decide +kernel
theorem part1271205 : scan (.fork 59 deck) 1 7 4 f1271205 5 106749 104670 = true := by decide +kernel
theorem part66905 : scan (.fork 59 deck) 1 7 5 f66905 4 6749 10466 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1271200
  · apply takeCell
    · decide +kernel
    · exact part1271201
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1271205
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66906 : scan (.fork 59 deck) 1 7 5 f66906 4 7749 10467 = true := by decide +kernel
theorem part66907 : scan (.fork 59 deck) 1 7 5 f66907 4 8749 10468 = true := by decide +kernel
theorem part66908 : scan (.fork 59 deck) 1 7 5 f66908 4 9749 10469 = true := by decide +kernel
theorem part66909 : scan (.fork 59 deck) 1 7 5 f66909 4 10749 10470 = true := by decide +kernel
theorem part66910 : scan (.fork 59 deck) 1 7 5 f66910 4 11749 10471 = true := by decide +kernel
theorem part3521 : scan (.fork 59 deck) 1 7 6 f3521 3 749 1046 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66900
  · apply takeCell
    · decide +kernel
    · exact part66901
  · apply takeCell
    · decide +kernel
    · exact part66902
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66905
  · apply takeCell
    · decide +kernel
    · exact part66906
  · apply takeCell
    · decide +kernel
    · exact part66907
  · apply takeCell
    · decide +kernel
    · exact part66908
  · apply takeCell
    · decide +kernel
    · exact part66909
  · apply takeCell
    · decide +kernel
    · exact part66910
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part66922 : scan (.fork 59 deck) 1 7 5 f66922 4 4849 10474 = true := by decide +kernel
theorem part66923 : scan (.fork 59 deck) 1 7 5 f66923 4 5849 10475 = true := by decide +kernel
theorem part66924 : scan (.fork 59 deck) 1 7 5 f66924 4 6849 10476 = true := by decide +kernel
theorem part66925 : scan (.fork 59 deck) 1 7 5 f66925 4 7849 10477 = true := by decide +kernel
theorem part66927 : scan (.fork 59 deck) 1 7 5 f66927 4 9849 10479 = true := by decide +kernel
theorem part66929 : scan (.fork 59 deck) 1 7 5 f66929 4 11849 10481 = true := by decide +kernel
theorem part3522 : scan (.fork 59 deck) 1 7 6 f3522 3 849 1047 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66922
  · apply takeCell
    · decide +kernel
    · exact part66923
  · apply takeCell
    · decide +kernel
    · exact part66924
  · apply takeCell
    · decide +kernel
    · exact part66925
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66927
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66929
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3523 : scan (.fork 59 deck) 1 7 6 f3523 3 949 1048 = true := by decide +kernel
theorem part66959 : scan (.fork 59 deck) 1 7 5 f66959 4 4049 10493 = true := by decide +kernel
theorem part66960 : scan (.fork 59 deck) 1 7 5 f66960 4 5049 10494 = true := by decide +kernel
theorem part66961 : scan (.fork 59 deck) 1 7 5 f66961 4 6049 10495 = true := by decide +kernel
theorem part66962 : scan (.fork 59 deck) 1 7 5 f66962 4 7049 10496 = true := by decide +kernel
theorem part66964 : scan (.fork 59 deck) 1 7 5 f66964 4 9049 10498 = true := by decide +kernel
theorem part66966 : scan (.fork 59 deck) 1 7 5 f66966 4 11049 10500 = true := by decide +kernel
theorem part66968 : scan (.fork 59 deck) 1 7 5 f66968 4 13049 10502 = true := by decide +kernel
theorem part66969 : scan (.fork 59 deck) 1 7 5 f66969 4 14049 10503 = true := by decide +kernel
theorem part66970 : scan (.fork 59 deck) 1 7 5 f66970 4 15049 10504 = true := by decide +kernel
theorem part66972 : scan (.fork 59 deck) 1 7 5 f66972 4 17049 10506 = true := by decide +kernel
theorem part66973 : scan (.fork 59 deck) 1 7 5 f66973 4 18049 10507 = true := by decide +kernel
theorem part66974 : scan (.fork 59 deck) 1 7 5 f66974 4 19049 10508 = true := by decide +kernel
theorem part3524 : scan (.fork 59 deck) 1 7 6 f3524 3 1049 1049 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66959
  · apply takeCell
    · decide +kernel
    · exact part66960
  · apply takeCell
    · decide +kernel
    · exact part66961
  · apply takeCell
    · decide +kernel
    · exact part66962
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66964
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66966
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66968
  · apply takeCell
    · decide +kernel
    · exact part66969
  · apply takeCell
    · decide +kernel
    · exact part66970
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66972
  · apply takeCell
    · decide +kernel
    · exact part66973
  · apply takeCell
    · decide +kernel
    · exact part66974

theorem part66979 : scan (.fork 59 deck) 1 7 5 f66979 4 5149 10504 = true := by decide +kernel
theorem part66980 : scan (.fork 59 deck) 1 7 5 f66980 4 6149 10505 = true := by decide +kernel
theorem part66981 : scan (.fork 59 deck) 1 7 5 f66981 4 7149 10506 = true := by decide +kernel
theorem part66982 : scan (.fork 59 deck) 1 7 5 f66982 4 8149 10507 = true := by decide +kernel
theorem part66983 : scan (.fork 59 deck) 1 7 5 f66983 4 9149 10508 = true := by decide +kernel
theorem part66984 : scan (.fork 59 deck) 1 7 5 f66984 4 10149 10509 = true := by decide +kernel
theorem part66985 : scan (.fork 59 deck) 1 7 5 f66985 4 11149 10510 = true := by decide +kernel
theorem part66986 : scan (.fork 59 deck) 1 7 5 f66986 4 12149 10511 = true := by decide +kernel
theorem part66987 : scan (.fork 59 deck) 1 7 5 f66987 4 13149 10512 = true := by decide +kernel
theorem part66988 : scan (.fork 59 deck) 1 7 5 f66988 4 14149 10513 = true := by decide +kernel
theorem part66989 : scan (.fork 59 deck) 1 7 5 f66989 4 15149 10514 = true := by decide +kernel
theorem part66990 : scan (.fork 59 deck) 1 7 5 f66990 4 16149 10515 = true := by decide +kernel
theorem part66991 : scan (.fork 59 deck) 1 7 5 f66991 4 17149 10516 = true := by decide +kernel
theorem part66992 : scan (.fork 59 deck) 1 7 5 f66992 4 18149 10517 = true := by decide +kernel
theorem part3525 : scan (.fork 59 deck) 1 7 6 f3525 3 1149 1050 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66979
  · apply takeCell
    · decide +kernel
    · exact part66980
  · apply takeCell
    · decide +kernel
    · exact part66981
  · apply takeCell
    · decide +kernel
    · exact part66982
  · apply takeCell
    · decide +kernel
    · exact part66983
  · apply takeCell
    · decide +kernel
    · exact part66984
  · apply takeCell
    · decide +kernel
    · exact part66985
  · apply takeCell
    · decide +kernel
    · exact part66986
  · apply takeCell
    · decide +kernel
    · exact part66987
  · apply takeCell
    · decide +kernel
    · exact part66988
  · apply takeCell
    · decide +kernel
    · exact part66989
  · apply takeCell
    · decide +kernel
    · exact part66990
  · apply takeCell
    · decide +kernel
    · exact part66991
  · apply takeCell
    · decide +kernel
    · exact part66992
  · decide +kernel

theorem part66994 : scan (.fork 59 deck) 1 7 5 f66994 4 1249 10510 = true := by decide +kernel
theorem part66996 : scan (.fork 59 deck) 1 7 5 f66996 4 3249 10512 = true := by decide +kernel
theorem part66997 : scan (.fork 59 deck) 1 7 5 f66997 4 4249 10513 = true := by decide +kernel
theorem part66998 : scan (.fork 59 deck) 1 7 5 f66998 4 5249 10514 = true := by decide +kernel
theorem part66999 : scan (.fork 59 deck) 1 7 5 f66999 4 6249 10515 = true := by decide +kernel
theorem part67001 : scan (.fork 59 deck) 1 7 5 f67001 4 8249 10517 = true := by decide +kernel
theorem part67002 : scan (.fork 59 deck) 1 7 5 f67002 4 9249 10518 = true := by decide +kernel
theorem part67003 : scan (.fork 59 deck) 1 7 5 f67003 4 10249 10519 = true := by decide +kernel
theorem part67004 : scan (.fork 59 deck) 1 7 5 f67004 4 11249 10520 = true := by decide +kernel
theorem part67005 : scan (.fork 59 deck) 1 7 5 f67005 4 12249 10521 = true := by decide +kernel
theorem part67006 : scan (.fork 59 deck) 1 7 5 f67006 4 13249 10522 = true := by decide +kernel
theorem part67007 : scan (.fork 59 deck) 1 7 5 f67007 4 14249 10523 = true := by decide +kernel
theorem part67008 : scan (.fork 59 deck) 1 7 5 f67008 4 15249 10524 = true := by decide +kernel
theorem part67009 : scan (.fork 59 deck) 1 7 5 f67009 4 16249 10525 = true := by decide +kernel
theorem part3526 : scan (.fork 59 deck) 1 7 6 f3526 3 1249 1051 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part66994
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part66996
  · apply takeCell
    · decide +kernel
    · exact part66997
  · apply takeCell
    · decide +kernel
    · exact part66998
  · apply takeCell
    · decide +kernel
    · exact part66999
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67001
  · apply takeCell
    · decide +kernel
    · exact part67002
  · apply takeCell
    · decide +kernel
    · exact part67003
  · apply takeCell
    · decide +kernel
    · exact part67004
  · apply takeCell
    · decide +kernel
    · exact part67005
  · apply takeCell
    · decide +kernel
    · exact part67006
  · apply takeCell
    · decide +kernel
    · exact part67007
  · apply takeCell
    · decide +kernel
    · exact part67008
  · apply takeCell
    · decide +kernel
    · exact part67009
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67013 : scan (.fork 59 deck) 1 7 5 f67013 4 1349 10520 = true := by decide +kernel
theorem part67014 : scan (.fork 59 deck) 1 7 5 f67014 4 2349 10521 = true := by decide +kernel
theorem part67015 : scan (.fork 59 deck) 1 7 5 f67015 4 3349 10522 = true := by decide +kernel
theorem part67016 : scan (.fork 59 deck) 1 7 5 f67016 4 4349 10523 = true := by decide +kernel
theorem part67019 : scan (.fork 59 deck) 1 7 5 f67019 4 7349 10526 = true := by decide +kernel
theorem part67020 : scan (.fork 59 deck) 1 7 5 f67020 4 8349 10527 = true := by decide +kernel
theorem part67021 : scan (.fork 59 deck) 1 7 5 f67021 4 9349 10528 = true := by decide +kernel
theorem part67022 : scan (.fork 59 deck) 1 7 5 f67022 4 10349 10529 = true := by decide +kernel
theorem part67023 : scan (.fork 59 deck) 1 7 5 f67023 4 11349 10530 = true := by decide +kernel
theorem part67024 : scan (.fork 59 deck) 1 7 5 f67024 4 12349 10531 = true := by decide +kernel
theorem part67027 : scan (.fork 59 deck) 1 7 5 f67027 4 15349 10534 = true := by decide +kernel
theorem part67029 : scan (.fork 59 deck) 1 7 5 f67029 4 17349 10536 = true := by decide +kernel
theorem part67030 : scan (.fork 59 deck) 1 7 5 f67030 4 18349 10537 = true := by decide +kernel
theorem part3527 : scan (.fork 59 deck) 1 7 6 f3527 3 1349 1052 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67013
  · apply takeCell
    · decide +kernel
    · exact part67014
  · apply takeCell
    · decide +kernel
    · exact part67015
  · apply takeCell
    · decide +kernel
    · exact part67016
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67019
  · apply takeCell
    · decide +kernel
    · exact part67020
  · apply takeCell
    · decide +kernel
    · exact part67021
  · apply takeCell
    · decide +kernel
    · exact part67022
  · apply takeCell
    · decide +kernel
    · exact part67023
  · apply takeCell
    · decide +kernel
    · exact part67024
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67027
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67029
  · apply takeCell
    · decide +kernel
    · exact part67030
  · decide +kernel

theorem part67035 : scan (.fork 59 deck) 1 7 5 f67035 4 4449 10533 = true := by decide +kernel
theorem part67036 : scan (.fork 59 deck) 1 7 5 f67036 4 5449 10534 = true := by decide +kernel
theorem part67038 : scan (.fork 59 deck) 1 7 5 f67038 4 7449 10536 = true := by decide +kernel
theorem part67039 : scan (.fork 59 deck) 1 7 5 f67039 4 8449 10537 = true := by decide +kernel
theorem part67040 : scan (.fork 59 deck) 1 7 5 f67040 4 9449 10538 = true := by decide +kernel
theorem part67041 : scan (.fork 59 deck) 1 7 5 f67041 4 10449 10539 = true := by decide +kernel
theorem part67042 : scan (.fork 59 deck) 1 7 5 f67042 4 11449 10540 = true := by decide +kernel
theorem part67044 : scan (.fork 59 deck) 1 7 5 f67044 4 13449 10542 = true := by decide +kernel
theorem part67045 : scan (.fork 59 deck) 1 7 5 f67045 4 14449 10543 = true := by decide +kernel
theorem part67046 : scan (.fork 59 deck) 1 7 5 f67046 4 15449 10544 = true := by decide +kernel
theorem part67047 : scan (.fork 59 deck) 1 7 5 f67047 4 16449 10545 = true := by decide +kernel
theorem part67048 : scan (.fork 59 deck) 1 7 5 f67048 4 17449 10546 = true := by decide +kernel
theorem part67050 : scan (.fork 59 deck) 1 7 5 f67050 4 19449 10548 = true := by decide +kernel
theorem part3528 : scan (.fork 59 deck) 1 7 6 f3528 3 1449 1053 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67035
  · apply takeCell
    · decide +kernel
    · exact part67036
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67038
  · apply takeCell
    · decide +kernel
    · exact part67039
  · apply takeCell
    · decide +kernel
    · exact part67040
  · apply takeCell
    · decide +kernel
    · exact part67041
  · apply takeCell
    · decide +kernel
    · exact part67042
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67044
  · apply takeCell
    · decide +kernel
    · exact part67045
  · apply takeCell
    · decide +kernel
    · exact part67046
  · apply takeCell
    · decide +kernel
    · exact part67047
  · apply takeCell
    · decide +kernel
    · exact part67048
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67050

theorem part67051 : scan (.fork 59 deck) 1 7 5 f67051 4 1549 10540 = true := by decide +kernel
theorem part67052 : scan (.fork 59 deck) 1 7 5 f67052 4 2549 10541 = true := by decide +kernel
theorem part67053 : scan (.fork 59 deck) 1 7 5 f67053 4 3549 10542 = true := by decide +kernel
theorem part67055 : scan (.fork 59 deck) 1 7 5 f67055 4 5549 10544 = true := by decide +kernel
theorem part67056 : scan (.fork 59 deck) 1 7 5 f67056 4 6549 10545 = true := by decide +kernel
theorem part67059 : scan (.fork 59 deck) 1 7 5 f67059 4 9549 10548 = true := by decide +kernel
theorem part1274140 : scan (.fork 59 deck) 1 7 4 f1274140 5 10549 105490 = true := by decide +kernel
theorem part1274141 : scan (.fork 59 deck) 1 7 4 f1274141 5 20549 105491 = true := by decide +kernel
theorem part1274142 : scan (.fork 59 deck) 1 7 4 f1274142 5 30549 105492 = true := by decide +kernel
theorem part1274149 : scan (.fork 59 deck) 1 7 4 f1274149 5 100549 105499 = true := by decide +kernel
theorem part1274150 : scan (.fork 59 deck) 1 7 4 f1274150 5 110549 105500 = true := by decide +kernel
theorem part1274151 : scan (.fork 59 deck) 1 7 4 f1274151 5 120549 105501 = true := by decide +kernel
theorem part67060 : scan (.fork 59 deck) 1 7 5 f67060 4 10549 10549 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part1274140
  · apply takeCell
    · decide +kernel
    · exact part1274141
  · apply takeCell
    · decide +kernel
    · exact part1274142
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1274149
  · apply takeCell
    · decide +kernel
    · exact part1274150
  · apply takeCell
    · decide +kernel
    · exact part1274151
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67061 : scan (.fork 59 deck) 1 7 5 f67061 4 11549 10550 = true := by decide +kernel
theorem part67062 : scan (.fork 59 deck) 1 7 5 f67062 4 12549 10551 = true := by decide +kernel
theorem part67063 : scan (.fork 59 deck) 1 7 5 f67063 4 13549 10552 = true := by decide +kernel
theorem part67064 : scan (.fork 59 deck) 1 7 5 f67064 4 14549 10553 = true := by decide +kernel
theorem part67065 : scan (.fork 59 deck) 1 7 5 f67065 4 15549 10554 = true := by decide +kernel
theorem part67066 : scan (.fork 59 deck) 1 7 5 f67066 4 16549 10555 = true := by decide +kernel
theorem part67067 : scan (.fork 59 deck) 1 7 5 f67067 4 17549 10556 = true := by decide +kernel
theorem part67068 : scan (.fork 59 deck) 1 7 5 f67068 4 18549 10557 = true := by decide +kernel
theorem part67069 : scan (.fork 59 deck) 1 7 5 f67069 4 19549 10558 = true := by decide +kernel
theorem part3529 : scan (.fork 59 deck) 1 7 6 f3529 3 1549 1054 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67051
  · apply takeCell
    · decide +kernel
    · exact part67052
  · apply takeCell
    · decide +kernel
    · exact part67053
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67055
  · apply takeCell
    · decide +kernel
    · exact part67056
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67059
  · apply takeCell
    · decide +kernel
    · exact part67060
  · apply takeCell
    · decide +kernel
    · exact part67061
  · apply takeCell
    · decide +kernel
    · exact part67062
  · apply takeCell
    · decide +kernel
    · exact part67063
  · apply takeCell
    · decide +kernel
    · exact part67064
  · apply takeCell
    · decide +kernel
    · exact part67065
  · apply takeCell
    · decide +kernel
    · exact part67066
  · apply takeCell
    · decide +kernel
    · exact part67067
  · apply takeCell
    · decide +kernel
    · exact part67068
  · apply takeCell
    · decide +kernel
    · exact part67069

theorem part67070 : scan (.fork 59 deck) 1 7 5 f67070 4 1649 10550 = true := by decide +kernel
theorem part67073 : scan (.fork 59 deck) 1 7 5 f67073 4 4649 10553 = true := by decide +kernel
theorem part67076 : scan (.fork 59 deck) 1 7 5 f67076 4 7649 10556 = true := by decide +kernel
theorem part67085 : scan (.fork 59 deck) 1 7 5 f67085 4 16649 10565 = true := by decide +kernel
theorem part3530 : scan (.fork 59 deck) 1 7 6 f3530 3 1649 1055 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67070
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67073
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67076
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67085
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67092 : scan (.fork 59 deck) 1 7 5 f67092 4 4749 10563 = true := by decide +kernel
theorem part67093 : scan (.fork 59 deck) 1 7 5 f67093 4 5749 10564 = true := by decide +kernel
theorem part67094 : scan (.fork 59 deck) 1 7 5 f67094 4 6749 10565 = true := by decide +kernel
theorem part67097 : scan (.fork 59 deck) 1 7 5 f67097 4 9749 10568 = true := by decide +kernel
theorem part67098 : scan (.fork 59 deck) 1 7 5 f67098 4 10749 10569 = true := by decide +kernel
theorem part3531 : scan (.fork 59 deck) 1 7 6 f3531 3 1749 1056 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67092
  · apply takeCell
    · decide +kernel
    · exact part67093
  · apply takeCell
    · decide +kernel
    · exact part67094
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67097
  · apply takeCell
    · decide +kernel
    · exact part67098
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67140 : scan (.fork 59 deck) 1 7 5 f67140 4 14949 10593 = true := by decide +kernel
theorem part67141 : scan (.fork 59 deck) 1 7 5 f67141 4 15949 10594 = true := by decide +kernel
theorem part67142 : scan (.fork 59 deck) 1 7 5 f67142 4 16949 10595 = true := by decide +kernel
theorem part67143 : scan (.fork 59 deck) 1 7 5 f67143 4 17949 10596 = true := by decide +kernel
theorem part3533 : scan (.fork 59 deck) 1 7 6 f3533 3 1949 1058 = true := by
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
    · exact part67140
  · apply takeCell
    · decide +kernel
    · exact part67141
  · apply takeCell
    · decide +kernel
    · exact part67142
  · apply takeCell
    · decide +kernel
    · exact part67143
  · decide +kernel
  · decide +kernel

theorem part185 : scan (.fork 59 deck) 1 7 7 f185 2 149 104 = true := by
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

theorem part67146 : scan (.fork 59 deck) 1 7 5 f67146 4 159 10500 = true := by decide +kernel
theorem part67147 : scan (.fork 59 deck) 1 7 5 f67147 4 1159 10501 = true := by decide +kernel
theorem part67148 : scan (.fork 59 deck) 1 7 5 f67148 4 2159 10502 = true := by decide +kernel
theorem part67149 : scan (.fork 59 deck) 1 7 5 f67149 4 3159 10503 = true := by decide +kernel
theorem part67150 : scan (.fork 59 deck) 1 7 5 f67150 4 4159 10504 = true := by decide +kernel
theorem part67151 : scan (.fork 59 deck) 1 7 5 f67151 4 5159 10505 = true := by decide +kernel
theorem part67154 : scan (.fork 59 deck) 1 7 5 f67154 4 8159 10508 = true := by decide +kernel
theorem part67155 : scan (.fork 59 deck) 1 7 5 f67155 4 9159 10509 = true := by decide +kernel
theorem part67156 : scan (.fork 59 deck) 1 7 5 f67156 4 10159 10510 = true := by decide +kernel
theorem part67158 : scan (.fork 59 deck) 1 7 5 f67158 4 12159 10512 = true := by decide +kernel
theorem part67163 : scan (.fork 59 deck) 1 7 5 f67163 4 17159 10517 = true := by decide +kernel
theorem part67164 : scan (.fork 59 deck) 1 7 5 f67164 4 18159 10518 = true := by decide +kernel
theorem part3534 : scan (.fork 59 deck) 1 7 6 f3534 3 159 1050 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67146
  · apply takeCell
    · decide +kernel
    · exact part67147
  · apply takeCell
    · decide +kernel
    · exact part67148
  · apply takeCell
    · decide +kernel
    · exact part67149
  · apply takeCell
    · decide +kernel
    · exact part67150
  · apply takeCell
    · decide +kernel
    · exact part67151
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67154
  · apply takeCell
    · decide +kernel
    · exact part67155
  · apply takeCell
    · decide +kernel
    · exact part67156
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67158
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67163
  · apply takeCell
    · decide +kernel
    · exact part67164

theorem part3535 : scan (.fork 59 deck) 1 7 6 f3535 3 259 1051 = true := by decide +kernel
theorem part67186 : scan (.fork 59 deck) 1 7 5 f67186 4 2359 10522 = true := by decide +kernel
theorem part67187 : scan (.fork 59 deck) 1 7 5 f67187 4 3359 10523 = true := by decide +kernel
theorem part67188 : scan (.fork 59 deck) 1 7 5 f67188 4 4359 10524 = true := by decide +kernel
theorem part67194 : scan (.fork 59 deck) 1 7 5 f67194 4 10359 10530 = true := by decide +kernel
theorem part67195 : scan (.fork 59 deck) 1 7 5 f67195 4 11359 10531 = true := by decide +kernel
theorem part67196 : scan (.fork 59 deck) 1 7 5 f67196 4 12359 10532 = true := by decide +kernel
theorem part67197 : scan (.fork 59 deck) 1 7 5 f67197 4 13359 10533 = true := by decide +kernel
theorem part67198 : scan (.fork 59 deck) 1 7 5 f67198 4 14359 10534 = true := by decide +kernel
theorem part3536 : scan (.fork 59 deck) 1 7 6 f3536 3 359 1052 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67186
  · apply takeCell
    · decide +kernel
    · exact part67187
  · apply takeCell
    · decide +kernel
    · exact part67188
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67194
  · apply takeCell
    · decide +kernel
    · exact part67195
  · apply takeCell
    · decide +kernel
    · exact part67196
  · apply takeCell
    · decide +kernel
    · exact part67197
  · apply takeCell
    · decide +kernel
    · exact part67198
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67206 : scan (.fork 59 deck) 1 7 5 f67206 4 3459 10533 = true := by decide +kernel
theorem part67207 : scan (.fork 59 deck) 1 7 5 f67207 4 4459 10534 = true := by decide +kernel
theorem part67208 : scan (.fork 59 deck) 1 7 5 f67208 4 5459 10535 = true := by decide +kernel
theorem part67210 : scan (.fork 59 deck) 1 7 5 f67210 4 7459 10537 = true := by decide +kernel
theorem part67211 : scan (.fork 59 deck) 1 7 5 f67211 4 8459 10538 = true := by decide +kernel
theorem part67215 : scan (.fork 59 deck) 1 7 5 f67215 4 12459 10542 = true := by decide +kernel
theorem part67216 : scan (.fork 59 deck) 1 7 5 f67216 4 13459 10543 = true := by decide +kernel
theorem part67219 : scan (.fork 59 deck) 1 7 5 f67219 4 16459 10546 = true := by decide +kernel
theorem part67220 : scan (.fork 59 deck) 1 7 5 f67220 4 17459 10547 = true := by decide +kernel
theorem part3537 : scan (.fork 59 deck) 1 7 6 f3537 3 459 1053 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67206
  · apply takeCell
    · decide +kernel
    · exact part67207
  · apply takeCell
    · decide +kernel
    · exact part67208
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67210
  · apply takeCell
    · decide +kernel
    · exact part67211
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67215
  · apply takeCell
    · decide +kernel
    · exact part67216
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67219
  · apply takeCell
    · decide +kernel
    · exact part67220
  · decide +kernel

theorem part3538 : scan (.fork 59 deck) 1 7 6 f3538 3 559 1054 = true := by decide +kernel
theorem part3539 : scan (.fork 59 deck) 1 7 6 f3539 3 659 1055 = true := by decide +kernel
theorem part67260 : scan (.fork 59 deck) 1 7 5 f67260 4 759 10560 = true := by decide +kernel
theorem part67261 : scan (.fork 59 deck) 1 7 5 f67261 4 1759 10561 = true := by decide +kernel
theorem part67264 : scan (.fork 59 deck) 1 7 5 f67264 4 4759 10564 = true := by decide +kernel
theorem part67266 : scan (.fork 59 deck) 1 7 5 f67266 4 6759 10566 = true := by decide +kernel
theorem part67268 : scan (.fork 59 deck) 1 7 5 f67268 4 8759 10568 = true := by decide +kernel
theorem part3540 : scan (.fork 59 deck) 1 7 6 f3540 3 759 1056 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67260
  · apply takeCell
    · decide +kernel
    · exact part67261
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67264
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67266
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67268
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67279 : scan (.fork 59 deck) 1 7 5 f67279 4 859 10570 = true := by decide +kernel
theorem part67282 : scan (.fork 59 deck) 1 7 5 f67282 4 3859 10573 = true := by decide +kernel
theorem part67283 : scan (.fork 59 deck) 1 7 5 f67283 4 4859 10574 = true := by decide +kernel
theorem part67284 : scan (.fork 59 deck) 1 7 5 f67284 4 5859 10575 = true := by decide +kernel
theorem part67285 : scan (.fork 59 deck) 1 7 5 f67285 4 6859 10576 = true := by decide +kernel
theorem part67288 : scan (.fork 59 deck) 1 7 5 f67288 4 9859 10579 = true := by decide +kernel
theorem part67290 : scan (.fork 59 deck) 1 7 5 f67290 4 11859 10581 = true := by decide +kernel
theorem part67291 : scan (.fork 59 deck) 1 7 5 f67291 4 12859 10582 = true := by decide +kernel
theorem part67293 : scan (.fork 59 deck) 1 7 5 f67293 4 14859 10584 = true := by decide +kernel
theorem part67294 : scan (.fork 59 deck) 1 7 5 f67294 4 15859 10585 = true := by decide +kernel
theorem part3541 : scan (.fork 59 deck) 1 7 6 f3541 3 859 1057 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67279
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67282
  · apply takeCell
    · decide +kernel
    · exact part67283
  · apply takeCell
    · decide +kernel
    · exact part67284
  · apply takeCell
    · decide +kernel
    · exact part67285
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67288
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67290
  · apply takeCell
    · decide +kernel
    · exact part67291
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67293
  · apply takeCell
    · decide +kernel
    · exact part67294
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67299 : scan (.fork 59 deck) 1 7 5 f67299 4 1959 10581 = true := by decide +kernel
theorem part67300 : scan (.fork 59 deck) 1 7 5 f67300 4 2959 10582 = true := by decide +kernel
theorem part67303 : scan (.fork 59 deck) 1 7 5 f67303 4 5959 10585 = true := by decide +kernel
theorem part67305 : scan (.fork 59 deck) 1 7 5 f67305 4 7959 10587 = true := by decide +kernel
theorem part67307 : scan (.fork 59 deck) 1 7 5 f67307 4 9959 10589 = true := by decide +kernel
theorem part67308 : scan (.fork 59 deck) 1 7 5 f67308 4 10959 10590 = true := by decide +kernel
theorem part67309 : scan (.fork 59 deck) 1 7 5 f67309 4 11959 10591 = true := by decide +kernel
theorem part67315 : scan (.fork 59 deck) 1 7 5 f67315 4 17959 10597 = true := by decide +kernel
theorem part3542 : scan (.fork 59 deck) 1 7 6 f3542 3 959 1058 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67299
  · apply takeCell
    · decide +kernel
    · exact part67300
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67303
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67305
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67307
  · apply takeCell
    · decide +kernel
    · exact part67308
  · apply takeCell
    · decide +kernel
    · exact part67309
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67315
  · decide +kernel

theorem part67320 : scan (.fork 59 deck) 1 7 5 f67320 4 4059 10593 = true := by decide +kernel
theorem part67321 : scan (.fork 59 deck) 1 7 5 f67321 4 5059 10594 = true := by decide +kernel
theorem part67322 : scan (.fork 59 deck) 1 7 5 f67322 4 6059 10595 = true := by decide +kernel
theorem part67323 : scan (.fork 59 deck) 1 7 5 f67323 4 7059 10596 = true := by decide +kernel
theorem part67324 : scan (.fork 59 deck) 1 7 5 f67324 4 8059 10597 = true := by decide +kernel
theorem part67325 : scan (.fork 59 deck) 1 7 5 f67325 4 9059 10598 = true := by decide +kernel
theorem part67326 : scan (.fork 59 deck) 1 7 5 f67326 4 10059 10599 = true := by decide +kernel
theorem part67327 : scan (.fork 59 deck) 1 7 5 f67327 4 11059 10600 = true := by decide +kernel
theorem part67328 : scan (.fork 59 deck) 1 7 5 f67328 4 12059 10601 = true := by decide +kernel
theorem part67329 : scan (.fork 59 deck) 1 7 5 f67329 4 13059 10602 = true := by decide +kernel
theorem part67331 : scan (.fork 59 deck) 1 7 5 f67331 4 15059 10604 = true := by decide +kernel
theorem part67334 : scan (.fork 59 deck) 1 7 5 f67334 4 18059 10607 = true := by decide +kernel
theorem part3543 : scan (.fork 59 deck) 1 7 6 f3543 3 1059 1059 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67320
  · apply takeCell
    · decide +kernel
    · exact part67321
  · apply takeCell
    · decide +kernel
    · exact part67322
  · apply takeCell
    · decide +kernel
    · exact part67323
  · apply takeCell
    · decide +kernel
    · exact part67324
  · apply takeCell
    · decide +kernel
    · exact part67325
  · apply takeCell
    · decide +kernel
    · exact part67326
  · apply takeCell
    · decide +kernel
    · exact part67327
  · apply takeCell
    · decide +kernel
    · exact part67328
  · apply takeCell
    · decide +kernel
    · exact part67329
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67331
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67334
  · decide +kernel

theorem part67336 : scan (.fork 59 deck) 1 7 5 f67336 4 1159 10600 = true := by decide +kernel
theorem part67338 : scan (.fork 59 deck) 1 7 5 f67338 4 3159 10602 = true := by decide +kernel
theorem part67339 : scan (.fork 59 deck) 1 7 5 f67339 4 4159 10603 = true := by decide +kernel
theorem part67340 : scan (.fork 59 deck) 1 7 5 f67340 4 5159 10604 = true := by decide +kernel
theorem part67341 : scan (.fork 59 deck) 1 7 5 f67341 4 6159 10605 = true := by decide +kernel
theorem part67342 : scan (.fork 59 deck) 1 7 5 f67342 4 7159 10606 = true := by decide +kernel
theorem part67343 : scan (.fork 59 deck) 1 7 5 f67343 4 8159 10607 = true := by decide +kernel
theorem part67344 : scan (.fork 59 deck) 1 7 5 f67344 4 9159 10608 = true := by decide +kernel
theorem part67345 : scan (.fork 59 deck) 1 7 5 f67345 4 10159 10609 = true := by decide +kernel
theorem part67348 : scan (.fork 59 deck) 1 7 5 f67348 4 13159 10612 = true := by decide +kernel
theorem part67349 : scan (.fork 59 deck) 1 7 5 f67349 4 14159 10613 = true := by decide +kernel
theorem part67350 : scan (.fork 59 deck) 1 7 5 f67350 4 15159 10614 = true := by decide +kernel
theorem part3544 : scan (.fork 59 deck) 1 7 6 f3544 3 1159 1060 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67336
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67338
  · apply takeCell
    · decide +kernel
    · exact part67339
  · apply takeCell
    · decide +kernel
    · exact part67340
  · apply takeCell
    · decide +kernel
    · exact part67341
  · apply takeCell
    · decide +kernel
    · exact part67342
  · apply takeCell
    · decide +kernel
    · exact part67343
  · apply takeCell
    · decide +kernel
    · exact part67344
  · apply takeCell
    · decide +kernel
    · exact part67345
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67348
  · apply takeCell
    · decide +kernel
    · exact part67349
  · apply takeCell
    · decide +kernel
    · exact part67350
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3545 : scan (.fork 59 deck) 1 7 6 f3545 3 1259 1061 = true := by decide +kernel
theorem part67382 : scan (.fork 59 deck) 1 7 5 f67382 4 9359 10628 = true := by decide +kernel
theorem part67385 : scan (.fork 59 deck) 1 7 5 f67385 4 12359 10631 = true := by decide +kernel
theorem part67386 : scan (.fork 59 deck) 1 7 5 f67386 4 13359 10632 = true := by decide +kernel
theorem part67387 : scan (.fork 59 deck) 1 7 5 f67387 4 14359 10633 = true := by decide +kernel
theorem part67389 : scan (.fork 59 deck) 1 7 5 f67389 4 16359 10635 = true := by decide +kernel
theorem part3546 : scan (.fork 59 deck) 1 7 6 f3546 3 1359 1062 = true := by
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
    · exact part67382
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67385
  · apply takeCell
    · decide +kernel
    · exact part67386
  · apply takeCell
    · decide +kernel
    · exact part67387
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67389
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67400 : scan (.fork 59 deck) 1 7 5 f67400 4 8459 10637 = true := by decide +kernel
theorem part67404 : scan (.fork 59 deck) 1 7 5 f67404 4 12459 10641 = true := by decide +kernel
theorem part67406 : scan (.fork 59 deck) 1 7 5 f67406 4 14459 10643 = true := by decide +kernel
theorem part67407 : scan (.fork 59 deck) 1 7 5 f67407 4 15459 10644 = true := by decide +kernel
theorem part67408 : scan (.fork 59 deck) 1 7 5 f67408 4 16459 10645 = true := by decide +kernel
theorem part3547 : scan (.fork 59 deck) 1 7 6 f3547 3 1459 1063 = true := by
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
    · exact part67400
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67404
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67406
  · apply takeCell
    · decide +kernel
    · exact part67407
  · apply takeCell
    · decide +kernel
    · exact part67408
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67420 : scan (.fork 59 deck) 1 7 5 f67420 4 9559 10648 = true := by decide +kernel
theorem part67421 : scan (.fork 59 deck) 1 7 5 f67421 4 10559 10649 = true := by decide +kernel
theorem part67422 : scan (.fork 59 deck) 1 7 5 f67422 4 11559 10650 = true := by decide +kernel
theorem part67423 : scan (.fork 59 deck) 1 7 5 f67423 4 12559 10651 = true := by decide +kernel
theorem part67425 : scan (.fork 59 deck) 1 7 5 f67425 4 14559 10653 = true := by decide +kernel
theorem part67427 : scan (.fork 59 deck) 1 7 5 f67427 4 16559 10655 = true := by decide +kernel
theorem part67428 : scan (.fork 59 deck) 1 7 5 f67428 4 17559 10656 = true := by decide +kernel
theorem part67429 : scan (.fork 59 deck) 1 7 5 f67429 4 18559 10657 = true := by decide +kernel
theorem part3548 : scan (.fork 59 deck) 1 7 6 f3548 3 1559 1064 = true := by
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
    · exact part67420
  · apply takeCell
    · decide +kernel
    · exact part67421
  · apply takeCell
    · decide +kernel
    · exact part67422
  · apply takeCell
    · decide +kernel
    · exact part67423
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67425
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67427
  · apply takeCell
    · decide +kernel
    · exact part67428
  · apply takeCell
    · decide +kernel
    · exact part67429
  · decide +kernel

theorem part67440 : scan (.fork 59 deck) 1 7 5 f67440 4 10659 10659 = true := by decide +kernel
theorem part67442 : scan (.fork 59 deck) 1 7 5 f67442 4 12659 10661 = true := by decide +kernel
theorem part67443 : scan (.fork 59 deck) 1 7 5 f67443 4 13659 10662 = true := by decide +kernel
theorem part67444 : scan (.fork 59 deck) 1 7 5 f67444 4 14659 10663 = true := by decide +kernel
theorem part67445 : scan (.fork 59 deck) 1 7 5 f67445 4 15659 10664 = true := by decide +kernel
theorem part3549 : scan (.fork 59 deck) 1 7 6 f3549 3 1659 1065 = true := by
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
    · exact part67440
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67442
  · apply takeCell
    · decide +kernel
    · exact part67443
  · apply takeCell
    · decide +kernel
    · exact part67444
  · apply takeCell
    · decide +kernel
    · exact part67445
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67450 : scan (.fork 59 deck) 1 7 5 f67450 4 1759 10660 = true := by decide +kernel
theorem part67458 : scan (.fork 59 deck) 1 7 5 f67458 4 9759 10668 = true := by decide +kernel
theorem part67461 : scan (.fork 59 deck) 1 7 5 f67461 4 12759 10671 = true := by decide +kernel
theorem part67466 : scan (.fork 59 deck) 1 7 5 f67466 4 17759 10676 = true := by decide +kernel
theorem part67468 : scan (.fork 59 deck) 1 7 5 f67468 4 19759 10678 = true := by decide +kernel
theorem part3550 : scan (.fork 59 deck) 1 7 6 f3550 3 1759 1066 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67450
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67458
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67461
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67466
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67468

theorem part186 : scan (.fork 59 deck) 1 7 7 f186 2 159 105 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3534
  · apply takeCell
    · decide +kernel
    · exact part3535
  · apply takeCell
    · decide +kernel
    · exact part3536
  · apply takeCell
    · decide +kernel
    · exact part3537
  · apply takeCell
    · decide +kernel
    · exact part3538
  · apply takeCell
    · decide +kernel
    · exact part3539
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
  · apply takeCell
    · decide +kernel
    · exact part3545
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

theorem part3555 : scan (.fork 59 deck) 1 7 6 f3555 3 369 1062 = true := by decide +kernel
theorem part3556 : scan (.fork 59 deck) 1 7 6 f3556 3 469 1063 = true := by decide +kernel
theorem part3557 : scan (.fork 59 deck) 1 7 6 f3557 3 569 1064 = true := by decide +kernel
theorem part67602 : scan (.fork 59 deck) 1 7 5 f67602 4 669 10650 = true := by decide +kernel
theorem part67607 : scan (.fork 59 deck) 1 7 5 f67607 4 5669 10655 = true := by decide +kernel
theorem part67610 : scan (.fork 59 deck) 1 7 5 f67610 4 8669 10658 = true := by decide +kernel
theorem part67615 : scan (.fork 59 deck) 1 7 5 f67615 4 13669 10663 = true := by decide +kernel
theorem part67616 : scan (.fork 59 deck) 1 7 5 f67616 4 14669 10664 = true := by decide +kernel
theorem part67618 : scan (.fork 59 deck) 1 7 5 f67618 4 16669 10666 = true := by decide +kernel
theorem part67619 : scan (.fork 59 deck) 1 7 5 f67619 4 17669 10667 = true := by decide +kernel
theorem part3558 : scan (.fork 59 deck) 1 7 6 f3558 3 669 1065 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part67602
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67607
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67610
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67615
  · apply takeCell
    · decide +kernel
    · exact part67616
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67618
  · apply takeCell
    · decide +kernel
    · exact part67619
  · decide +kernel

theorem part67624 : scan (.fork 59 deck) 1 7 5 f67624 4 3769 10663 = true := by decide +kernel
theorem part67625 : scan (.fork 59 deck) 1 7 5 f67625 4 4769 10664 = true := by decide +kernel
theorem part67626 : scan (.fork 59 deck) 1 7 5 f67626 4 5769 10665 = true := by decide +kernel
theorem part67627 : scan (.fork 59 deck) 1 7 5 f67627 4 6769 10666 = true := by decide +kernel
theorem part67633 : scan (.fork 59 deck) 1 7 5 f67633 4 12769 10672 = true := by decide +kernel
theorem part3559 : scan (.fork 59 deck) 1 7 6 f3559 3 769 1066 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67624
  · apply takeCell
    · decide +kernel
    · exact part67625
  · apply takeCell
    · decide +kernel
    · exact part67626
  · apply takeCell
    · decide +kernel
    · exact part67627
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67633
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3560 : scan (.fork 59 deck) 1 7 6 f3560 3 869 1067 = true := by decide +kernel
theorem part67660 : scan (.fork 59 deck) 1 7 5 f67660 4 1969 10681 = true := by decide +kernel
theorem part67661 : scan (.fork 59 deck) 1 7 5 f67661 4 2969 10682 = true := by decide +kernel
theorem part67662 : scan (.fork 59 deck) 1 7 5 f67662 4 3969 10683 = true := by decide +kernel
theorem part67663 : scan (.fork 59 deck) 1 7 5 f67663 4 4969 10684 = true := by decide +kernel
theorem part67667 : scan (.fork 59 deck) 1 7 5 f67667 4 8969 10688 = true := by decide +kernel
theorem part67669 : scan (.fork 59 deck) 1 7 5 f67669 4 10969 10690 = true := by decide +kernel
theorem part3561 : scan (.fork 59 deck) 1 7 6 f3561 3 969 1068 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67660
  · apply takeCell
    · decide +kernel
    · exact part67661
  · apply takeCell
    · decide +kernel
    · exact part67662
  · apply takeCell
    · decide +kernel
    · exact part67663
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67667
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67669
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3562 : scan (.fork 59 deck) 1 7 6 f3562 3 1069 1069 = true := by decide +kernel
theorem part3563 : scan (.fork 59 deck) 1 7 6 f3563 3 1169 1070 = true := by decide +kernel
theorem part3564 : scan (.fork 59 deck) 1 7 6 f3564 3 1269 1071 = true := by decide +kernel
theorem part67741 : scan (.fork 59 deck) 1 7 5 f67741 4 7369 10726 = true := by decide +kernel
theorem part67742 : scan (.fork 59 deck) 1 7 5 f67742 4 8369 10727 = true := by decide +kernel
theorem part67744 : scan (.fork 59 deck) 1 7 5 f67744 4 10369 10729 = true := by decide +kernel
theorem part67745 : scan (.fork 59 deck) 1 7 5 f67745 4 11369 10730 = true := by decide +kernel
theorem part67746 : scan (.fork 59 deck) 1 7 5 f67746 4 12369 10731 = true := by decide +kernel
theorem part67747 : scan (.fork 59 deck) 1 7 5 f67747 4 13369 10732 = true := by decide +kernel
theorem part67749 : scan (.fork 59 deck) 1 7 5 f67749 4 15369 10734 = true := by decide +kernel
theorem part3565 : scan (.fork 59 deck) 1 7 6 f3565 3 1369 1072 = true := by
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
    · exact part67741
  · apply takeCell
    · decide +kernel
    · exact part67742
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67744
  · apply takeCell
    · decide +kernel
    · exact part67745
  · apply takeCell
    · decide +kernel
    · exact part67746
  · apply takeCell
    · decide +kernel
    · exact part67747
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67749
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67759 : scan (.fork 59 deck) 1 7 5 f67759 4 6469 10735 = true := by decide +kernel
theorem part67760 : scan (.fork 59 deck) 1 7 5 f67760 4 7469 10736 = true := by decide +kernel
theorem part67761 : scan (.fork 59 deck) 1 7 5 f67761 4 8469 10737 = true := by decide +kernel
theorem part67762 : scan (.fork 59 deck) 1 7 5 f67762 4 9469 10738 = true := by decide +kernel
theorem part67764 : scan (.fork 59 deck) 1 7 5 f67764 4 11469 10740 = true := by decide +kernel
theorem part67765 : scan (.fork 59 deck) 1 7 5 f67765 4 12469 10741 = true := by decide +kernel
theorem part67766 : scan (.fork 59 deck) 1 7 5 f67766 4 13469 10742 = true := by decide +kernel
theorem part67767 : scan (.fork 59 deck) 1 7 5 f67767 4 14469 10743 = true := by decide +kernel
theorem part67768 : scan (.fork 59 deck) 1 7 5 f67768 4 15469 10744 = true := by decide +kernel
theorem part67769 : scan (.fork 59 deck) 1 7 5 f67769 4 16469 10745 = true := by decide +kernel
theorem part67770 : scan (.fork 59 deck) 1 7 5 f67770 4 17469 10746 = true := by decide +kernel
theorem part67771 : scan (.fork 59 deck) 1 7 5 f67771 4 18469 10747 = true := by decide +kernel
theorem part3566 : scan (.fork 59 deck) 1 7 6 f3566 3 1469 1073 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67759
  · apply takeCell
    · decide +kernel
    · exact part67760
  · apply takeCell
    · decide +kernel
    · exact part67761
  · apply takeCell
    · decide +kernel
    · exact part67762
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67764
  · apply takeCell
    · decide +kernel
    · exact part67765
  · apply takeCell
    · decide +kernel
    · exact part67766
  · apply takeCell
    · decide +kernel
    · exact part67767
  · apply takeCell
    · decide +kernel
    · exact part67768
  · apply takeCell
    · decide +kernel
    · exact part67769
  · apply takeCell
    · decide +kernel
    · exact part67770
  · apply takeCell
    · decide +kernel
    · exact part67771
  · decide +kernel

theorem part67774 : scan (.fork 59 deck) 1 7 5 f67774 4 2569 10741 = true := by decide +kernel
theorem part67776 : scan (.fork 59 deck) 1 7 5 f67776 4 4569 10743 = true := by decide +kernel
theorem part67777 : scan (.fork 59 deck) 1 7 5 f67777 4 5569 10744 = true := by decide +kernel
theorem part67778 : scan (.fork 59 deck) 1 7 5 f67778 4 6569 10745 = true := by decide +kernel
theorem part67781 : scan (.fork 59 deck) 1 7 5 f67781 4 9569 10748 = true := by decide +kernel
theorem part67784 : scan (.fork 59 deck) 1 7 5 f67784 4 12569 10751 = true := by decide +kernel
theorem part67785 : scan (.fork 59 deck) 1 7 5 f67785 4 13569 10752 = true := by decide +kernel
theorem part67786 : scan (.fork 59 deck) 1 7 5 f67786 4 14569 10753 = true := by decide +kernel
theorem part67787 : scan (.fork 59 deck) 1 7 5 f67787 4 15569 10754 = true := by decide +kernel
theorem part3567 : scan (.fork 59 deck) 1 7 6 f3567 3 1569 1074 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67774
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67776
  · apply takeCell
    · decide +kernel
    · exact part67777
  · apply takeCell
    · decide +kernel
    · exact part67778
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67781
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67784
  · apply takeCell
    · decide +kernel
    · exact part67785
  · apply takeCell
    · decide +kernel
    · exact part67786
  · apply takeCell
    · decide +kernel
    · exact part67787
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part3568 : scan (.fork 59 deck) 1 7 6 f3568 3 1669 1075 = true := by decide +kernel
theorem part3569 : scan (.fork 59 deck) 1 7 6 f3569 3 1769 1076 = true := by decide +kernel
theorem part3571 : scan (.fork 59 deck) 1 7 6 f3571 3 1969 1078 = true := by decide +kernel
theorem part187 : scan (.fork 59 deck) 1 7 7 f187 2 169 106 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part3555
  · apply takeCell
    · decide +kernel
    · exact part3556
  · apply takeCell
    · decide +kernel
    · exact part3557
  · apply takeCell
    · decide +kernel
    · exact part3558
  · apply takeCell
    · decide +kernel
    · exact part3559
  · apply takeCell
    · decide +kernel
    · exact part3560
  · apply takeCell
    · decide +kernel
    · exact part3561
  · apply takeCell
    · decide +kernel
    · exact part3562
  · apply takeCell
    · decide +kernel
    · exact part3563
  · apply takeCell
    · decide +kernel
    · exact part3564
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
  · apply takeCell
    · decide +kernel
    · exact part3571

theorem part3572 : scan (.fork 59 deck) 1 7 6 f3572 3 179 1070 = true := by decide +kernel
theorem part3573 : scan (.fork 59 deck) 1 7 6 f3573 3 279 1071 = true := by decide +kernel
theorem part67911 : scan (.fork 59 deck) 1 7 5 f67911 4 5379 10725 = true := by decide +kernel
theorem part67912 : scan (.fork 59 deck) 1 7 5 f67912 4 6379 10726 = true := by decide +kernel
theorem part67916 : scan (.fork 59 deck) 1 7 5 f67916 4 10379 10730 = true := by decide +kernel
theorem part67919 : scan (.fork 59 deck) 1 7 5 f67919 4 13379 10733 = true := by decide +kernel
theorem part67920 : scan (.fork 59 deck) 1 7 5 f67920 4 14379 10734 = true := by decide +kernel
theorem part3574 : scan (.fork 59 deck) 1 7 6 f3574 3 379 1072 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67911
  · apply takeCell
    · decide +kernel
    · exact part67912
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67916
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67919
  · apply takeCell
    · decide +kernel
    · exact part67920
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part67926 : scan (.fork 59 deck) 1 7 5 f67926 4 1479 10731 = true := by decide +kernel
theorem part67931 : scan (.fork 59 deck) 1 7 5 f67931 4 6479 10736 = true := by decide +kernel
theorem part67933 : scan (.fork 59 deck) 1 7 5 f67933 4 8479 10738 = true := by decide +kernel
theorem part67934 : scan (.fork 59 deck) 1 7 5 f67934 4 9479 10739 = true := by decide +kernel
theorem part67935 : scan (.fork 59 deck) 1 7 5 f67935 4 10479 10740 = true := by decide +kernel
theorem part67941 : scan (.fork 59 deck) 1 7 5 f67941 4 16479 10746 = true := by decide +kernel
theorem part67942 : scan (.fork 59 deck) 1 7 5 f67942 4 17479 10747 = true := by decide +kernel
theorem part67943 : scan (.fork 59 deck) 1 7 5 f67943 4 18479 10748 = true := by decide +kernel
theorem part3575 : scan (.fork 59 deck) 1 7 6 f3575 3 479 1073 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67926
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67931
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67933
  · apply takeCell
    · decide +kernel
    · exact part67934
  · apply takeCell
    · decide +kernel
    · exact part67935
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67941
  · apply takeCell
    · decide +kernel
    · exact part67942
  · apply takeCell
    · decide +kernel
    · exact part67943

theorem part67949 : scan (.fork 59 deck) 1 7 5 f67949 4 5579 10745 = true := by decide +kernel
theorem part67951 : scan (.fork 59 deck) 1 7 5 f67951 4 7579 10747 = true := by decide +kernel
theorem part67952 : scan (.fork 59 deck) 1 7 5 f67952 4 8579 10748 = true := by decide +kernel
theorem part67958 : scan (.fork 59 deck) 1 7 5 f67958 4 14579 10754 = true := by decide +kernel
theorem part67959 : scan (.fork 59 deck) 1 7 5 f67959 4 15579 10755 = true := by decide +kernel
theorem part67960 : scan (.fork 59 deck) 1 7 5 f67960 4 16579 10756 = true := by decide +kernel
theorem part3576 : scan (.fork 59 deck) 1 7 6 f3576 3 579 1074 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67949
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67951
  · apply takeCell
    · decide +kernel
    · exact part67952
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67958
  · apply takeCell
    · decide +kernel
    · exact part67959
  · apply takeCell
    · decide +kernel
    · exact part67960
  · decide +kernel
  · decide +kernel

theorem part1291398 : scan (.fork 59 deck) 1 7 4 f1291398 5 65679 107556 = true := by decide +kernel
theorem part1291400 : scan (.fork 59 deck) 1 7 4 f1291400 5 85679 107558 = true := by decide +kernel
theorem part1291401 : scan (.fork 59 deck) 1 7 4 f1291401 5 95679 107559 = true := by decide +kernel
theorem part1291408 : scan (.fork 59 deck) 1 7 4 f1291408 5 165679 107566 = true := by decide +kernel
theorem part1291409 : scan (.fork 59 deck) 1 7 4 f1291409 5 175679 107567 = true := by decide +kernel
theorem part1291410 : scan (.fork 59 deck) 1 7 4 f1291410 5 185679 107568 = true := by decide +kernel
theorem part67968 : scan (.fork 59 deck) 1 7 5 f67968 4 5679 10755 = true := by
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
    · exact part1291398
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1291400
  · apply takeCell
    · decide +kernel
    · exact part1291401
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part1291408
  · apply takeCell
    · decide +kernel
    · exact part1291409
  · apply takeCell
    · decide +kernel
    · exact part1291410

theorem part67969 : scan (.fork 59 deck) 1 7 5 f67969 4 6679 10756 = true := by decide +kernel
theorem part67970 : scan (.fork 59 deck) 1 7 5 f67970 4 7679 10757 = true := by decide +kernel
theorem part67972 : scan (.fork 59 deck) 1 7 5 f67972 4 9679 10759 = true := by decide +kernel
theorem part67976 : scan (.fork 59 deck) 1 7 5 f67976 4 13679 10763 = true := by decide +kernel
theorem part67977 : scan (.fork 59 deck) 1 7 5 f67977 4 14679 10764 = true := by decide +kernel
theorem part67978 : scan (.fork 59 deck) 1 7 5 f67978 4 15679 10765 = true := by decide +kernel
theorem part67980 : scan (.fork 59 deck) 1 7 5 f67980 4 17679 10767 = true := by decide +kernel
theorem part67981 : scan (.fork 59 deck) 1 7 5 f67981 4 18679 10768 = true := by decide +kernel
theorem part3577 : scan (.fork 59 deck) 1 7 6 f3577 3 679 1075 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67968
  · apply takeCell
    · decide +kernel
    · exact part67969
  · apply takeCell
    · decide +kernel
    · exact part67970
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67972
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67976
  · apply takeCell
    · decide +kernel
    · exact part67977
  · apply takeCell
    · decide +kernel
    · exact part67978
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part67980
  · apply takeCell
    · decide +kernel
    · exact part67981

theorem part3578 : scan (.fork 59 deck) 1 7 6 f3578 3 779 1076 = true := by decide +kernel
theorem part3579 : scan (.fork 59 deck) 1 7 6 f3579 3 879 1077 = true := by decide +kernel
theorem part3580 : scan (.fork 59 deck) 1 7 6 f3580 3 979 1078 = true := by decide +kernel
theorem part3583 : scan (.fork 59 deck) 1 7 6 f3583 3 1279 1081 = true := by decide +kernel
theorem part3584 : scan (.fork 59 deck) 1 7 6 f3584 3 1379 1082 = true := by decide +kernel
theorem part68124 : scan (.fork 59 deck) 1 7 5 f68124 4 10479 10839 = true := by decide +kernel
theorem part68125 : scan (.fork 59 deck) 1 7 5 f68125 4 11479 10840 = true := by decide +kernel
theorem part68126 : scan (.fork 59 deck) 1 7 5 f68126 4 12479 10841 = true := by decide +kernel
theorem part68128 : scan (.fork 59 deck) 1 7 5 f68128 4 14479 10843 = true := by decide +kernel
theorem part68129 : scan (.fork 59 deck) 1 7 5 f68129 4 15479 10844 = true := by decide +kernel
theorem part68130 : scan (.fork 59 deck) 1 7 5 f68130 4 16479 10845 = true := by decide +kernel
theorem part68132 : scan (.fork 59 deck) 1 7 5 f68132 4 18479 10847 = true := by decide +kernel
theorem part68133 : scan (.fork 59 deck) 1 7 5 f68133 4 19479 10848 = true := by decide +kernel
theorem part3585 : scan (.fork 59 deck) 1 7 6 f3585 3 1479 1083 = true := by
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
    · exact part68124
  · apply takeCell
    · decide +kernel
    · exact part68125
  · apply takeCell
    · decide +kernel
    · exact part68126
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68128
  · apply takeCell
    · decide +kernel
    · exact part68129
  · apply takeCell
    · decide +kernel
    · exact part68130
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68132
  · apply takeCell
    · decide +kernel
    · exact part68133

theorem part3586 : scan (.fork 59 deck) 1 7 6 f3586 3 1579 1084 = true := by decide +kernel
theorem part3587 : scan (.fork 59 deck) 1 7 6 f3587 3 1679 1085 = true := by decide +kernel
theorem part3588 : scan (.fork 59 deck) 1 7 6 f3588 3 1779 1086 = true := by decide +kernel
theorem part68196 : scan (.fork 59 deck) 1 7 5 f68196 4 6879 10875 = true := by decide +kernel
theorem part68197 : scan (.fork 59 deck) 1 7 5 f68197 4 7879 10876 = true := by decide +kernel
theorem part68201 : scan (.fork 59 deck) 1 7 5 f68201 4 11879 10880 = true := by decide +kernel
theorem part68203 : scan (.fork 59 deck) 1 7 5 f68203 4 13879 10882 = true := by decide +kernel
theorem part68204 : scan (.fork 59 deck) 1 7 5 f68204 4 14879 10883 = true := by decide +kernel
theorem part68205 : scan (.fork 59 deck) 1 7 5 f68205 4 15879 10884 = true := by decide +kernel
theorem part68206 : scan (.fork 59 deck) 1 7 5 f68206 4 16879 10885 = true := by decide +kernel
theorem part68207 : scan (.fork 59 deck) 1 7 5 f68207 4 17879 10886 = true := by decide +kernel
theorem part68208 : scan (.fork 59 deck) 1 7 5 f68208 4 18879 10887 = true := by decide +kernel
theorem part3589 : scan (.fork 59 deck) 1 7 6 f3589 3 1879 1087 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68196
  · apply takeCell
    · decide +kernel
    · exact part68197
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68201
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68203
  · apply takeCell
    · decide +kernel
    · exact part68204
  · apply takeCell
    · decide +kernel
    · exact part68205
  · apply takeCell
    · decide +kernel
    · exact part68206
  · apply takeCell
    · decide +kernel
    · exact part68207
  · apply takeCell
    · decide +kernel
    · exact part68208
  · decide +kernel

theorem part3590 : scan (.fork 59 deck) 1 7 6 f3590 3 1979 1088 = true := by decide +kernel
theorem part188 : scan (.fork 59 deck) 1 7 7 f188 2 179 107 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part3572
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
  · apply takeCell
    · decide +kernel
    · exact part3579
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
  · apply takeCell
    · decide +kernel
    · exact part3587
  · apply takeCell
    · decide +kernel
    · exact part3588
  · apply takeCell
    · decide +kernel
    · exact part3589
  · apply takeCell
    · decide +kernel
    · exact part3590

theorem part3599 : scan (.fork 59 deck) 1 7 6 f3599 3 989 1088 = true := by decide +kernel
theorem part68400 : scan (.fork 59 deck) 1 7 5 f68400 4 1089 10890 = true := by decide +kernel
theorem part68401 : scan (.fork 59 deck) 1 7 5 f68401 4 2089 10891 = true := by decide +kernel
theorem part68405 : scan (.fork 59 deck) 1 7 5 f68405 4 6089 10895 = true := by decide +kernel
theorem part68406 : scan (.fork 59 deck) 1 7 5 f68406 4 7089 10896 = true := by decide +kernel
theorem part68407 : scan (.fork 59 deck) 1 7 5 f68407 4 8089 10897 = true := by decide +kernel
theorem part68408 : scan (.fork 59 deck) 1 7 5 f68408 4 9089 10898 = true := by decide +kernel
theorem part68409 : scan (.fork 59 deck) 1 7 5 f68409 4 10089 10899 = true := by decide +kernel
theorem part3600 : scan (.fork 59 deck) 1 7 6 f3600 3 1089 1089 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part68400
  · apply takeCell
    · decide +kernel
    · exact part68401
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68405
  · apply takeCell
    · decide +kernel
    · exact part68406
  · apply takeCell
    · decide +kernel
    · exact part68407
  · apply takeCell
    · decide +kernel
    · exact part68408
  · apply takeCell
    · decide +kernel
    · exact part68409
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68419 : scan (.fork 59 deck) 1 7 5 f68419 4 1189 10900 = true := by decide +kernel
theorem part68420 : scan (.fork 59 deck) 1 7 5 f68420 4 2189 10901 = true := by decide +kernel
theorem part68421 : scan (.fork 59 deck) 1 7 5 f68421 4 3189 10902 = true := by decide +kernel
theorem part68422 : scan (.fork 59 deck) 1 7 5 f68422 4 4189 10903 = true := by decide +kernel
theorem part68423 : scan (.fork 59 deck) 1 7 5 f68423 4 5189 10904 = true := by decide +kernel
theorem part68424 : scan (.fork 59 deck) 1 7 5 f68424 4 6189 10905 = true := by decide +kernel
theorem part68425 : scan (.fork 59 deck) 1 7 5 f68425 4 7189 10906 = true := by decide +kernel
theorem part68426 : scan (.fork 59 deck) 1 7 5 f68426 4 8189 10907 = true := by decide +kernel
theorem part68427 : scan (.fork 59 deck) 1 7 5 f68427 4 9189 10908 = true := by decide +kernel
theorem part68428 : scan (.fork 59 deck) 1 7 5 f68428 4 10189 10909 = true := by decide +kernel
theorem part68429 : scan (.fork 59 deck) 1 7 5 f68429 4 11189 10910 = true := by decide +kernel
theorem part3601 : scan (.fork 59 deck) 1 7 6 f3601 3 1189 1090 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part68419
  · apply takeCell
    · decide +kernel
    · exact part68420
  · apply takeCell
    · decide +kernel
    · exact part68421
  · apply takeCell
    · decide +kernel
    · exact part68422
  · apply takeCell
    · decide +kernel
    · exact part68423
  · apply takeCell
    · decide +kernel
    · exact part68424
  · apply takeCell
    · decide +kernel
    · exact part68425
  · apply takeCell
    · decide +kernel
    · exact part68426
  · apply takeCell
    · decide +kernel
    · exact part68427
  · apply takeCell
    · decide +kernel
    · exact part68428
  · apply takeCell
    · decide +kernel
    · exact part68429
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68439 : scan (.fork 59 deck) 1 7 5 f68439 4 2289 10911 = true := by decide +kernel
theorem part68440 : scan (.fork 59 deck) 1 7 5 f68440 4 3289 10912 = true := by decide +kernel
theorem part68441 : scan (.fork 59 deck) 1 7 5 f68441 4 4289 10913 = true := by decide +kernel
theorem part68442 : scan (.fork 59 deck) 1 7 5 f68442 4 5289 10914 = true := by decide +kernel
theorem part68443 : scan (.fork 59 deck) 1 7 5 f68443 4 6289 10915 = true := by decide +kernel
theorem part68444 : scan (.fork 59 deck) 1 7 5 f68444 4 7289 10916 = true := by decide +kernel
theorem part68445 : scan (.fork 59 deck) 1 7 5 f68445 4 8289 10917 = true := by decide +kernel
theorem part68446 : scan (.fork 59 deck) 1 7 5 f68446 4 9289 10918 = true := by decide +kernel
theorem part68447 : scan (.fork 59 deck) 1 7 5 f68447 4 10289 10919 = true := by decide +kernel
theorem part68448 : scan (.fork 59 deck) 1 7 5 f68448 4 11289 10920 = true := by decide +kernel
theorem part3602 : scan (.fork 59 deck) 1 7 6 f3602 3 1289 1091 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68439
  · apply takeCell
    · decide +kernel
    · exact part68440
  · apply takeCell
    · decide +kernel
    · exact part68441
  · apply takeCell
    · decide +kernel
    · exact part68442
  · apply takeCell
    · decide +kernel
    · exact part68443
  · apply takeCell
    · decide +kernel
    · exact part68444
  · apply takeCell
    · decide +kernel
    · exact part68445
  · apply takeCell
    · decide +kernel
    · exact part68446
  · apply takeCell
    · decide +kernel
    · exact part68447
  · apply takeCell
    · decide +kernel
    · exact part68448
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68462 : scan (.fork 59 deck) 1 7 5 f68462 4 6389 10925 = true := by decide +kernel
theorem part68463 : scan (.fork 59 deck) 1 7 5 f68463 4 7389 10926 = true := by decide +kernel
theorem part68465 : scan (.fork 59 deck) 1 7 5 f68465 4 9389 10928 = true := by decide +kernel
theorem part68467 : scan (.fork 59 deck) 1 7 5 f68467 4 11389 10930 = true := by decide +kernel
theorem part68469 : scan (.fork 59 deck) 1 7 5 f68469 4 13389 10932 = true := by decide +kernel
theorem part3603 : scan (.fork 59 deck) 1 7 6 f3603 3 1389 1092 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68462
  · apply takeCell
    · decide +kernel
    · exact part68463
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68465
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68467
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68469
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68479 : scan (.fork 59 deck) 1 7 5 f68479 4 4489 10933 = true := by decide +kernel
theorem part68480 : scan (.fork 59 deck) 1 7 5 f68480 4 5489 10934 = true := by decide +kernel
theorem part68482 : scan (.fork 59 deck) 1 7 5 f68482 4 7489 10936 = true := by decide +kernel
theorem part68483 : scan (.fork 59 deck) 1 7 5 f68483 4 8489 10937 = true := by decide +kernel
theorem part68484 : scan (.fork 59 deck) 1 7 5 f68484 4 9489 10938 = true := by decide +kernel
theorem part68486 : scan (.fork 59 deck) 1 7 5 f68486 4 11489 10940 = true := by decide +kernel
theorem part68487 : scan (.fork 59 deck) 1 7 5 f68487 4 12489 10941 = true := by decide +kernel
theorem part68488 : scan (.fork 59 deck) 1 7 5 f68488 4 13489 10942 = true := by decide +kernel
theorem part68489 : scan (.fork 59 deck) 1 7 5 f68489 4 14489 10943 = true := by decide +kernel
theorem part3604 : scan (.fork 59 deck) 1 7 6 f3604 3 1489 1093 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68479
  · apply takeCell
    · decide +kernel
    · exact part68480
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68482
  · apply takeCell
    · decide +kernel
    · exact part68483
  · apply takeCell
    · decide +kernel
    · exact part68484
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68486
  · apply takeCell
    · decide +kernel
    · exact part68487
  · apply takeCell
    · decide +kernel
    · exact part68488
  · apply takeCell
    · decide +kernel
    · exact part68489
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68500 : scan (.fork 59 deck) 1 7 5 f68500 4 6589 10945 = true := by decide +kernel
theorem part68504 : scan (.fork 59 deck) 1 7 5 f68504 4 10589 10949 = true := by decide +kernel
theorem part68505 : scan (.fork 59 deck) 1 7 5 f68505 4 11589 10950 = true := by decide +kernel
theorem part68506 : scan (.fork 59 deck) 1 7 5 f68506 4 12589 10951 = true := by decide +kernel
theorem part68507 : scan (.fork 59 deck) 1 7 5 f68507 4 13589 10952 = true := by decide +kernel
theorem part68509 : scan (.fork 59 deck) 1 7 5 f68509 4 15589 10954 = true := by decide +kernel
theorem part3605 : scan (.fork 59 deck) 1 7 6 f3605 3 1589 1094 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68500
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68504
  · apply takeCell
    · decide +kernel
    · exact part68505
  · apply takeCell
    · decide +kernel
    · exact part68506
  · apply takeCell
    · decide +kernel
    · exact part68507
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68509
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68520 : scan (.fork 59 deck) 1 7 5 f68520 4 7689 10956 = true := by decide +kernel
theorem part68521 : scan (.fork 59 deck) 1 7 5 f68521 4 8689 10957 = true := by decide +kernel
theorem part68523 : scan (.fork 59 deck) 1 7 5 f68523 4 10689 10959 = true := by decide +kernel
theorem part68524 : scan (.fork 59 deck) 1 7 5 f68524 4 11689 10960 = true := by decide +kernel
theorem part68525 : scan (.fork 59 deck) 1 7 5 f68525 4 12689 10961 = true := by decide +kernel
theorem part68527 : scan (.fork 59 deck) 1 7 5 f68527 4 14689 10963 = true := by decide +kernel
theorem part68528 : scan (.fork 59 deck) 1 7 5 f68528 4 15689 10964 = true := by decide +kernel
theorem part68529 : scan (.fork 59 deck) 1 7 5 f68529 4 16689 10965 = true := by decide +kernel
theorem part3606 : scan (.fork 59 deck) 1 7 6 f3606 3 1689 1095 = true := by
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
    · exact part68520
  · apply takeCell
    · decide +kernel
    · exact part68521
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68523
  · apply takeCell
    · decide +kernel
    · exact part68524
  · apply takeCell
    · decide +kernel
    · exact part68525
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68527
  · apply takeCell
    · decide +kernel
    · exact part68528
  · apply takeCell
    · decide +kernel
    · exact part68529
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part68541 : scan (.fork 59 deck) 1 7 5 f68541 4 9789 10968 = true := by decide +kernel
theorem part68543 : scan (.fork 59 deck) 1 7 5 f68543 4 11789 10970 = true := by decide +kernel
theorem part68546 : scan (.fork 59 deck) 1 7 5 f68546 4 14789 10973 = true := by decide +kernel
theorem part68547 : scan (.fork 59 deck) 1 7 5 f68547 4 15789 10974 = true := by decide +kernel
theorem part68549 : scan (.fork 59 deck) 1 7 5 f68549 4 17789 10976 = true := by decide +kernel
theorem part3607 : scan (.fork 59 deck) 1 7 6 f3607 3 1789 1096 = true := by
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
    · exact part68541
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68543
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68546
  · apply takeCell
    · decide +kernel
    · exact part68547
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68549
  · decide +kernel
  · decide +kernel

theorem part68559 : scan (.fork 59 deck) 1 7 5 f68559 4 8889 10977 = true := by decide +kernel
theorem part68560 : scan (.fork 59 deck) 1 7 5 f68560 4 9889 10978 = true := by decide +kernel
theorem part68561 : scan (.fork 59 deck) 1 7 5 f68561 4 10889 10979 = true := by decide +kernel
theorem part68563 : scan (.fork 59 deck) 1 7 5 f68563 4 12889 10981 = true := by decide +kernel
theorem part68564 : scan (.fork 59 deck) 1 7 5 f68564 4 13889 10982 = true := by decide +kernel
theorem part68565 : scan (.fork 59 deck) 1 7 5 f68565 4 14889 10983 = true := by decide +kernel
theorem part68568 : scan (.fork 59 deck) 1 7 5 f68568 4 17889 10986 = true := by decide +kernel
theorem part68569 : scan (.fork 59 deck) 1 7 5 f68569 4 18889 10987 = true := by decide +kernel
theorem part3608 : scan (.fork 59 deck) 1 7 6 f3608 3 1889 1097 = true := by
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
    · exact part68559
  · apply takeCell
    · decide +kernel
    · exact part68560
  · apply takeCell
    · decide +kernel
    · exact part68561
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68563
  · apply takeCell
    · decide +kernel
    · exact part68564
  · apply takeCell
    · decide +kernel
    · exact part68565
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68568
  · apply takeCell
    · decide +kernel
    · exact part68569
  · decide +kernel

theorem part68580 : scan (.fork 59 deck) 1 7 5 f68580 4 10989 10989 = true := by decide +kernel
theorem part68581 : scan (.fork 59 deck) 1 7 5 f68581 4 11989 10990 = true := by decide +kernel
theorem part68582 : scan (.fork 59 deck) 1 7 5 f68582 4 12989 10991 = true := by decide +kernel
theorem part68583 : scan (.fork 59 deck) 1 7 5 f68583 4 13989 10992 = true := by decide +kernel
theorem part68584 : scan (.fork 59 deck) 1 7 5 f68584 4 14989 10993 = true := by decide +kernel
theorem part68585 : scan (.fork 59 deck) 1 7 5 f68585 4 15989 10994 = true := by decide +kernel
theorem part68586 : scan (.fork 59 deck) 1 7 5 f68586 4 16989 10995 = true := by decide +kernel
theorem part68587 : scan (.fork 59 deck) 1 7 5 f68587 4 17989 10996 = true := by decide +kernel
theorem part68589 : scan (.fork 59 deck) 1 7 5 f68589 4 19989 10998 = true := by decide +kernel
theorem part3609 : scan (.fork 59 deck) 1 7 6 f3609 3 1989 1098 = true := by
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
    · exact part68580
  · apply takeCell
    · decide +kernel
    · exact part68581
  · apply takeCell
    · decide +kernel
    · exact part68582
  · apply takeCell
    · decide +kernel
    · exact part68583
  · apply takeCell
    · decide +kernel
    · exact part68584
  · apply takeCell
    · decide +kernel
    · exact part68585
  · apply takeCell
    · decide +kernel
    · exact part68586
  · apply takeCell
    · decide +kernel
    · exact part68587
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part68589

theorem part189 : scan (.fork 59 deck) 1 7 7 f189 2 189 108 = true := by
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
    · exact part3599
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

theorem part9 : scan (.fork 59 deck) 1 7 8 f9 1 9 9 = true := by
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

end FourPhase.Prefix.Numeric.CardsSeven
