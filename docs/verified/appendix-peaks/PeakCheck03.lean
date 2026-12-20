import PeakTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Peaks
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_daa : scan (.fork initial deck) 15 f_daa 3 3 300 = true := by decide +kernel
theorem part_dab : scan (.fork initial deck) 15 f_dab 3 103 301 = true := by decide +kernel
theorem part_dac : scan (.fork initial deck) 15 f_dac 3 203 302 = true := by decide +kernel
theorem part_dad : scan (.fork initial deck) 15 f_dad 3 303 303 = true := by decide +kernel
theorem part_dae : scan (.fork initial deck) 15 f_dae 3 403 304 = true := by decide +kernel
theorem part_daf : scan (.fork initial deck) 15 f_daf 3 503 305 = true := by decide +kernel
theorem part_dah : scan (.fork initial deck) 15 f_dah 3 703 307 = true := by decide +kernel
theorem part_daj : scan (.fork initial deck) 15 f_daj 3 903 309 = true := by decide +kernel
theorem part_da : scan (.fork initial deck) 16 f_da 2 3 30 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_daa
  · apply takeCell
    · decide +kernel
    · exact part_dab
  · apply takeCell
    · decide +kernel
    · exact part_dac
  · apply takeCell
    · decide +kernel
    · exact part_dad
  · apply takeCell
    · decide +kernel
    · exact part_dae
  · apply takeCell
    · decide +kernel
    · exact part_daf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_daj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dba : scan (.fork initial deck) 15 f_dba 3 13 310 = true := by decide +kernel
theorem part_dbbd : scan (.fork initial deck) 14 f_dbbd 4 3113 3113 = true := by decide +kernel
theorem part_dbbf : scan (.fork initial deck) 14 f_dbbf 4 5113 3115 = true := by decide +kernel
theorem part_dbbg : scan (.fork initial deck) 14 f_dbbg 4 6113 3116 = true := by decide +kernel
theorem part_dbbh : scan (.fork initial deck) 14 f_dbbh 4 7113 3117 = true := by decide +kernel
theorem part_dbbi : scan (.fork initial deck) 14 f_dbbi 4 8113 3118 = true := by decide +kernel
theorem part_dbbj : scan (.fork initial deck) 14 f_dbbj 4 9113 3119 = true := by decide +kernel
theorem part_dbbk : scan (.fork initial deck) 14 f_dbbk 4 10113 3120 = true := by decide +kernel
theorem part_dbbl : scan (.fork initial deck) 14 f_dbbl 4 11113 3121 = true := by decide +kernel
theorem part_dbb : scan (.fork initial deck) 15 f_dbb 3 113 311 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbbd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbbf
  · apply takeCell
    · decide +kernel
    · exact part_dbbg
  · apply takeCell
    · decide +kernel
    · exact part_dbbh
  · apply takeCell
    · decide +kernel
    · exact part_dbbi
  · apply takeCell
    · decide +kernel
    · exact part_dbbj
  · apply takeCell
    · decide +kernel
    · exact part_dbbk
  · apply takeCell
    · decide +kernel
    · exact part_dbbl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dbc : scan (.fork initial deck) 15 f_dbc 3 213 312 = true := by decide +kernel
theorem part_dbda : scan (.fork initial deck) 14 f_dbda 4 313 3130 = true := by decide +kernel
theorem part_dbdd : scan (.fork initial deck) 14 f_dbdd 4 3313 3133 = true := by decide +kernel
theorem part_dbde : scan (.fork initial deck) 14 f_dbde 4 4313 3134 = true := by decide +kernel
theorem part_dbdf : scan (.fork initial deck) 14 f_dbdf 4 5313 3135 = true := by decide +kernel
theorem part_dbdg : scan (.fork initial deck) 14 f_dbdg 4 6313 3136 = true := by decide +kernel
theorem part_dbdh : scan (.fork initial deck) 14 f_dbdh 4 7313 3137 = true := by decide +kernel
theorem part_dbdi : scan (.fork initial deck) 14 f_dbdi 4 8313 3138 = true := by decide +kernel
theorem part_dbdk : scan (.fork initial deck) 14 f_dbdk 4 10313 3140 = true := by decide +kernel
theorem part_dbdo : scan (.fork initial deck) 14 f_dbdo 4 14313 3144 = true := by decide +kernel
theorem part_dbd : scan (.fork initial deck) 15 f_dbd 3 313 313 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_dbda
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbdd
  · apply takeCell
    · decide +kernel
    · exact part_dbde
  · apply takeCell
    · decide +kernel
    · exact part_dbdf
  · apply takeCell
    · decide +kernel
    · exact part_dbdg
  · apply takeCell
    · decide +kernel
    · exact part_dbdh
  · apply takeCell
    · decide +kernel
    · exact part_dbdi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbdo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dbe : scan (.fork initial deck) 15 f_dbe 3 413 314 = true := by decide +kernel
theorem part_dbg : scan (.fork initial deck) 15 f_dbg 3 613 316 = true := by decide +kernel
theorem part_dbh : scan (.fork initial deck) 15 f_dbh 3 713 317 = true := by decide +kernel
theorem part_dbj : scan (.fork initial deck) 15 f_dbj 3 913 319 = true := by decide +kernel
theorem part_dbk : scan (.fork initial deck) 15 f_dbk 3 1013 320 = true := by decide +kernel
theorem part_dbl : scan (.fork initial deck) 15 f_dbl 3 1113 321 = true := by decide +kernel
theorem part_dbm : scan (.fork initial deck) 15 f_dbm 3 1213 322 = true := by decide +kernel
theorem part_dbn : scan (.fork initial deck) 15 f_dbn 3 1313 323 = true := by decide +kernel
theorem part_dbo : scan (.fork initial deck) 15 f_dbo 3 1413 324 = true := by decide +kernel
theorem part_dbp : scan (.fork initial deck) 15 f_dbp 3 1513 325 = true := by decide +kernel
theorem part_dbq : scan (.fork initial deck) 15 f_dbq 3 1613 326 = true := by decide +kernel
theorem part_dbr : scan (.fork initial deck) 15 f_dbr 3 1713 327 = true := by decide +kernel
theorem part_dbsb : scan (.fork initial deck) 14 f_dbsb 4 2813 3281 = true := by decide +kernel
theorem part_dbsc : scan (.fork initial deck) 14 f_dbsc 4 3813 3282 = true := by decide +kernel
theorem part_dbsd : scan (.fork initial deck) 14 f_dbsd 4 4813 3283 = true := by decide +kernel
theorem part_dbse : scan (.fork initial deck) 14 f_dbse 4 5813 3284 = true := by decide +kernel
theorem part_dbsf : scan (.fork initial deck) 14 f_dbsf 4 6813 3285 = true := by decide +kernel
theorem part_dbsg : scan (.fork initial deck) 14 f_dbsg 4 7813 3286 = true := by decide +kernel
theorem part_dbsi : scan (.fork initial deck) 14 f_dbsi 4 9813 3288 = true := by decide +kernel
theorem part_dbsm : scan (.fork initial deck) 14 f_dbsm 4 13813 3292 = true := by decide +kernel
theorem part_dbsn : scan (.fork initial deck) 14 f_dbsn 4 14813 3293 = true := by decide +kernel
theorem part_dbsq : scan (.fork initial deck) 14 f_dbsq 4 17813 3296 = true := by decide +kernel
theorem part_dbsr : scan (.fork initial deck) 14 f_dbsr 4 18813 3297 = true := by decide +kernel
theorem part_dbss : scan (.fork initial deck) 14 f_dbss 4 19813 3298 = true := by decide +kernel
theorem part_dbs : scan (.fork initial deck) 15 f_dbs 3 1813 328 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbsb
  · apply takeCell
    · decide +kernel
    · exact part_dbsc
  · apply takeCell
    · decide +kernel
    · exact part_dbsd
  · apply takeCell
    · decide +kernel
    · exact part_dbse
  · apply takeCell
    · decide +kernel
    · exact part_dbsf
  · apply takeCell
    · decide +kernel
    · exact part_dbsg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbsi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbsm
  · apply takeCell
    · decide +kernel
    · exact part_dbsn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbsq
  · apply takeCell
    · decide +kernel
    · exact part_dbsr
  · apply takeCell
    · decide +kernel
    · exact part_dbss

theorem part_db : scan (.fork initial deck) 16 f_db 2 13 31 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_dba
  · apply takeCell
    · decide +kernel
    · exact part_dbb
  · apply takeCell
    · decide +kernel
    · exact part_dbc
  · apply takeCell
    · decide +kernel
    · exact part_dbd
  · apply takeCell
    · decide +kernel
    · exact part_dbe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbg
  · apply takeCell
    · decide +kernel
    · exact part_dbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbj
  · apply takeCell
    · decide +kernel
    · exact part_dbk
  · apply takeCell
    · decide +kernel
    · exact part_dbl
  · apply takeCell
    · decide +kernel
    · exact part_dbm
  · apply takeCell
    · decide +kernel
    · exact part_dbn
  · apply takeCell
    · decide +kernel
    · exact part_dbo
  · apply takeCell
    · decide +kernel
    · exact part_dbp
  · apply takeCell
    · decide +kernel
    · exact part_dbq
  · apply takeCell
    · decide +kernel
    · exact part_dbr
  · apply takeCell
    · decide +kernel
    · exact part_dbs

theorem part_dca : scan (.fork initial deck) 15 f_dca 3 23 320 = true := by decide +kernel
theorem part_dcd : scan (.fork initial deck) 15 f_dcd 3 323 323 = true := by decide +kernel
theorem part_dce : scan (.fork initial deck) 15 f_dce 3 423 324 = true := by decide +kernel
theorem part_dcf : scan (.fork initial deck) 15 f_dcf 3 523 325 = true := by decide +kernel
theorem part_dcg : scan (.fork initial deck) 15 f_dcg 3 623 326 = true := by decide +kernel
theorem part_dch : scan (.fork initial deck) 15 f_dch 3 723 327 = true := by decide +kernel
theorem part_dci : scan (.fork initial deck) 15 f_dci 3 823 328 = true := by decide +kernel
theorem part_dcj : scan (.fork initial deck) 15 f_dcj 3 923 329 = true := by decide +kernel
theorem part_dck : scan (.fork initial deck) 15 f_dck 3 1023 330 = true := by decide +kernel
theorem part_dco : scan (.fork initial deck) 15 f_dco 3 1423 334 = true := by decide +kernel
theorem part_dc : scan (.fork initial deck) 16 f_dc 2 23 32 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_dca
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dcd
  · apply takeCell
    · decide +kernel
    · exact part_dce
  · apply takeCell
    · decide +kernel
    · exact part_dcf
  · apply takeCell
    · decide +kernel
    · exact part_dcg
  · apply takeCell
    · decide +kernel
    · exact part_dch
  · apply takeCell
    · decide +kernel
    · exact part_dci
  · apply takeCell
    · decide +kernel
    · exact part_dcj
  · apply takeCell
    · decide +kernel
    · exact part_dck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dda : scan (.fork initial deck) 15 f_dda 3 33 330 = true := by decide +kernel
theorem part_ddb : scan (.fork initial deck) 15 f_ddb 3 133 331 = true := by decide +kernel
theorem part_ddc : scan (.fork initial deck) 15 f_ddc 3 233 332 = true := by decide +kernel
theorem part_ddd : scan (.fork initial deck) 15 f_ddd 3 333 333 = true := by decide +kernel
theorem part_dde : scan (.fork initial deck) 15 f_dde 3 433 334 = true := by decide +kernel
theorem part_ddf : scan (.fork initial deck) 15 f_ddf 3 533 335 = true := by decide +kernel
theorem part_ddh : scan (.fork initial deck) 15 f_ddh 3 733 337 = true := by decide +kernel
theorem part_ddi : scan (.fork initial deck) 15 f_ddi 3 833 338 = true := by decide +kernel
theorem part_dd : scan (.fork initial deck) 16 f_dd 2 33 33 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_dda
  · apply takeCell
    · decide +kernel
    · exact part_ddb
  · apply takeCell
    · decide +kernel
    · exact part_ddc
  · apply takeCell
    · decide +kernel
    · exact part_ddd
  · apply takeCell
    · decide +kernel
    · exact part_dde
  · apply takeCell
    · decide +kernel
    · exact part_ddf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ddh
  · apply takeCell
    · decide +kernel
    · exact part_ddi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dea : scan (.fork initial deck) 15 f_dea 3 43 340 = true := by decide +kernel
theorem part_deba : scan (.fork initial deck) 14 f_deba 4 143 3410 = true := by decide +kernel
theorem part_debb : scan (.fork initial deck) 14 f_debb 4 1143 3411 = true := by decide +kernel
theorem part_debc : scan (.fork initial deck) 14 f_debc 4 2143 3412 = true := by decide +kernel
theorem part_debd : scan (.fork initial deck) 14 f_debd 4 3143 3413 = true := by decide +kernel
theorem part_debe : scan (.fork initial deck) 14 f_debe 4 4143 3414 = true := by decide +kernel
theorem part_debg : scan (.fork initial deck) 14 f_debg 4 6143 3416 = true := by decide +kernel
theorem part_debi : scan (.fork initial deck) 14 f_debi 4 8143 3418 = true := by decide +kernel
theorem part_deb : scan (.fork initial deck) 15 f_deb 3 143 341 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_deba
  · apply takeCell
    · decide +kernel
    · exact part_debb
  · apply takeCell
    · decide +kernel
    · exact part_debc
  · apply takeCell
    · decide +kernel
    · exact part_debd
  · apply takeCell
    · decide +kernel
    · exact part_debe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_debg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_debi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dec : scan (.fork initial deck) 15 f_dec 3 243 342 = true := by decide +kernel
theorem part_deda : scan (.fork initial deck) 14 f_deda 4 343 3430 = true := by decide +kernel
theorem part_dedc : scan (.fork initial deck) 14 f_dedc 4 2343 3432 = true := by decide +kernel
theorem part_dedd : scan (.fork initial deck) 14 f_dedd 4 3343 3433 = true := by decide +kernel
theorem part_dede : scan (.fork initial deck) 14 f_dede 4 4343 3434 = true := by decide +kernel
theorem part_dedj : scan (.fork initial deck) 14 f_dedj 4 9343 3439 = true := by decide +kernel
theorem part_ded : scan (.fork initial deck) 15 f_ded 3 343 343 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_deda
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dedc
  · apply takeCell
    · decide +kernel
    · exact part_dedd
  · apply takeCell
    · decide +kernel
    · exact part_dede
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dedj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dee : scan (.fork initial deck) 15 f_dee 3 443 344 = true := by decide +kernel
theorem part_def : scan (.fork initial deck) 15 f_def 3 543 345 = true := by decide +kernel
theorem part_deg : scan (.fork initial deck) 15 f_deg 3 643 346 = true := by decide +kernel
theorem part_dej : scan (.fork initial deck) 15 f_dej 3 943 349 = true := by decide +kernel
theorem part_dek : scan (.fork initial deck) 15 f_dek 3 1043 350 = true := by decide +kernel
theorem part_de : scan (.fork initial deck) 16 f_de 2 43 34 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_dea
  · apply takeCell
    · decide +kernel
    · exact part_deb
  · apply takeCell
    · decide +kernel
    · exact part_dec
  · apply takeCell
    · decide +kernel
    · exact part_ded
  · apply takeCell
    · decide +kernel
    · exact part_dee
  · apply takeCell
    · decide +kernel
    · exact part_def
  · apply takeCell
    · decide +kernel
    · exact part_deg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dej
  · apply takeCell
    · decide +kernel
    · exact part_dek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dfb : scan (.fork initial deck) 15 f_dfb 3 153 351 = true := by decide +kernel
theorem part_dfca : scan (.fork initial deck) 14 f_dfca 4 253 3520 = true := by decide +kernel
theorem part_dfcb : scan (.fork initial deck) 14 f_dfcb 4 1253 3521 = true := by decide +kernel
theorem part_dfcc : scan (.fork initial deck) 14 f_dfcc 4 2253 3522 = true := by decide +kernel
theorem part_dfcd : scan (.fork initial deck) 14 f_dfcd 4 3253 3523 = true := by decide +kernel
theorem part_dfcf : scan (.fork initial deck) 14 f_dfcf 4 5253 3525 = true := by decide +kernel
theorem part_dfcg : scan (.fork initial deck) 14 f_dfcg 4 6253 3526 = true := by decide +kernel
theorem part_dfch : scan (.fork initial deck) 14 f_dfch 4 7253 3527 = true := by decide +kernel
theorem part_dfci : scan (.fork initial deck) 14 f_dfci 4 8253 3528 = true := by decide +kernel
theorem part_dfcj : scan (.fork initial deck) 14 f_dfcj 4 9253 3529 = true := by decide +kernel
theorem part_dfck : scan (.fork initial deck) 14 f_dfck 4 10253 3530 = true := by decide +kernel
theorem part_dfc : scan (.fork initial deck) 15 f_dfc 3 253 352 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_dfca
  · apply takeCell
    · decide +kernel
    · exact part_dfcb
  · apply takeCell
    · decide +kernel
    · exact part_dfcc
  · apply takeCell
    · decide +kernel
    · exact part_dfcd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfcf
  · apply takeCell
    · decide +kernel
    · exact part_dfcg
  · apply takeCell
    · decide +kernel
    · exact part_dfch
  · apply takeCell
    · decide +kernel
    · exact part_dfci
  · apply takeCell
    · decide +kernel
    · exact part_dfcj
  · apply takeCell
    · decide +kernel
    · exact part_dfck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dfd : scan (.fork initial deck) 15 f_dfd 3 353 353 = true := by decide +kernel
theorem part_dfec : scan (.fork initial deck) 14 f_dfec 4 2453 3542 = true := by decide +kernel
theorem part_dfee : scan (.fork initial deck) 14 f_dfee 4 4453 3544 = true := by decide +kernel
theorem part_dfef : scan (.fork initial deck) 14 f_dfef 4 5453 3545 = true := by decide +kernel
theorem part_dfeh : scan (.fork initial deck) 14 f_dfeh 4 7453 3547 = true := by decide +kernel
theorem part_dfem : scan (.fork initial deck) 14 f_dfem 4 12453 3552 = true := by decide +kernel
theorem part_dfe : scan (.fork initial deck) 15 f_dfe 3 453 354 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfee
  · apply takeCell
    · decide +kernel
    · exact part_dfef
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfeh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dffd : scan (.fork initial deck) 14 f_dffd 4 3553 3553 = true := by decide +kernel
theorem part_dfff : scan (.fork initial deck) 14 f_dfff 4 5553 3555 = true := by decide +kernel
theorem part_dffg : scan (.fork initial deck) 14 f_dffg 4 6553 3556 = true := by decide +kernel
theorem part_dffh : scan (.fork initial deck) 14 f_dffh 4 7553 3557 = true := by decide +kernel
theorem part_dffk : scan (.fork initial deck) 14 f_dffk 4 10553 3560 = true := by decide +kernel
theorem part_dffl : scan (.fork initial deck) 14 f_dffl 4 11553 3561 = true := by decide +kernel
theorem part_dff : scan (.fork initial deck) 15 f_dff 3 553 355 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dffd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfff
  · apply takeCell
    · decide +kernel
    · exact part_dffg
  · apply takeCell
    · decide +kernel
    · exact part_dffh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dffk
  · apply takeCell
    · decide +kernel
    · exact part_dffl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dfg : scan (.fork initial deck) 15 f_dfg 3 653 356 = true := by decide +kernel
theorem part_dfh : scan (.fork initial deck) 15 f_dfh 3 753 357 = true := by decide +kernel
theorem part_dfih : scan (.fork initial deck) 14 f_dfih 4 7853 3587 = true := by decide +kernel
theorem part_dfii : scan (.fork initial deck) 14 f_dfii 4 8853 3588 = true := by decide +kernel
theorem part_dfik : scan (.fork initial deck) 14 f_dfik 4 10853 3590 = true := by decide +kernel
theorem part_dfim : scan (.fork initial deck) 14 f_dfim 4 12853 3592 = true := by decide +kernel
theorem part_dfio : scan (.fork initial deck) 14 f_dfio 4 14853 3594 = true := by decide +kernel
theorem part_dfi : scan (.fork initial deck) 15 f_dfi 3 853 358 = true := by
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
    · exact part_dfih
  · apply takeCell
    · decide +kernel
    · exact part_dfii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dfj : scan (.fork initial deck) 15 f_dfj 3 953 359 = true := by decide +kernel
theorem part_dfk : scan (.fork initial deck) 15 f_dfk 3 1053 360 = true := by decide +kernel
theorem part_df : scan (.fork initial deck) 16 f_df 2 53 35 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfb
  · apply takeCell
    · decide +kernel
    · exact part_dfc
  · apply takeCell
    · decide +kernel
    · exact part_dfd
  · apply takeCell
    · decide +kernel
    · exact part_dfe
  · apply takeCell
    · decide +kernel
    · exact part_dff
  · apply takeCell
    · decide +kernel
    · exact part_dfg
  · apply takeCell
    · decide +kernel
    · exact part_dfh
  · apply takeCell
    · decide +kernel
    · exact part_dfi
  · apply takeCell
    · decide +kernel
    · exact part_dfj
  · apply takeCell
    · decide +kernel
    · exact part_dfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dgd : scan (.fork initial deck) 15 f_dgd 3 363 363 = true := by decide +kernel
theorem part_dgec : scan (.fork initial deck) 14 f_dgec 4 2463 3642 = true := by decide +kernel
theorem part_dgee : scan (.fork initial deck) 14 f_dgee 4 4463 3644 = true := by decide +kernel
theorem part_dgeg : scan (.fork initial deck) 14 f_dgeg 4 6463 3646 = true := by decide +kernel
theorem part_dgei : scan (.fork initial deck) 14 f_dgei 4 8463 3648 = true := by decide +kernel
theorem part_dge : scan (.fork initial deck) 15 f_dge 3 463 364 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dgfc : scan (.fork initial deck) 14 f_dgfc 4 2563 3652 = true := by decide +kernel
theorem part_dgfd : scan (.fork initial deck) 14 f_dgfd 4 3563 3653 = true := by decide +kernel
theorem part_dgfe : scan (.fork initial deck) 14 f_dgfe 4 4563 3654 = true := by decide +kernel
theorem part_dgff : scan (.fork initial deck) 14 f_dgff 4 5563 3655 = true := by decide +kernel
theorem part_dgfgf : scan (.fork initial deck) 13 f_dgfgf 5 56563 36565 = true := by decide +kernel
theorem part_dgfgh : scan (.fork initial deck) 13 f_dgfgh 5 76563 36567 = true := by decide +kernel
theorem part_dgfgi : scan (.fork initial deck) 13 f_dgfgi 5 86563 36568 = true := by decide +kernel
theorem part_dgfg : scan (.fork initial deck) 14 f_dgfg 4 6563 3656 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgfgf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgfgh
  · apply takeCell
    · decide +kernel
    · exact part_dgfgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dgfh : scan (.fork initial deck) 14 f_dgfh 4 7563 3657 = true := by decide +kernel
theorem part_dgfi : scan (.fork initial deck) 14 f_dgfi 4 8563 3658 = true := by decide +kernel
theorem part_dgf : scan (.fork initial deck) 15 f_dgf 3 563 365 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgfc
  · apply takeCell
    · decide +kernel
    · exact part_dgfd
  · apply takeCell
    · decide +kernel
    · exact part_dgfe
  · apply takeCell
    · decide +kernel
    · exact part_dgff
  · apply takeCell
    · decide +kernel
    · exact part_dgfg
  · apply takeCell
    · decide +kernel
    · exact part_dgfh
  · apply takeCell
    · decide +kernel
    · exact part_dgfi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dggd : scan (.fork initial deck) 14 f_dggd 4 3663 3663 = true := by decide +kernel
theorem part_dggg : scan (.fork initial deck) 14 f_dggg 4 6663 3666 = true := by decide +kernel
theorem part_dggi : scan (.fork initial deck) 14 f_dggi 4 8663 3668 = true := by decide +kernel
theorem part_dggk : scan (.fork initial deck) 14 f_dggk 4 10663 3670 = true := by decide +kernel
theorem part_dggm : scan (.fork initial deck) 14 f_dggm 4 12663 3672 = true := by decide +kernel
theorem part_dgg : scan (.fork initial deck) 15 f_dgg 3 663 366 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dggd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dggg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dggi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dggk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dggm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dghd : scan (.fork initial deck) 14 f_dghd 4 3763 3673 = true := by decide +kernel
theorem part_dghe : scan (.fork initial deck) 14 f_dghe 4 4763 3674 = true := by decide +kernel
theorem part_dghh : scan (.fork initial deck) 14 f_dghh 4 7763 3677 = true := by decide +kernel
theorem part_dghi : scan (.fork initial deck) 14 f_dghi 4 8763 3678 = true := by decide +kernel
theorem part_dghm : scan (.fork initial deck) 14 f_dghm 4 12763 3682 = true := by decide +kernel
theorem part_dgh : scan (.fork initial deck) 15 f_dgh 3 763 367 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dghd
  · apply takeCell
    · decide +kernel
    · exact part_dghe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dghh
  · apply takeCell
    · decide +kernel
    · exact part_dghi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dghm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dgi : scan (.fork initial deck) 15 f_dgi 3 863 368 = true := by decide +kernel
theorem part_dgjg : scan (.fork initial deck) 14 f_dgjg 4 6963 3696 = true := by decide +kernel
theorem part_dgjh : scan (.fork initial deck) 14 f_dgjh 4 7963 3697 = true := by decide +kernel
theorem part_dgji : scan (.fork initial deck) 14 f_dgji 4 8963 3698 = true := by decide +kernel
theorem part_dgjj : scan (.fork initial deck) 14 f_dgjj 4 9963 3699 = true := by decide +kernel
theorem part_dgjk : scan (.fork initial deck) 14 f_dgjk 4 10963 3700 = true := by decide +kernel
theorem part_dgjl : scan (.fork initial deck) 14 f_dgjl 4 11963 3701 = true := by decide +kernel
theorem part_dgjm : scan (.fork initial deck) 14 f_dgjm 4 12963 3702 = true := by decide +kernel
theorem part_dgjn : scan (.fork initial deck) 14 f_dgjn 4 13963 3703 = true := by decide +kernel
theorem part_dgjo : scan (.fork initial deck) 14 f_dgjo 4 14963 3704 = true := by decide +kernel
theorem part_dgjp : scan (.fork initial deck) 14 f_dgjp 4 15963 3705 = true := by decide +kernel
theorem part_dgj : scan (.fork initial deck) 15 f_dgj 3 963 369 = true := by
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
    · exact part_dgjg
  · apply takeCell
    · decide +kernel
    · exact part_dgjh
  · apply takeCell
    · decide +kernel
    · exact part_dgji
  · apply takeCell
    · decide +kernel
    · exact part_dgjj
  · apply takeCell
    · decide +kernel
    · exact part_dgjk
  · apply takeCell
    · decide +kernel
    · exact part_dgjl
  · apply takeCell
    · decide +kernel
    · exact part_dgjm
  · apply takeCell
    · decide +kernel
    · exact part_dgjn
  · apply takeCell
    · decide +kernel
    · exact part_dgjo
  · apply takeCell
    · decide +kernel
    · exact part_dgjp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dgki : scan (.fork initial deck) 14 f_dgki 4 9063 3708 = true := by decide +kernel
theorem part_dgkj : scan (.fork initial deck) 14 f_dgkj 4 10063 3709 = true := by decide +kernel
theorem part_dgko : scan (.fork initial deck) 14 f_dgko 4 15063 3714 = true := by decide +kernel
theorem part_dgkq : scan (.fork initial deck) 14 f_dgkq 4 17063 3716 = true := by decide +kernel
theorem part_dgkr : scan (.fork initial deck) 14 f_dgkr 4 18063 3717 = true := by decide +kernel
theorem part_dgk : scan (.fork initial deck) 15 f_dgk 3 1063 370 = true := by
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
    · exact part_dgki
  · apply takeCell
    · decide +kernel
    · exact part_dgkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgkq
  · apply takeCell
    · decide +kernel
    · exact part_dgkr
  · decide +kernel

theorem part_dgl : scan (.fork initial deck) 15 f_dgl 3 1163 371 = true := by decide +kernel
theorem part_dg : scan (.fork initial deck) 16 f_dg 2 63 36 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgd
  · apply takeCell
    · decide +kernel
    · exact part_dge
  · apply takeCell
    · decide +kernel
    · exact part_dgf
  · apply takeCell
    · decide +kernel
    · exact part_dgg
  · apply takeCell
    · decide +kernel
    · exact part_dgh
  · apply takeCell
    · decide +kernel
    · exact part_dgi
  · apply takeCell
    · decide +kernel
    · exact part_dgj
  · apply takeCell
    · decide +kernel
    · exact part_dgk
  · apply takeCell
    · decide +kernel
    · exact part_dgl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dhd : scan (.fork initial deck) 15 f_dhd 3 373 373 = true := by decide +kernel
theorem part_dhe : scan (.fork initial deck) 15 f_dhe 3 473 374 = true := by decide +kernel
theorem part_dhf : scan (.fork initial deck) 15 f_dhf 3 573 375 = true := by decide +kernel
theorem part_dhh : scan (.fork initial deck) 15 f_dhh 3 773 377 = true := by decide +kernel
theorem part_dhie : scan (.fork initial deck) 14 f_dhie 4 4873 3784 = true := by decide +kernel
theorem part_dhif : scan (.fork initial deck) 14 f_dhif 4 5873 3785 = true := by decide +kernel
theorem part_dhig : scan (.fork initial deck) 14 f_dhig 4 6873 3786 = true := by decide +kernel
theorem part_dhih : scan (.fork initial deck) 14 f_dhih 4 7873 3787 = true := by decide +kernel
theorem part_dhii : scan (.fork initial deck) 14 f_dhii 4 8873 3788 = true := by decide +kernel
theorem part_dhij : scan (.fork initial deck) 14 f_dhij 4 9873 3789 = true := by decide +kernel
theorem part_dhi : scan (.fork initial deck) 15 f_dhi 3 873 378 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dhie
  · apply takeCell
    · decide +kernel
    · exact part_dhif
  · apply takeCell
    · decide +kernel
    · exact part_dhig
  · apply takeCell
    · decide +kernel
    · exact part_dhih
  · apply takeCell
    · decide +kernel
    · exact part_dhii
  · apply takeCell
    · decide +kernel
    · exact part_dhij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dhjf : scan (.fork initial deck) 14 f_dhjf 4 5973 3795 = true := by decide +kernel
theorem part_dhjg : scan (.fork initial deck) 14 f_dhjg 4 6973 3796 = true := by decide +kernel
theorem part_dhjh : scan (.fork initial deck) 14 f_dhjh 4 7973 3797 = true := by decide +kernel
theorem part_dhji : scan (.fork initial deck) 14 f_dhji 4 8973 3798 = true := by decide +kernel
theorem part_dhjj : scan (.fork initial deck) 14 f_dhjj 4 9973 3799 = true := by decide +kernel
theorem part_dhjm : scan (.fork initial deck) 14 f_dhjm 4 12973 3802 = true := by decide +kernel
theorem part_dhjn : scan (.fork initial deck) 14 f_dhjn 4 13973 3803 = true := by decide +kernel
theorem part_dhjo : scan (.fork initial deck) 14 f_dhjo 4 14973 3804 = true := by decide +kernel
theorem part_dhj : scan (.fork initial deck) 15 f_dhj 3 973 379 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dhjf
  · apply takeCell
    · decide +kernel
    · exact part_dhjg
  · apply takeCell
    · decide +kernel
    · exact part_dhjh
  · apply takeCell
    · decide +kernel
    · exact part_dhji
  · apply takeCell
    · decide +kernel
    · exact part_dhjj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dhjm
  · apply takeCell
    · decide +kernel
    · exact part_dhjn
  · apply takeCell
    · decide +kernel
    · exact part_dhjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dhk : scan (.fork initial deck) 15 f_dhk 3 1073 380 = true := by decide +kernel
theorem part_dhl : scan (.fork initial deck) 15 f_dhl 3 1173 381 = true := by decide +kernel
theorem part_dhm : scan (.fork initial deck) 15 f_dhm 3 1273 382 = true := by decide +kernel
theorem part_dh : scan (.fork initial deck) 16 f_dh 2 73 37 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dhd
  · apply takeCell
    · decide +kernel
    · exact part_dhe
  · apply takeCell
    · decide +kernel
    · exact part_dhf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dhh
  · apply takeCell
    · decide +kernel
    · exact part_dhi
  · apply takeCell
    · decide +kernel
    · exact part_dhj
  · apply takeCell
    · decide +kernel
    · exact part_dhk
  · apply takeCell
    · decide +kernel
    · exact part_dhl
  · apply takeCell
    · decide +kernel
    · exact part_dhm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_digf : scan (.fork initial deck) 14 f_digf 4 5683 3865 = true := by decide +kernel
theorem part_digg : scan (.fork initial deck) 14 f_digg 4 6683 3866 = true := by decide +kernel
theorem part_digi : scan (.fork initial deck) 14 f_digi 4 8683 3868 = true := by decide +kernel
theorem part_dig : scan (.fork initial deck) 15 f_dig 3 683 386 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_digf
  · apply takeCell
    · decide +kernel
    · exact part_digg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_digi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dihc : scan (.fork initial deck) 14 f_dihc 4 2783 3872 = true := by decide +kernel
theorem part_dihd : scan (.fork initial deck) 14 f_dihd 4 3783 3873 = true := by decide +kernel
theorem part_dihe : scan (.fork initial deck) 14 f_dihe 4 4783 3874 = true := by decide +kernel
theorem part_dihk : scan (.fork initial deck) 14 f_dihk 4 10783 3880 = true := by decide +kernel
theorem part_dih : scan (.fork initial deck) 15 f_dih 3 783 387 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dihc
  · apply takeCell
    · decide +kernel
    · exact part_dihd
  · apply takeCell
    · decide +kernel
    · exact part_dihe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dihk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dij : scan (.fork initial deck) 15 f_dij 3 983 389 = true := by decide +kernel
theorem part_dil : scan (.fork initial deck) 15 f_dil 3 1183 391 = true := by decide +kernel
theorem part_dim : scan (.fork initial deck) 15 f_dim 3 1283 392 = true := by decide +kernel
theorem part_din : scan (.fork initial deck) 15 f_din 3 1383 393 = true := by decide +kernel
theorem part_dio : scan (.fork initial deck) 15 f_dio 3 1483 394 = true := by decide +kernel
theorem part_di : scan (.fork initial deck) 16 f_di 2 83 38 = true := by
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
    · exact part_dig
  · apply takeCell
    · decide +kernel
    · exact part_dih
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dij
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dil
  · apply takeCell
    · decide +kernel
    · exact part_dim
  · apply takeCell
    · decide +kernel
    · exact part_din
  · apply takeCell
    · decide +kernel
    · exact part_dio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_djae : scan (.fork initial deck) 14 f_djae 4 4093 3904 = true := by decide +kernel
theorem part_djah : scan (.fork initial deck) 14 f_djah 4 7093 3907 = true := by decide +kernel
theorem part_djai : scan (.fork initial deck) 14 f_djai 4 8093 3908 = true := by decide +kernel
theorem part_djaj : scan (.fork initial deck) 14 f_djaj 4 9093 3909 = true := by decide +kernel
theorem part_djal : scan (.fork initial deck) 14 f_djal 4 11093 3911 = true := by decide +kernel
theorem part_djam : scan (.fork initial deck) 14 f_djam 4 12093 3912 = true := by decide +kernel
theorem part_djao : scan (.fork initial deck) 14 f_djao 4 14093 3914 = true := by decide +kernel
theorem part_djaq : scan (.fork initial deck) 14 f_djaq 4 16093 3916 = true := by decide +kernel
theorem part_djas : scan (.fork initial deck) 14 f_djas 4 18093 3918 = true := by decide +kernel
theorem part_dja : scan (.fork initial deck) 15 f_dja 3 93 390 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djae
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djah
  · apply takeCell
    · decide +kernel
    · exact part_djai
  · apply takeCell
    · decide +kernel
    · exact part_djaj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djal
  · apply takeCell
    · decide +kernel
    · exact part_djam
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djas

theorem part_djb : scan (.fork initial deck) 15 f_djb 3 193 391 = true := by decide +kernel
theorem part_djch : scan (.fork initial deck) 14 f_djch 4 7293 3927 = true := by decide +kernel
theorem part_djcj : scan (.fork initial deck) 14 f_djcj 4 9293 3929 = true := by decide +kernel
theorem part_djcl : scan (.fork initial deck) 14 f_djcl 4 11293 3931 = true := by decide +kernel
theorem part_djcm : scan (.fork initial deck) 14 f_djcm 4 12293 3932 = true := by decide +kernel
theorem part_djc : scan (.fork initial deck) 15 f_djc 3 293 392 = true := by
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
    · exact part_djch
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djcj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djcl
  · apply takeCell
    · decide +kernel
    · exact part_djcm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_djda : scan (.fork initial deck) 14 f_djda 4 393 3930 = true := by decide +kernel
theorem part_djdc : scan (.fork initial deck) 14 f_djdc 4 2393 3932 = true := by decide +kernel
theorem part_djde : scan (.fork initial deck) 14 f_djde 4 4393 3934 = true := by decide +kernel
theorem part_djdg : scan (.fork initial deck) 14 f_djdg 4 6393 3936 = true := by decide +kernel
theorem part_djd : scan (.fork initial deck) 15 f_djd 3 393 393 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_djda
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djdc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djde
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djdg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dje : scan (.fork initial deck) 15 f_dje 3 493 394 = true := by decide +kernel
theorem part_djfc : scan (.fork initial deck) 14 f_djfc 4 2593 3952 = true := by decide +kernel
theorem part_djfe : scan (.fork initial deck) 14 f_djfe 4 4593 3954 = true := by decide +kernel
theorem part_djfg : scan (.fork initial deck) 14 f_djfg 4 6593 3956 = true := by decide +kernel
theorem part_djfo : scan (.fork initial deck) 14 f_djfo 4 14593 3964 = true := by decide +kernel
theorem part_djf : scan (.fork initial deck) 15 f_djf 3 593 395 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djfc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djfe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djfg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_djgc : scan (.fork initial deck) 14 f_djgc 4 2693 3962 = true := by decide +kernel
theorem part_djge : scan (.fork initial deck) 14 f_djge 4 4693 3964 = true := by decide +kernel
theorem part_djgn : scan (.fork initial deck) 14 f_djgn 4 13693 3973 = true := by decide +kernel
theorem part_djg : scan (.fork initial deck) 15 f_djg 3 693 396 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djge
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
    · exact part_djgn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_djh : scan (.fork initial deck) 15 f_djh 3 793 397 = true := by decide +kernel
theorem part_djic : scan (.fork initial deck) 14 f_djic 4 2893 3982 = true := by decide +kernel
theorem part_djij : scan (.fork initial deck) 14 f_djij 4 9893 3989 = true := by decide +kernel
theorem part_djip : scan (.fork initial deck) 14 f_djip 4 15893 3995 = true := by decide +kernel
theorem part_djir : scan (.fork initial deck) 14 f_djir 4 17893 3997 = true := by decide +kernel
theorem part_dji : scan (.fork initial deck) 15 f_dji 3 893 398 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djic
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djip
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djir
  · decide +kernel

theorem part_djjd : scan (.fork initial deck) 14 f_djjd 4 3993 3993 = true := by decide +kernel
theorem part_djje : scan (.fork initial deck) 14 f_djje 4 4993 3994 = true := by decide +kernel
theorem part_djjf : scan (.fork initial deck) 14 f_djjf 4 5993 3995 = true := by decide +kernel
theorem part_djji : scan (.fork initial deck) 14 f_djji 4 8993 3998 = true := by decide +kernel
theorem part_djj : scan (.fork initial deck) 15 f_djj 3 993 399 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djjd
  · apply takeCell
    · decide +kernel
    · exact part_djje
  · apply takeCell
    · decide +kernel
    · exact part_djjf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djji
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_djk : scan (.fork initial deck) 15 f_djk 3 1093 400 = true := by decide +kernel
theorem part_djlf : scan (.fork initial deck) 14 f_djlf 4 6193 4015 = true := by decide +kernel
theorem part_djlh : scan (.fork initial deck) 14 f_djlh 4 8193 4017 = true := by decide +kernel
theorem part_djlm : scan (.fork initial deck) 14 f_djlm 4 13193 4022 = true := by decide +kernel
theorem part_djlo : scan (.fork initial deck) 14 f_djlo 4 15193 4024 = true := by decide +kernel
theorem part_djl : scan (.fork initial deck) 15 f_djl 3 1193 401 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djlf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djlh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djlm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djlo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_djm : scan (.fork initial deck) 15 f_djm 3 1293 402 = true := by decide +kernel
theorem part_djnj : scan (.fork initial deck) 14 f_djnj 4 10393 4039 = true := by decide +kernel
theorem part_djnk : scan (.fork initial deck) 14 f_djnk 4 11393 4040 = true := by decide +kernel
theorem part_djnl : scan (.fork initial deck) 14 f_djnl 4 12393 4041 = true := by decide +kernel
theorem part_djnm : scan (.fork initial deck) 14 f_djnm 4 13393 4042 = true := by decide +kernel
theorem part_djno : scan (.fork initial deck) 14 f_djno 4 15393 4044 = true := by decide +kernel
theorem part_djnr : scan (.fork initial deck) 14 f_djnr 4 18393 4047 = true := by decide +kernel
theorem part_djn : scan (.fork initial deck) 15 f_djn 3 1393 403 = true := by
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
    · exact part_djnj
  · apply takeCell
    · decide +kernel
    · exact part_djnk
  · apply takeCell
    · decide +kernel
    · exact part_djnl
  · apply takeCell
    · decide +kernel
    · exact part_djnm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djno
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djnr
  · decide +kernel

theorem part_djo : scan (.fork initial deck) 15 f_djo 3 1493 404 = true := by decide +kernel
theorem part_djpa : scan (.fork initial deck) 14 f_djpa 4 1593 4050 = true := by decide +kernel
theorem part_djpb : scan (.fork initial deck) 14 f_djpb 4 2593 4051 = true := by decide +kernel
theorem part_djpd : scan (.fork initial deck) 14 f_djpd 4 4593 4053 = true := by decide +kernel
theorem part_djpe : scan (.fork initial deck) 14 f_djpe 4 5593 4054 = true := by decide +kernel
theorem part_djph : scan (.fork initial deck) 14 f_djph 4 8593 4057 = true := by decide +kernel
theorem part_djpn : scan (.fork initial deck) 14 f_djpn 4 14593 4063 = true := by decide +kernel
theorem part_djpo : scan (.fork initial deck) 14 f_djpo 4 15593 4064 = true := by decide +kernel
theorem part_djp : scan (.fork initial deck) 15 f_djp 3 1593 405 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_djpa
  · apply takeCell
    · decide +kernel
    · exact part_djpb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djpd
  · apply takeCell
    · decide +kernel
    · exact part_djpe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djph
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djpn
  · apply takeCell
    · decide +kernel
    · exact part_djpo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dj : scan (.fork initial deck) 16 f_dj 2 93 39 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_dja
  · apply takeCell
    · decide +kernel
    · exact part_djb
  · apply takeCell
    · decide +kernel
    · exact part_djc
  · apply takeCell
    · decide +kernel
    · exact part_djd
  · apply takeCell
    · decide +kernel
    · exact part_dje
  · apply takeCell
    · decide +kernel
    · exact part_djf
  · apply takeCell
    · decide +kernel
    · exact part_djg
  · apply takeCell
    · decide +kernel
    · exact part_djh
  · apply takeCell
    · decide +kernel
    · exact part_dji
  · apply takeCell
    · decide +kernel
    · exact part_djj
  · apply takeCell
    · decide +kernel
    · exact part_djk
  · apply takeCell
    · decide +kernel
    · exact part_djl
  · apply takeCell
    · decide +kernel
    · exact part_djm
  · apply takeCell
    · decide +kernel
    · exact part_djn
  · apply takeCell
    · decide +kernel
    · exact part_djo
  · apply takeCell
    · decide +kernel
    · exact part_djp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dkg : scan (.fork initial deck) 15 f_dkg 3 703 406 = true := by decide +kernel
theorem part_dkh : scan (.fork initial deck) 15 f_dkh 3 803 407 = true := by decide +kernel
theorem part_dkic : scan (.fork initial deck) 14 f_dkic 4 2903 4082 = true := by decide +kernel
theorem part_dkid : scan (.fork initial deck) 14 f_dkid 4 3903 4083 = true := by decide +kernel
theorem part_dkie : scan (.fork initial deck) 14 f_dkie 4 4903 4084 = true := by decide +kernel
theorem part_dkih : scan (.fork initial deck) 14 f_dkih 4 7903 4087 = true := by decide +kernel
theorem part_dkij : scan (.fork initial deck) 14 f_dkij 4 9903 4089 = true := by decide +kernel
theorem part_dkik : scan (.fork initial deck) 14 f_dkik 4 10903 4090 = true := by decide +kernel
theorem part_dki : scan (.fork initial deck) 15 f_dki 3 903 408 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkic
  · apply takeCell
    · decide +kernel
    · exact part_dkid
  · apply takeCell
    · decide +kernel
    · exact part_dkie
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkih
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkij
  · apply takeCell
    · decide +kernel
    · exact part_dkik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dkj : scan (.fork initial deck) 15 f_dkj 3 1003 409 = true := by decide +kernel
theorem part_dkkc : scan (.fork initial deck) 14 f_dkkc 4 3103 4102 = true := by decide +kernel
theorem part_dkkd : scan (.fork initial deck) 14 f_dkkd 4 4103 4103 = true := by decide +kernel
theorem part_dkke : scan (.fork initial deck) 14 f_dkke 4 5103 4104 = true := by decide +kernel
theorem part_dkkf : scan (.fork initial deck) 14 f_dkkf 4 6103 4105 = true := by decide +kernel
theorem part_dkkg : scan (.fork initial deck) 14 f_dkkg 4 7103 4106 = true := by decide +kernel
theorem part_dkkh : scan (.fork initial deck) 14 f_dkkh 4 8103 4107 = true := by decide +kernel
theorem part_dkkj : scan (.fork initial deck) 14 f_dkkj 4 10103 4109 = true := by decide +kernel
theorem part_dkkk : scan (.fork initial deck) 14 f_dkkk 4 11103 4110 = true := by decide +kernel
theorem part_dkkl : scan (.fork initial deck) 14 f_dkkl 4 12103 4111 = true := by decide +kernel
theorem part_dkkm : scan (.fork initial deck) 14 f_dkkm 4 13103 4112 = true := by decide +kernel
theorem part_dkkn : scan (.fork initial deck) 14 f_dkkn 4 14103 4113 = true := by decide +kernel
theorem part_dkk : scan (.fork initial deck) 15 f_dkk 3 1103 410 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkkc
  · apply takeCell
    · decide +kernel
    · exact part_dkkd
  · apply takeCell
    · decide +kernel
    · exact part_dkke
  · apply takeCell
    · decide +kernel
    · exact part_dkkf
  · apply takeCell
    · decide +kernel
    · exact part_dkkg
  · apply takeCell
    · decide +kernel
    · exact part_dkkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkkj
  · apply takeCell
    · decide +kernel
    · exact part_dkkk
  · apply takeCell
    · decide +kernel
    · exact part_dkkl
  · apply takeCell
    · decide +kernel
    · exact part_dkkm
  · apply takeCell
    · decide +kernel
    · exact part_dkkn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dkle : scan (.fork initial deck) 14 f_dkle 4 5203 4114 = true := by decide +kernel
theorem part_dklg : scan (.fork initial deck) 14 f_dklg 4 7203 4116 = true := by decide +kernel
theorem part_dklh : scan (.fork initial deck) 14 f_dklh 4 8203 4117 = true := by decide +kernel
theorem part_dkli : scan (.fork initial deck) 14 f_dkli 4 9203 4118 = true := by decide +kernel
theorem part_dklj : scan (.fork initial deck) 14 f_dklj 4 10203 4119 = true := by decide +kernel
theorem part_dklk : scan (.fork initial deck) 14 f_dklk 4 11203 4120 = true := by decide +kernel
theorem part_dkll : scan (.fork initial deck) 14 f_dkll 4 12203 4121 = true := by decide +kernel
theorem part_dklm : scan (.fork initial deck) 14 f_dklm 4 13203 4122 = true := by decide +kernel
theorem part_dkln : scan (.fork initial deck) 14 f_dkln 4 14203 4123 = true := by decide +kernel
theorem part_dkl : scan (.fork initial deck) 15 f_dkl 3 1203 411 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkle
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dklg
  · apply takeCell
    · decide +kernel
    · exact part_dklh
  · apply takeCell
    · decide +kernel
    · exact part_dkli
  · apply takeCell
    · decide +kernel
    · exact part_dklj
  · apply takeCell
    · decide +kernel
    · exact part_dklk
  · apply takeCell
    · decide +kernel
    · exact part_dkll
  · apply takeCell
    · decide +kernel
    · exact part_dklm
  · apply takeCell
    · decide +kernel
    · exact part_dkln
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dkmg : scan (.fork initial deck) 14 f_dkmg 4 7303 4126 = true := by decide +kernel
theorem part_dkmi : scan (.fork initial deck) 14 f_dkmi 4 9303 4128 = true := by decide +kernel
theorem part_dkmj : scan (.fork initial deck) 14 f_dkmj 4 10303 4129 = true := by decide +kernel
theorem part_dkmk : scan (.fork initial deck) 14 f_dkmk 4 11303 4130 = true := by decide +kernel
theorem part_dkmm : scan (.fork initial deck) 14 f_dkmm 4 13303 4132 = true := by decide +kernel
theorem part_dkmn : scan (.fork initial deck) 14 f_dkmn 4 14303 4133 = true := by decide +kernel
theorem part_dkmoo : scan (.fork initial deck) 13 f_dkmoo 5 155303 41354 = true := by decide +kernel
theorem part_dkmor : scan (.fork initial deck) 13 f_dkmor 5 185303 41357 = true := by decide +kernel
theorem part_dkmo : scan (.fork initial deck) 14 f_dkmo 4 15303 4134 = true := by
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
    · exact part_dkmoo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkmor
  · decide +kernel

theorem part_dkm : scan (.fork initial deck) 15 f_dkm 3 1303 412 = true := by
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
    · exact part_dkmg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkmi
  · apply takeCell
    · decide +kernel
    · exact part_dkmj
  · apply takeCell
    · decide +kernel
    · exact part_dkmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkmm
  · apply takeCell
    · decide +kernel
    · exact part_dkmn
  · apply takeCell
    · decide +kernel
    · exact part_dkmo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dknf : scan (.fork initial deck) 14 f_dknf 4 6403 4135 = true := by decide +kernel
theorem part_dkng : scan (.fork initial deck) 14 f_dkng 4 7403 4136 = true := by decide +kernel
theorem part_dknh : scan (.fork initial deck) 14 f_dknh 4 8403 4137 = true := by decide +kernel
theorem part_dkni : scan (.fork initial deck) 14 f_dkni 4 9403 4138 = true := by decide +kernel
theorem part_dknj : scan (.fork initial deck) 14 f_dknj 4 10403 4139 = true := by decide +kernel
theorem part_dknk : scan (.fork initial deck) 14 f_dknk 4 11403 4140 = true := by decide +kernel
theorem part_dknlk : scan (.fork initial deck) 13 f_dknlk 5 112403 41420 = true := by decide +kernel
theorem part_dknlm : scan (.fork initial deck) 13 f_dknlm 5 132403 41422 = true := by decide +kernel
theorem part_dknln : scan (.fork initial deck) 13 f_dknln 5 142403 41423 = true := by decide +kernel
theorem part_dknlo : scan (.fork initial deck) 13 f_dknlo 5 152403 41424 = true := by decide +kernel
theorem part_dknlp : scan (.fork initial deck) 13 f_dknlp 5 162403 41425 = true := by decide +kernel
theorem part_dknl : scan (.fork initial deck) 14 f_dknl 4 12403 4141 = true := by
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
    · exact part_dknlk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dknlm
  · apply takeCell
    · decide +kernel
    · exact part_dknln
  · apply takeCell
    · decide +kernel
    · exact part_dknlo
  · apply takeCell
    · decide +kernel
    · exact part_dknlp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dknm : scan (.fork initial deck) 14 f_dknm 4 13403 4142 = true := by decide +kernel
theorem part_dknn : scan (.fork initial deck) 14 f_dknn 4 14403 4143 = true := by decide +kernel
theorem part_dkno : scan (.fork initial deck) 14 f_dkno 4 15403 4144 = true := by decide +kernel
theorem part_dknp : scan (.fork initial deck) 14 f_dknp 4 16403 4145 = true := by decide +kernel
theorem part_dkn : scan (.fork initial deck) 15 f_dkn 3 1403 413 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dknf
  · apply takeCell
    · decide +kernel
    · exact part_dkng
  · apply takeCell
    · decide +kernel
    · exact part_dknh
  · apply takeCell
    · decide +kernel
    · exact part_dkni
  · apply takeCell
    · decide +kernel
    · exact part_dknj
  · apply takeCell
    · decide +kernel
    · exact part_dknk
  · apply takeCell
    · decide +kernel
    · exact part_dknl
  · apply takeCell
    · decide +kernel
    · exact part_dknm
  · apply takeCell
    · decide +kernel
    · exact part_dknn
  · apply takeCell
    · decide +kernel
    · exact part_dkno
  · apply takeCell
    · decide +kernel
    · exact part_dknp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dkok : scan (.fork initial deck) 14 f_dkok 4 11503 4150 = true := by decide +kernel
theorem part_dkom : scan (.fork initial deck) 14 f_dkom 4 13503 4152 = true := by decide +kernel
theorem part_dkon : scan (.fork initial deck) 14 f_dkon 4 14503 4153 = true := by decide +kernel
theorem part_dkoo : scan (.fork initial deck) 14 f_dkoo 4 15503 4154 = true := by decide +kernel
theorem part_dkoq : scan (.fork initial deck) 14 f_dkoq 4 17503 4156 = true := by decide +kernel
theorem part_dko : scan (.fork initial deck) 15 f_dko 3 1503 414 = true := by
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
    · exact part_dkok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkom
  · apply takeCell
    · decide +kernel
    · exact part_dkon
  · apply takeCell
    · decide +kernel
    · exact part_dkoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkoq
  · decide +kernel
  · decide +kernel

theorem part_dkph : scan (.fork initial deck) 14 f_dkph 4 8603 4157 = true := by decide +kernel
theorem part_dkpm : scan (.fork initial deck) 14 f_dkpm 4 13603 4162 = true := by decide +kernel
theorem part_dkpn : scan (.fork initial deck) 14 f_dkpn 4 14603 4163 = true := by decide +kernel
theorem part_dkpq : scan (.fork initial deck) 14 f_dkpq 4 17603 4166 = true := by decide +kernel
theorem part_dkps : scan (.fork initial deck) 14 f_dkps 4 19603 4168 = true := by decide +kernel
theorem part_dkp : scan (.fork initial deck) 15 f_dkp 3 1603 415 = true := by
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
    · exact part_dkph
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkpm
  · apply takeCell
    · decide +kernel
    · exact part_dkpn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkpq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkps

theorem part_dkq : scan (.fork initial deck) 15 f_dkq 3 1703 416 = true := by decide +kernel
theorem part_dkr : scan (.fork initial deck) 15 f_dkr 3 1803 417 = true := by decide +kernel
theorem part_dk : scan (.fork initial deck) 16 f_dk 2 103 40 = true := by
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
    · exact part_dkg
  · apply takeCell
    · decide +kernel
    · exact part_dkh
  · apply takeCell
    · decide +kernel
    · exact part_dki
  · apply takeCell
    · decide +kernel
    · exact part_dkj
  · apply takeCell
    · decide +kernel
    · exact part_dkk
  · apply takeCell
    · decide +kernel
    · exact part_dkl
  · apply takeCell
    · decide +kernel
    · exact part_dkm
  · apply takeCell
    · decide +kernel
    · exact part_dkn
  · apply takeCell
    · decide +kernel
    · exact part_dko
  · apply takeCell
    · decide +kernel
    · exact part_dkp
  · apply takeCell
    · decide +kernel
    · exact part_dkq
  · apply takeCell
    · decide +kernel
    · exact part_dkr
  · decide +kernel

theorem part_dlh : scan (.fork initial deck) 15 f_dlh 3 813 417 = true := by decide +kernel
theorem part_dli : scan (.fork initial deck) 15 f_dli 3 913 418 = true := by decide +kernel
theorem part_dlj : scan (.fork initial deck) 15 f_dlj 3 1013 419 = true := by decide +kernel
theorem part_dlk : scan (.fork initial deck) 15 f_dlk 3 1113 420 = true := by decide +kernel
theorem part_dll : scan (.fork initial deck) 15 f_dll 3 1213 421 = true := by decide +kernel
theorem part_dlm : scan (.fork initial deck) 15 f_dlm 3 1313 422 = true := by decide +kernel
theorem part_dln : scan (.fork initial deck) 15 f_dln 3 1413 423 = true := by decide +kernel
theorem part_dlp : scan (.fork initial deck) 15 f_dlp 3 1613 425 = true := by decide +kernel
theorem part_dlq : scan (.fork initial deck) 15 f_dlq 3 1713 426 = true := by decide +kernel
theorem part_dl : scan (.fork initial deck) 16 f_dl 2 113 41 = true := by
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
    · exact part_dlh
  · apply takeCell
    · decide +kernel
    · exact part_dli
  · apply takeCell
    · decide +kernel
    · exact part_dlj
  · apply takeCell
    · decide +kernel
    · exact part_dlk
  · apply takeCell
    · decide +kernel
    · exact part_dll
  · apply takeCell
    · decide +kernel
    · exact part_dlm
  · apply takeCell
    · decide +kernel
    · exact part_dln
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dlp
  · apply takeCell
    · decide +kernel
    · exact part_dlq
  · decide +kernel
  · decide +kernel

theorem part_dmi : scan (.fork initial deck) 15 f_dmi 3 923 428 = true := by decide +kernel
theorem part_dmj : scan (.fork initial deck) 15 f_dmj 3 1023 429 = true := by decide +kernel
theorem part_dmkc : scan (.fork initial deck) 14 f_dmkc 4 3123 4302 = true := by decide +kernel
theorem part_dmkf : scan (.fork initial deck) 14 f_dmkf 4 6123 4305 = true := by decide +kernel
theorem part_dmkh : scan (.fork initial deck) 14 f_dmkh 4 8123 4307 = true := by decide +kernel
theorem part_dmki : scan (.fork initial deck) 14 f_dmki 4 9123 4308 = true := by decide +kernel
theorem part_dmkj : scan (.fork initial deck) 14 f_dmkj 4 10123 4309 = true := by decide +kernel
theorem part_dmkk : scan (.fork initial deck) 14 f_dmkk 4 11123 4310 = true := by decide +kernel
theorem part_dmk : scan (.fork initial deck) 15 f_dmk 3 1123 430 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmkc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmkf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmkh
  · apply takeCell
    · decide +kernel
    · exact part_dmki
  · apply takeCell
    · decide +kernel
    · exact part_dmkj
  · apply takeCell
    · decide +kernel
    · exact part_dmkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dml : scan (.fork initial deck) 15 f_dml 3 1223 431 = true := by decide +kernel
theorem part_dmmd : scan (.fork initial deck) 14 f_dmmd 4 4323 4323 = true := by decide +kernel
theorem part_dmmk : scan (.fork initial deck) 14 f_dmmk 4 11323 4330 = true := by decide +kernel
theorem part_dmml : scan (.fork initial deck) 14 f_dmml 4 12323 4331 = true := by decide +kernel
theorem part_dmmm : scan (.fork initial deck) 14 f_dmmm 4 13323 4332 = true := by decide +kernel
theorem part_dmm : scan (.fork initial deck) 15 f_dmm 3 1323 432 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmmd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmmk
  · apply takeCell
    · decide +kernel
    · exact part_dmml
  · apply takeCell
    · decide +kernel
    · exact part_dmmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dmn : scan (.fork initial deck) 15 f_dmn 3 1423 433 = true := by decide +kernel
theorem part_dmog : scan (.fork initial deck) 14 f_dmog 4 7523 4346 = true := by decide +kernel
theorem part_dmoi : scan (.fork initial deck) 14 f_dmoi 4 9523 4348 = true := by decide +kernel
theorem part_dmoj : scan (.fork initial deck) 14 f_dmoj 4 10523 4349 = true := by decide +kernel
theorem part_dmok : scan (.fork initial deck) 14 f_dmok 4 11523 4350 = true := by decide +kernel
theorem part_dmol : scan (.fork initial deck) 14 f_dmol 4 12523 4351 = true := by decide +kernel
theorem part_dmom : scan (.fork initial deck) 14 f_dmom 4 13523 4352 = true := by decide +kernel
theorem part_dmon : scan (.fork initial deck) 14 f_dmon 4 14523 4353 = true := by decide +kernel
theorem part_dmoo : scan (.fork initial deck) 14 f_dmoo 4 15523 4354 = true := by decide +kernel
theorem part_dmo : scan (.fork initial deck) 15 f_dmo 3 1523 434 = true := by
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
    · exact part_dmog
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmoi
  · apply takeCell
    · decide +kernel
    · exact part_dmoj
  · apply takeCell
    · decide +kernel
    · exact part_dmok
  · apply takeCell
    · decide +kernel
    · exact part_dmol
  · apply takeCell
    · decide +kernel
    · exact part_dmom
  · apply takeCell
    · decide +kernel
    · exact part_dmon
  · apply takeCell
    · decide +kernel
    · exact part_dmoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dmph : scan (.fork initial deck) 14 f_dmph 4 8623 4357 = true := by decide +kernel
theorem part_dmpi : scan (.fork initial deck) 14 f_dmpi 4 9623 4358 = true := by decide +kernel
theorem part_dmpj : scan (.fork initial deck) 14 f_dmpj 4 10623 4359 = true := by decide +kernel
theorem part_dmpk : scan (.fork initial deck) 14 f_dmpk 4 11623 4360 = true := by decide +kernel
theorem part_dmpl : scan (.fork initial deck) 14 f_dmpl 4 12623 4361 = true := by decide +kernel
theorem part_dmpm : scan (.fork initial deck) 14 f_dmpm 4 13623 4362 = true := by decide +kernel
theorem part_dmpo : scan (.fork initial deck) 14 f_dmpo 4 15623 4364 = true := by decide +kernel
theorem part_dmp : scan (.fork initial deck) 15 f_dmp 3 1623 435 = true := by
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
    · exact part_dmph
  · apply takeCell
    · decide +kernel
    · exact part_dmpi
  · apply takeCell
    · decide +kernel
    · exact part_dmpj
  · apply takeCell
    · decide +kernel
    · exact part_dmpk
  · apply takeCell
    · decide +kernel
    · exact part_dmpl
  · apply takeCell
    · decide +kernel
    · exact part_dmpm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmpo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dmq : scan (.fork initial deck) 15 f_dmq 3 1723 436 = true := by decide +kernel
theorem part_dmr : scan (.fork initial deck) 15 f_dmr 3 1823 437 = true := by decide +kernel
theorem part_dmsj : scan (.fork initial deck) 14 f_dmsj 4 10923 4389 = true := by decide +kernel
theorem part_dmsl : scan (.fork initial deck) 14 f_dmsl 4 12923 4391 = true := by decide +kernel
theorem part_dmso : scan (.fork initial deck) 14 f_dmso 4 15923 4394 = true := by decide +kernel
theorem part_dmsq : scan (.fork initial deck) 14 f_dmsq 4 17923 4396 = true := by decide +kernel
theorem part_dms : scan (.fork initial deck) 15 f_dms 3 1923 438 = true := by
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
    · exact part_dmsj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmsl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmsq
  · decide +kernel
  · decide +kernel

theorem part_dm : scan (.fork initial deck) 16 f_dm 2 123 42 = true := by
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
    · exact part_dmi
  · apply takeCell
    · decide +kernel
    · exact part_dmj
  · apply takeCell
    · decide +kernel
    · exact part_dmk
  · apply takeCell
    · decide +kernel
    · exact part_dml
  · apply takeCell
    · decide +kernel
    · exact part_dmm
  · apply takeCell
    · decide +kernel
    · exact part_dmn
  · apply takeCell
    · decide +kernel
    · exact part_dmo
  · apply takeCell
    · decide +kernel
    · exact part_dmp
  · apply takeCell
    · decide +kernel
    · exact part_dmq
  · apply takeCell
    · decide +kernel
    · exact part_dmr
  · apply takeCell
    · decide +kernel
    · exact part_dms

theorem part_d : scan (.fork initial deck) 17 f_d 1 3 3 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_da
  · apply takeCell
    · decide +kernel
    · exact part_db
  · apply takeCell
    · decide +kernel
    · exact part_dc
  · apply takeCell
    · decide +kernel
    · exact part_dd
  · apply takeCell
    · decide +kernel
    · exact part_de
  · apply takeCell
    · decide +kernel
    · exact part_df
  · apply takeCell
    · decide +kernel
    · exact part_dg
  · apply takeCell
    · decide +kernel
    · exact part_dh
  · apply takeCell
    · decide +kernel
    · exact part_di
  · apply takeCell
    · decide +kernel
    · exact part_dj
  · apply takeCell
    · decide +kernel
    · exact part_dk
  · apply takeCell
    · decide +kernel
    · exact part_dl
  · apply takeCell
    · decide +kernel
    · exact part_dm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FourPhase.Prefix.Peaks
