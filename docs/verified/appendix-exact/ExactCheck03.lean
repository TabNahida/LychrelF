import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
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
theorem part_das : scan (.fork initial deck) 15 f_das 3 1803 318 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_das

theorem part_dba : scan (.fork initial deck) 15 f_dba 3 13 310 = true := by decide +kernel
theorem part_dbbd : scan (.fork initial deck) 14 f_dbbd 4 3113 3113 = true := by decide +kernel
theorem part_dbbf : scan (.fork initial deck) 14 f_dbbf 4 5113 3115 = true := by decide +kernel
theorem part_dbbg : scan (.fork initial deck) 14 f_dbbg 4 6113 3116 = true := by decide +kernel
theorem part_dbbh : scan (.fork initial deck) 14 f_dbbh 4 7113 3117 = true := by decide +kernel
theorem part_dbbi : scan (.fork initial deck) 14 f_dbbi 4 8113 3118 = true := by decide +kernel
theorem part_dbbj : scan (.fork initial deck) 14 f_dbbj 4 9113 3119 = true := by decide +kernel
theorem part_dbbk : scan (.fork initial deck) 14 f_dbbk 4 10113 3120 = true := by decide +kernel
theorem part_dbbl : scan (.fork initial deck) 14 f_dbbl 4 11113 3121 = true := by decide +kernel
theorem part_dbbm : scan (.fork initial deck) 14 f_dbbm 4 12113 3122 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dbbm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dbc : scan (.fork initial deck) 15 f_dbc 3 213 312 = true := by decide +kernel
theorem part_dbdb : scan (.fork initial deck) 14 f_dbdb 4 1313 3131 = true := by decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbdb
  · decide +kernel
  · decide +kernel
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
theorem part_dbf : scan (.fork initial deck) 15 f_dbf 3 513 315 = true := by decide +kernel
theorem part_dbg : scan (.fork initial deck) 15 f_dbg 3 613 316 = true := by decide +kernel
theorem part_dbh : scan (.fork initial deck) 15 f_dbh 3 713 317 = true := by decide +kernel
theorem part_dbi : scan (.fork initial deck) 15 f_dbi 3 813 318 = true := by decide +kernel
theorem part_dbj : scan (.fork initial deck) 15 f_dbj 3 913 319 = true := by decide +kernel
theorem part_dbk : scan (.fork initial deck) 15 f_dbk 3 1013 320 = true := by decide +kernel
theorem part_dbl : scan (.fork initial deck) 15 f_dbl 3 1113 321 = true := by decide +kernel
theorem part_dbmb : scan (.fork initial deck) 14 f_dbmb 4 2213 3221 = true := by decide +kernel
theorem part_dbmc : scan (.fork initial deck) 14 f_dbmc 4 3213 3222 = true := by decide +kernel
theorem part_dbmj : scan (.fork initial deck) 14 f_dbmj 4 10213 3229 = true := by decide +kernel
theorem part_dbmk : scan (.fork initial deck) 14 f_dbmk 4 11213 3230 = true := by decide +kernel
theorem part_dbmm : scan (.fork initial deck) 14 f_dbmm 4 13213 3232 = true := by decide +kernel
theorem part_dbm : scan (.fork initial deck) 15 f_dbm 3 1213 322 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbmb
  · apply takeCell
    · decide +kernel
    · exact part_dbmc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbmj
  · apply takeCell
    · decide +kernel
    · exact part_dbmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dbn : scan (.fork initial deck) 15 f_dbn 3 1313 323 = true := by decide +kernel
theorem part_dbo : scan (.fork initial deck) 15 f_dbo 3 1413 324 = true := by decide +kernel
theorem part_dbp : scan (.fork initial deck) 15 f_dbp 3 1513 325 = true := by decide +kernel
theorem part_dbqb : scan (.fork initial deck) 14 f_dbqb 4 2613 3261 = true := by decide +kernel
theorem part_dbqg : scan (.fork initial deck) 14 f_dbqg 4 7613 3266 = true := by decide +kernel
theorem part_dbqh : scan (.fork initial deck) 14 f_dbqh 4 8613 3267 = true := by decide +kernel
theorem part_dbqi : scan (.fork initial deck) 14 f_dbqi 4 9613 3268 = true := by decide +kernel
theorem part_dbqk : scan (.fork initial deck) 14 f_dbqk 4 11613 3270 = true := by decide +kernel
theorem part_dbqm : scan (.fork initial deck) 14 f_dbqm 4 13613 3272 = true := by decide +kernel
theorem part_dbqo : scan (.fork initial deck) 14 f_dbqo 4 15613 3274 = true := by decide +kernel
theorem part_dbq : scan (.fork initial deck) 15 f_dbq 3 1613 326 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbqb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbqg
  · apply takeCell
    · decide +kernel
    · exact part_dbqh
  · apply takeCell
    · decide +kernel
    · exact part_dbqi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbqo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dbr : scan (.fork initial deck) 15 f_dbr 3 1713 327 = true := by decide +kernel
theorem part_dbsb : scan (.fork initial deck) 14 f_dbsb 4 2813 3281 = true := by decide +kernel
theorem part_dbsc : scan (.fork initial deck) 14 f_dbsc 4 3813 3282 = true := by decide +kernel
theorem part_dbsde : scan (.fork initial deck) 13 f_dbsde 5 44813 32834 = true := by decide +kernel
theorem part_dbsdf : scan (.fork initial deck) 13 f_dbsdf 5 54813 32835 = true := by decide +kernel
theorem part_dbsdp : scan (.fork initial deck) 13 f_dbsdp 5 154813 32845 = true := by decide +kernel
theorem part_dbsdq : scan (.fork initial deck) 13 f_dbsdq 5 164813 32846 = true := by decide +kernel
theorem part_dbsds : scan (.fork initial deck) 13 f_dbsds 5 184813 32848 = true := by decide +kernel
theorem part_dbsd : scan (.fork initial deck) 14 f_dbsd 4 4813 3283 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbsde
  · apply takeCell
    · decide +kernel
    · exact part_dbsdf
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
    · exact part_dbsdp
  · apply takeCell
    · decide +kernel
    · exact part_dbsdq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbsds

theorem part_dbse : scan (.fork initial deck) 14 f_dbse 4 5813 3284 = true := by decide +kernel
theorem part_dbsg : scan (.fork initial deck) 14 f_dbsg 4 7813 3286 = true := by decide +kernel
theorem part_dbsk : scan (.fork initial deck) 14 f_dbsk 4 11813 3290 = true := by decide +kernel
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
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbsg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dbsk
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
  · apply takeCell
    · decide +kernel
    · exact part_dbf
  · apply takeCell
    · decide +kernel
    · exact part_dbg
  · apply takeCell
    · decide +kernel
    · exact part_dbh
  · apply takeCell
    · decide +kernel
    · exact part_dbi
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
theorem part_dcf : scan (.fork initial deck) 15 f_dcf 3 523 325 = true := by decide +kernel
theorem part_dcg : scan (.fork initial deck) 15 f_dcg 3 623 326 = true := by decide +kernel
theorem part_dch : scan (.fork initial deck) 15 f_dch 3 723 327 = true := by decide +kernel
theorem part_dci : scan (.fork initial deck) 15 f_dci 3 823 328 = true := by decide +kernel
theorem part_dcj : scan (.fork initial deck) 15 f_dcj 3 923 329 = true := by decide +kernel
theorem part_dck : scan (.fork initial deck) 15 f_dck 3 1023 330 = true := by decide +kernel
theorem part_dcl : scan (.fork initial deck) 15 f_dcl 3 1123 331 = true := by decide +kernel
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
  · decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dcl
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
theorem part_ddee : scan (.fork initial deck) 14 f_ddee 4 4433 3344 = true := by decide +kernel
theorem part_ddeh : scan (.fork initial deck) 14 f_ddeh 4 7433 3347 = true := by decide +kernel
theorem part_ddei : scan (.fork initial deck) 14 f_ddei 4 8433 3348 = true := by decide +kernel
theorem part_dde : scan (.fork initial deck) 15 f_dde 3 433 334 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ddee
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ddeh
  · apply takeCell
    · decide +kernel
    · exact part_ddei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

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
theorem part_dedb : scan (.fork initial deck) 14 f_dedb 4 1343 3431 = true := by decide +kernel
theorem part_dedc : scan (.fork initial deck) 14 f_dedc 4 2343 3432 = true := by decide +kernel
theorem part_dedd : scan (.fork initial deck) 14 f_dedd 4 3343 3433 = true := by decide +kernel
theorem part_dede : scan (.fork initial deck) 14 f_dede 4 4343 3434 = true := by decide +kernel
theorem part_dedj : scan (.fork initial deck) 14 f_dedj 4 9343 3439 = true := by decide +kernel
theorem part_dedk : scan (.fork initial deck) 14 f_dedk 4 10343 3440 = true := by decide +kernel
theorem part_ded : scan (.fork initial deck) 15 f_ded 3 343 343 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_deda
  · apply takeCell
    · decide +kernel
    · exact part_dedb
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
  · apply takeCell
    · decide +kernel
    · exact part_dedk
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
theorem part_dei : scan (.fork initial deck) 15 f_dei 3 843 348 = true := by decide +kernel
theorem part_dej : scan (.fork initial deck) 15 f_dej 3 943 349 = true := by decide +kernel
theorem part_dek : scan (.fork initial deck) 15 f_dek 3 1043 350 = true := by decide +kernel
theorem part_del : scan (.fork initial deck) 15 f_del 3 1143 351 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dei
  · apply takeCell
    · decide +kernel
    · exact part_dej
  · apply takeCell
    · decide +kernel
    · exact part_dek
  · apply takeCell
    · decide +kernel
    · exact part_del
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dfa : scan (.fork initial deck) 15 f_dfa 3 53 350 = true := by decide +kernel
theorem part_dfbk : scan (.fork initial deck) 14 f_dfbk 4 10153 3520 = true := by decide +kernel
theorem part_dfbm : scan (.fork initial deck) 14 f_dfbm 4 12153 3522 = true := by decide +kernel
theorem part_dfb : scan (.fork initial deck) 15 f_dfb 3 153 351 = true := by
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
    · exact part_dfbk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfbm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dfca : scan (.fork initial deck) 14 f_dfca 4 253 3520 = true := by decide +kernel
theorem part_dfcb : scan (.fork initial deck) 14 f_dfcb 4 1253 3521 = true := by decide +kernel
theorem part_dfcc : scan (.fork initial deck) 14 f_dfcc 4 2253 3522 = true := by decide +kernel
theorem part_dfcd : scan (.fork initial deck) 14 f_dfcd 4 3253 3523 = true := by decide +kernel
theorem part_dfcf : scan (.fork initial deck) 14 f_dfcf 4 5253 3525 = true := by decide +kernel
theorem part_dfcg : scan (.fork initial deck) 14 f_dfcg 4 6253 3526 = true := by decide +kernel
theorem part_dfch : scan (.fork initial deck) 14 f_dfch 4 7253 3527 = true := by decide +kernel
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
  · decide +kernel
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
theorem part_dfei : scan (.fork initial deck) 14 f_dfei 4 8453 3548 = true := by decide +kernel
theorem part_dfej : scan (.fork initial deck) 14 f_dfej 4 9453 3549 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dfei
  · apply takeCell
    · decide +kernel
    · exact part_dfej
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
theorem part_dffe : scan (.fork initial deck) 14 f_dffe 4 4553 3554 = true := by decide +kernel
theorem part_dfff : scan (.fork initial deck) 14 f_dfff 4 5553 3555 = true := by decide +kernel
theorem part_dffg : scan (.fork initial deck) 14 f_dffg 4 6553 3556 = true := by decide +kernel
theorem part_dffh : scan (.fork initial deck) 14 f_dffh 4 7553 3557 = true := by decide +kernel
theorem part_dffk : scan (.fork initial deck) 14 f_dffk 4 10553 3560 = true := by decide +kernel
theorem part_dffl : scan (.fork initial deck) 14 f_dffl 4 11553 3561 = true := by decide +kernel
theorem part_dffm : scan (.fork initial deck) 14 f_dffm 4 12553 3562 = true := by decide +kernel
theorem part_dff : scan (.fork initial deck) 15 f_dff 3 553 355 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dffd
  · apply takeCell
    · decide +kernel
    · exact part_dffe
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
  · apply takeCell
    · decide +kernel
    · exact part_dffm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dfgf : scan (.fork initial deck) 14 f_dfgf 4 5653 3565 = true := by decide +kernel
theorem part_dfgh : scan (.fork initial deck) 14 f_dfgh 4 7653 3567 = true := by decide +kernel
theorem part_dfgn : scan (.fork initial deck) 14 f_dfgn 4 13653 3573 = true := by decide +kernel
theorem part_dfg : scan (.fork initial deck) 15 f_dfg 3 653 356 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfgf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfgh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dfgn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dfh : scan (.fork initial deck) 15 f_dfh 3 753 357 = true := by decide +kernel
theorem part_dfih : scan (.fork initial deck) 14 f_dfih 4 7853 3587 = true := by decide +kernel
theorem part_dfii : scan (.fork initial deck) 14 f_dfii 4 8853 3588 = true := by decide +kernel
theorem part_dfij : scan (.fork initial deck) 14 f_dfij 4 9853 3589 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dfij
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
  · apply takeCell
    · decide +kernel
    · exact part_dfa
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
theorem part_dgef : scan (.fork initial deck) 14 f_dgef 4 5463 3645 = true := by decide +kernel
theorem part_dgeg : scan (.fork initial deck) 14 f_dgeg 4 6463 3646 = true := by decide +kernel
theorem part_dgei : scan (.fork initial deck) 14 f_dgei 4 8463 3648 = true := by decide +kernel
theorem part_dgej : scan (.fork initial deck) 14 f_dgej 4 9463 3649 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dgef
  · apply takeCell
    · decide +kernel
    · exact part_dgeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgei
  · apply takeCell
    · decide +kernel
    · exact part_dgej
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
theorem part_dgfef : scan (.fork initial deck) 13 f_dgfef 5 54563 36545 = true := by decide +kernel
theorem part_dgfeg : scan (.fork initial deck) 13 f_dgfeg 5 64563 36546 = true := by decide +kernel
theorem part_dgfe : scan (.fork initial deck) 14 f_dgfe 4 4563 3654 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dgfef
  · apply takeCell
    · decide +kernel
    · exact part_dgfeg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dgff : scan (.fork initial deck) 14 f_dgff 4 5563 3655 = true := by decide +kernel
theorem part_dgfgf : scan (.fork initial deck) 13 f_dgfgf 5 56563 36565 = true := by decide +kernel
theorem part_dgfgh : scan (.fork initial deck) 13 f_dgfgh 5 76563 36567 = true := by decide +kernel
theorem part_dgfgi : scan (.fork initial deck) 13 f_dgfgi 5 86563 36568 = true := by decide +kernel
theorem part_dgfgm : scan (.fork initial deck) 13 f_dgfgm 5 126563 36572 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dgfgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dgfh : scan (.fork initial deck) 14 f_dgfh 4 7563 3657 = true := by decide +kernel
theorem part_dgfi : scan (.fork initial deck) 14 f_dgfi 4 8563 3658 = true := by decide +kernel
theorem part_dgfk : scan (.fork initial deck) 14 f_dgfk 4 10563 3660 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dgfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dggd : scan (.fork initial deck) 14 f_dggd 4 3663 3663 = true := by decide +kernel
theorem part_dgge : scan (.fork initial deck) 14 f_dgge 4 4663 3664 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dgge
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
  · decide +kernel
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
theorem part_dgjll : scan (.fork initial deck) 13 f_dgjll 5 121963 37021 = true := by decide +kernel
theorem part_dgjlm : scan (.fork initial deck) 13 f_dgjlm 5 131963 37022 = true := by decide +kernel
theorem part_dgjln : scan (.fork initial deck) 13 f_dgjln 5 141963 37023 = true := by decide +kernel
theorem part_dgjl : scan (.fork initial deck) 14 f_dgjl 4 11963 3701 = true := by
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
    · exact part_dgjll
  · apply takeCell
    · decide +kernel
    · exact part_dgjlm
  · apply takeCell
    · decide +kernel
    · exact part_dgjln
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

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
theorem part_dgkp : scan (.fork initial deck) 14 f_dgkp 4 16063 3715 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dgkp
  · apply takeCell
    · decide +kernel
    · exact part_dgkq
  · apply takeCell
    · decide +kernel
    · exact part_dgkr
  · decide +kernel

theorem part_dglh : scan (.fork initial deck) 14 f_dglh 4 8163 3717 = true := by decide +kernel
theorem part_dgli : scan (.fork initial deck) 14 f_dgli 4 9163 3718 = true := by decide +kernel
theorem part_dglm : scan (.fork initial deck) 14 f_dglm 4 13163 3722 = true := by decide +kernel
theorem part_dglp : scan (.fork initial deck) 14 f_dglp 4 16163 3725 = true := by decide +kernel
theorem part_dglq : scan (.fork initial deck) 14 f_dglq 4 17163 3726 = true := by decide +kernel
theorem part_dgl : scan (.fork initial deck) 15 f_dgl 3 1163 371 = true := by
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
    · exact part_dglh
  · apply takeCell
    · decide +kernel
    · exact part_dgli
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dglm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dglp
  · apply takeCell
    · decide +kernel
    · exact part_dglq
  · decide +kernel
  · decide +kernel

theorem part_dgm : scan (.fork initial deck) 15 f_dgm 3 1263 372 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dha : scan (.fork initial deck) 15 f_dha 3 73 370 = true := by decide +kernel
theorem part_dhd : scan (.fork initial deck) 15 f_dhd 3 373 373 = true := by decide +kernel
theorem part_dhe : scan (.fork initial deck) 15 f_dhe 3 473 374 = true := by decide +kernel
theorem part_dhf : scan (.fork initial deck) 15 f_dhf 3 573 375 = true := by decide +kernel
theorem part_dhg : scan (.fork initial deck) 15 f_dhg 3 673 376 = true := by decide +kernel
theorem part_dhh : scan (.fork initial deck) 15 f_dhh 3 773 377 = true := by decide +kernel
theorem part_dhid : scan (.fork initial deck) 14 f_dhid 4 3873 3783 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dhid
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
  · decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dha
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
  · apply takeCell
    · decide +kernel
    · exact part_dhg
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
theorem part_digiha : scan (.fork initial deck) 12 f_digiha 6 78683 386870 = true := by decide +kernel
theorem part_digihb : scan (.fork initial deck) 12 f_digihb 6 178683 386871 = true := by decide +kernel
theorem part_digihf : scan (.fork initial deck) 12 f_digihf 6 578683 386875 = true := by decide +kernel
theorem part_digihh : scan (.fork initial deck) 12 f_digihh 6 778683 386877 = true := by decide +kernel
theorem part_digih : scan (.fork initial deck) 13 f_digih 5 78683 38687 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_digiha
  · apply takeCell
    · decide +kernel
    · exact part_digihb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_digihf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_digihh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_digi : scan (.fork initial deck) 14 f_digi 4 8683 3868 = true := by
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
    · exact part_digih
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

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

theorem part_dih : scan (.fork initial deck) 15 f_dih 3 783 387 = true := by decide +kernel
theorem part_dii : scan (.fork initial deck) 15 f_dii 3 883 388 = true := by decide +kernel
theorem part_dij : scan (.fork initial deck) 15 f_dij 3 983 389 = true := by decide +kernel
theorem part_dik : scan (.fork initial deck) 15 f_dik 3 1083 390 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dii
  · apply takeCell
    · decide +kernel
    · exact part_dij
  · apply takeCell
    · decide +kernel
    · exact part_dik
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
theorem part_djaf : scan (.fork initial deck) 14 f_djaf 4 5093 3905 = true := by decide +kernel
theorem part_djah : scan (.fork initial deck) 14 f_djah 4 7093 3907 = true := by decide +kernel
theorem part_djai : scan (.fork initial deck) 14 f_djai 4 8093 3908 = true := by decide +kernel
theorem part_djaj : scan (.fork initial deck) 14 f_djaj 4 9093 3909 = true := by decide +kernel
theorem part_djal : scan (.fork initial deck) 14 f_djal 4 11093 3911 = true := by decide +kernel
theorem part_djam : scan (.fork initial deck) 14 f_djam 4 12093 3912 = true := by decide +kernel
theorem part_djao : scan (.fork initial deck) 14 f_djao 4 14093 3914 = true := by decide +kernel
theorem part_djap : scan (.fork initial deck) 14 f_djap 4 15093 3915 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_djaf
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
  · apply takeCell
    · decide +kernel
    · exact part_djap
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
theorem part_djco : scan (.fork initial deck) 14 f_djco 4 14293 3934 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_djco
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
theorem part_djfj : scan (.fork initial deck) 14 f_djfj 4 9593 3959 = true := by decide +kernel
theorem part_djfo : scan (.fork initial deck) 14 f_djfo 4 14593 3964 = true := by decide +kernel
theorem part_djfs : scan (.fork initial deck) 14 f_djfs 4 18593 3968 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_djfj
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
  · apply takeCell
    · decide +kernel
    · exact part_djfs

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

theorem part_djha : scan (.fork initial deck) 14 f_djha 4 793 3970 = true := by decide +kernel
theorem part_djhb : scan (.fork initial deck) 14 f_djhb 4 1793 3971 = true := by decide +kernel
theorem part_djhc : scan (.fork initial deck) 14 f_djhc 4 2793 3972 = true := by decide +kernel
theorem part_djhd : scan (.fork initial deck) 14 f_djhd 4 3793 3973 = true := by decide +kernel
theorem part_djhe : scan (.fork initial deck) 14 f_djhe 4 4793 3974 = true := by decide +kernel
theorem part_djhh : scan (.fork initial deck) 14 f_djhh 4 7793 3977 = true := by decide +kernel
theorem part_djhi : scan (.fork initial deck) 14 f_djhi 4 8793 3978 = true := by decide +kernel
theorem part_djh : scan (.fork initial deck) 15 f_djh 3 793 397 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_djha
  · apply takeCell
    · decide +kernel
    · exact part_djhb
  · apply takeCell
    · decide +kernel
    · exact part_djhc
  · apply takeCell
    · decide +kernel
    · exact part_djhd
  · apply takeCell
    · decide +kernel
    · exact part_djhe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_djhh
  · apply takeCell
    · decide +kernel
    · exact part_djhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_djic : scan (.fork initial deck) 14 f_djic 4 2893 3982 = true := by decide +kernel
theorem part_djij : scan (.fork initial deck) 14 f_djij 4 9893 3989 = true := by decide +kernel
theorem part_djip : scan (.fork initial deck) 14 f_djip 4 15893 3995 = true := by decide +kernel
theorem part_djir : scan (.fork initial deck) 14 f_djir 4 17893 3997 = true := by decide +kernel
theorem part_djis : scan (.fork initial deck) 14 f_djis 4 18893 3998 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_djis

theorem part_djjd : scan (.fork initial deck) 14 f_djjd 4 3993 3993 = true := by decide +kernel
theorem part_djje : scan (.fork initial deck) 14 f_djje 4 4993 3994 = true := by decide +kernel
theorem part_djjf : scan (.fork initial deck) 14 f_djjf 4 5993 3995 = true := by decide +kernel
theorem part_djji : scan (.fork initial deck) 14 f_djji 4 8993 3998 = true := by decide +kernel
theorem part_djjj : scan (.fork initial deck) 14 f_djjj 4 9993 3999 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_djjj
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
  · decide +kernel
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
theorem part_djnp : scan (.fork initial deck) 14 f_djnp 4 16393 4045 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_djnp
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
theorem part_djpm : scan (.fork initial deck) 14 f_djpm 4 13593 4062 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_djpm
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
theorem part_dkha : scan (.fork initial deck) 14 f_dkha 4 803 4070 = true := by decide +kernel
theorem part_dkhd : scan (.fork initial deck) 14 f_dkhd 4 3803 4073 = true := by decide +kernel
theorem part_dkhe : scan (.fork initial deck) 14 f_dkhe 4 4803 4074 = true := by decide +kernel
theorem part_dkhh : scan (.fork initial deck) 14 f_dkhh 4 7803 4077 = true := by decide +kernel
theorem part_dkh : scan (.fork initial deck) 15 f_dkh 3 803 407 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_dkha
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkhd
  · apply takeCell
    · decide +kernel
    · exact part_dkhe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkhh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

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

theorem part_dkjb : scan (.fork initial deck) 14 f_dkjb 4 2003 4091 = true := by decide +kernel
theorem part_dkjd : scan (.fork initial deck) 14 f_dkjd 4 4003 4093 = true := by decide +kernel
theorem part_dkje : scan (.fork initial deck) 14 f_dkje 4 5003 4094 = true := by decide +kernel
theorem part_dkjf : scan (.fork initial deck) 14 f_dkjf 4 6003 4095 = true := by decide +kernel
theorem part_dkjh : scan (.fork initial deck) 14 f_dkjh 4 8003 4097 = true := by decide +kernel
theorem part_dkji : scan (.fork initial deck) 14 f_dkji 4 9003 4098 = true := by decide +kernel
theorem part_dkjj : scan (.fork initial deck) 14 f_dkjj 4 10003 4099 = true := by decide +kernel
theorem part_dkjl : scan (.fork initial deck) 14 f_dkjl 4 12003 4101 = true := by decide +kernel
theorem part_dkj : scan (.fork initial deck) 15 f_dkj 3 1003 409 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkjb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkjd
  · apply takeCell
    · decide +kernel
    · exact part_dkje
  · apply takeCell
    · decide +kernel
    · exact part_dkjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkjh
  · apply takeCell
    · decide +kernel
    · exact part_dkji
  · apply takeCell
    · decide +kernel
    · exact part_dkjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dkkc : scan (.fork initial deck) 14 f_dkkc 4 3103 4102 = true := by decide +kernel
theorem part_dkkd : scan (.fork initial deck) 14 f_dkkd 4 4103 4103 = true := by decide +kernel
theorem part_dkke : scan (.fork initial deck) 14 f_dkke 4 5103 4104 = true := by decide +kernel
theorem part_dkkf : scan (.fork initial deck) 14 f_dkkf 4 6103 4105 = true := by decide +kernel
theorem part_dkkg : scan (.fork initial deck) 14 f_dkkg 4 7103 4106 = true := by decide +kernel
theorem part_dkkh : scan (.fork initial deck) 14 f_dkkh 4 8103 4107 = true := by decide +kernel
theorem part_dkkj : scan (.fork initial deck) 14 f_dkkj 4 10103 4109 = true := by decide +kernel
theorem part_dkkkh : scan (.fork initial deck) 13 f_dkkkh 5 81103 41107 = true := by decide +kernel
theorem part_dkkkj : scan (.fork initial deck) 13 f_dkkkj 5 101103 41109 = true := by decide +kernel
theorem part_dkkkk : scan (.fork initial deck) 13 f_dkkkk 5 111103 41110 = true := by decide +kernel
theorem part_dkkkm : scan (.fork initial deck) 13 f_dkkkm 5 131103 41112 = true := by decide +kernel
theorem part_dkkko : scan (.fork initial deck) 13 f_dkkko 5 151103 41114 = true := by decide +kernel
theorem part_dkkkp : scan (.fork initial deck) 13 f_dkkkp 5 161103 41115 = true := by decide +kernel
theorem part_dkkkr : scan (.fork initial deck) 13 f_dkkkr 5 181103 41117 = true := by decide +kernel
theorem part_dkkk : scan (.fork initial deck) 14 f_dkkk 4 11103 4110 = true := by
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
    · exact part_dkkkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkkkj
  · apply takeCell
    · decide +kernel
    · exact part_dkkkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkkkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkkko
  · apply takeCell
    · decide +kernel
    · exact part_dkkkp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkkkr
  · decide +kernel

theorem part_dkklk : scan (.fork initial deck) 13 f_dkklk 5 112103 41120 = true := by decide +kernel
theorem part_dkkll : scan (.fork initial deck) 13 f_dkkll 5 122103 41121 = true := by decide +kernel
theorem part_dkklm : scan (.fork initial deck) 13 f_dkklm 5 132103 41122 = true := by decide +kernel
theorem part_dkkln : scan (.fork initial deck) 13 f_dkkln 5 142103 41123 = true := by decide +kernel
theorem part_dkklq : scan (.fork initial deck) 13 f_dkklq 5 172103 41126 = true := by decide +kernel
theorem part_dkkl : scan (.fork initial deck) 14 f_dkkl 4 12103 4111 = true := by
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
    · exact part_dkklk
  · apply takeCell
    · decide +kernel
    · exact part_dkkll
  · apply takeCell
    · decide +kernel
    · exact part_dkklm
  · apply takeCell
    · decide +kernel
    · exact part_dkkln
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkklq
  · decide +kernel
  · decide +kernel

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
  · decide +kernel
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

theorem part_dkmf : scan (.fork initial deck) 14 f_dkmf 4 6303 4125 = true := by decide +kernel
theorem part_dkmg : scan (.fork initial deck) 14 f_dkmg 4 7303 4126 = true := by decide +kernel
theorem part_dkmh : scan (.fork initial deck) 14 f_dkmh 4 8303 4127 = true := by decide +kernel
theorem part_dkmi : scan (.fork initial deck) 14 f_dkmi 4 9303 4128 = true := by decide +kernel
theorem part_dkmj : scan (.fork initial deck) 14 f_dkmj 4 10303 4129 = true := by decide +kernel
theorem part_dkmk : scan (.fork initial deck) 14 f_dkmk 4 11303 4130 = true := by decide +kernel
theorem part_dkml : scan (.fork initial deck) 14 f_dkml 4 12303 4131 = true := by decide +kernel
theorem part_dkmm : scan (.fork initial deck) 14 f_dkmm 4 13303 4132 = true := by decide +kernel
theorem part_dkmn : scan (.fork initial deck) 14 f_dkmn 4 14303 4133 = true := by decide +kernel
theorem part_dkmoo : scan (.fork initial deck) 13 f_dkmoo 5 155303 41354 = true := by decide +kernel
theorem part_dkmop : scan (.fork initial deck) 13 f_dkmop 5 165303 41355 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dkmop
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkmor
  · decide +kernel

theorem part_dkmp : scan (.fork initial deck) 14 f_dkmp 4 16303 4135 = true := by decide +kernel
theorem part_dkm : scan (.fork initial deck) 15 f_dkm 3 1303 412 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkmf
  · apply takeCell
    · decide +kernel
    · exact part_dkmg
  · apply takeCell
    · decide +kernel
    · exact part_dkmh
  · apply takeCell
    · decide +kernel
    · exact part_dkmi
  · apply takeCell
    · decide +kernel
    · exact part_dkmj
  · apply takeCell
    · decide +kernel
    · exact part_dkmk
  · apply takeCell
    · decide +kernel
    · exact part_dkml
  · apply takeCell
    · decide +kernel
    · exact part_dkmm
  · apply takeCell
    · decide +kernel
    · exact part_dkmn
  · apply takeCell
    · decide +kernel
    · exact part_dkmo
  · apply takeCell
    · decide +kernel
    · exact part_dkmp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dknf : scan (.fork initial deck) 14 f_dknf 4 6403 4135 = true := by decide +kernel
theorem part_dkng : scan (.fork initial deck) 14 f_dkng 4 7403 4136 = true := by decide +kernel
theorem part_dknh : scan (.fork initial deck) 14 f_dknh 4 8403 4137 = true := by decide +kernel
theorem part_dkni : scan (.fork initial deck) 14 f_dkni 4 9403 4138 = true := by decide +kernel
theorem part_dknj : scan (.fork initial deck) 14 f_dknj 4 10403 4139 = true := by decide +kernel
theorem part_dknkd : scan (.fork initial deck) 13 f_dknkd 5 41403 41403 = true := by decide +kernel
theorem part_dknki : scan (.fork initial deck) 13 f_dknki 5 91403 41408 = true := by decide +kernel
theorem part_dknkk : scan (.fork initial deck) 13 f_dknkk 5 111403 41410 = true := by decide +kernel
theorem part_dknkm : scan (.fork initial deck) 13 f_dknkm 5 131403 41412 = true := by decide +kernel
theorem part_dknk : scan (.fork initial deck) 14 f_dknk 4 11403 4140 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dknkd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dknki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dknkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dknkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dknli : scan (.fork initial deck) 13 f_dknli 5 92403 41418 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dknli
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

theorem part_dkoh : scan (.fork initial deck) 14 f_dkoh 4 8503 4147 = true := by decide +kernel
theorem part_dkoi : scan (.fork initial deck) 14 f_dkoi 4 9503 4148 = true := by decide +kernel
theorem part_dkok : scan (.fork initial deck) 14 f_dkok 4 11503 4150 = true := by decide +kernel
theorem part_dkol : scan (.fork initial deck) 14 f_dkol 4 12503 4151 = true := by decide +kernel
theorem part_dkom : scan (.fork initial deck) 14 f_dkom 4 13503 4152 = true := by decide +kernel
theorem part_dkoo : scan (.fork initial deck) 14 f_dkoo 4 15503 4154 = true := by decide +kernel
theorem part_dkoq : scan (.fork initial deck) 14 f_dkoq 4 17503 4156 = true := by decide +kernel
theorem part_dkor : scan (.fork initial deck) 14 f_dkor 4 18503 4157 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dkoh
  · apply takeCell
    · decide +kernel
    · exact part_dkoi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkok
  · apply takeCell
    · decide +kernel
    · exact part_dkol
  · apply takeCell
    · decide +kernel
    · exact part_dkom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dkoq
  · apply takeCell
    · decide +kernel
    · exact part_dkor
  · decide +kernel

theorem part_dkph : scan (.fork initial deck) 14 f_dkph 4 8603 4157 = true := by decide +kernel
theorem part_dkpi : scan (.fork initial deck) 14 f_dkpi 4 9603 4158 = true := by decide +kernel
theorem part_dkpj : scan (.fork initial deck) 14 f_dkpj 4 10603 4159 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dkpi
  · apply takeCell
    · decide +kernel
    · exact part_dkpj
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
  · decide +kernel
  · decide +kernel

theorem part_dlh : scan (.fork initial deck) 15 f_dlh 3 813 417 = true := by decide +kernel
theorem part_dli : scan (.fork initial deck) 15 f_dli 3 913 418 = true := by decide +kernel
theorem part_dlj : scan (.fork initial deck) 15 f_dlj 3 1013 419 = true := by decide +kernel
theorem part_dlk : scan (.fork initial deck) 15 f_dlk 3 1113 420 = true := by decide +kernel
theorem part_dll : scan (.fork initial deck) 15 f_dll 3 1213 421 = true := by decide +kernel
theorem part_dlm : scan (.fork initial deck) 15 f_dlm 3 1313 422 = true := by decide +kernel
theorem part_dln : scan (.fork initial deck) 15 f_dln 3 1413 423 = true := by decide +kernel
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
  · decide +kernel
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
theorem part_dmmk : scan (.fork initial deck) 14 f_dmmk 4 11323 4330 = true := by decide +kernel
theorem part_dmml : scan (.fork initial deck) 14 f_dmml 4 12323 4331 = true := by decide +kernel
theorem part_dmmm : scan (.fork initial deck) 14 f_dmmm 4 13323 4332 = true := by decide +kernel
theorem part_dmm : scan (.fork initial deck) 15 f_dmm 3 1323 432 = true := by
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
theorem part_dmoh : scan (.fork initial deck) 14 f_dmoh 4 8523 4347 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dmoh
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
theorem part_dmrh : scan (.fork initial deck) 14 f_dmrh 4 8823 4377 = true := by decide +kernel
theorem part_dmri : scan (.fork initial deck) 14 f_dmri 4 9823 4378 = true := by decide +kernel
theorem part_dmrj : scan (.fork initial deck) 14 f_dmrj 4 10823 4379 = true := by decide +kernel
theorem part_dmr : scan (.fork initial deck) 15 f_dmr 3 1823 437 = true := by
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
    · exact part_dmrh
  · apply takeCell
    · decide +kernel
    · exact part_dmri
  · apply takeCell
    · decide +kernel
    · exact part_dmrj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_dmsj : scan (.fork initial deck) 14 f_dmsj 4 10923 4389 = true := by decide +kernel
theorem part_dmsl : scan (.fork initial deck) 14 f_dmsl 4 12923 4391 = true := by decide +kernel
theorem part_dmsm : scan (.fork initial deck) 14 f_dmsm 4 13923 4392 = true := by decide +kernel
theorem part_dmsn : scan (.fork initial deck) 14 f_dmsn 4 14923 4393 = true := by decide +kernel
theorem part_dmso : scan (.fork initial deck) 14 f_dmso 4 15923 4394 = true := by decide +kernel
theorem part_dmsq : scan (.fork initial deck) 14 f_dmsq 4 17923 4396 = true := by decide +kernel
theorem part_dmss : scan (.fork initial deck) 14 f_dmss 4 19923 4398 = true := by decide +kernel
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
  · apply takeCell
    · decide +kernel
    · exact part_dmsm
  · apply takeCell
    · decide +kernel
    · exact part_dmsn
  · apply takeCell
    · decide +kernel
    · exact part_dmso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmsq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_dmss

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

end FourPhase.Prefix.Exacts
